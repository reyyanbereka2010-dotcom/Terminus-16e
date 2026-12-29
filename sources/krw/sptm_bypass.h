#import <Foundation/Foundation.h>
#import "krw.h"

NS_ASSUME_NONNULL_BEGIN

/// Runs the on-device stale-DMA / SPTM retype bringup probe.
/// Allocates user pages, maps them into the GPU GMMU through a zero-copy
/// Metal buffer, verifies GPU DMA coherence, releases the CPU pages
/// (MADV_FREE / MADV_FREE_REUSABLE / munmap), forces page-table churn, and
/// reads the buffer back through the GPU to classify what physical page the
/// stale GMMU translation now resolves to. Read-only with respect to kernel
/// memory: performs no kernel writes.
FOUNDATION_EXPORT BOOL sptm_bypass_run(krw_log_block_t _Nullable logger);

NS_ASSUME_NONNULL_END
