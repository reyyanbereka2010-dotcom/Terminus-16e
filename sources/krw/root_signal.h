#import <Foundation/Foundation.h>
#import "krw.h"

NS_ASSUME_NONNULL_BEGIN

/// Runs the iPhone17,5 / 24A446 root-daemon signal-frame path using the
/// already-active stable socket KRW carrier. In scan mode it only walks
/// allproc and reports root processes; no target state is modified.
FOUNDATION_EXPORT BOOL krw_signal_root_run(krw_log_block_t _Nullable logger,
                                           BOOL scanOnly);

NS_ASSUME_NONNULL_END
