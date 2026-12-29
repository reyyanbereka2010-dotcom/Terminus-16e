#import "krw.h"
#import "root_signal.h"
#import "sptm_bypass.h"

#import <UIKit/UIKit.h>
#import <fcntl.h>
#import <limits.h>
#import <mach-o/dyld.h>
#import <stdio.h>
#import <string.h>
#import <sys/stat.h>
#import <sys/sysctl.h>
#import <unistd.h>

static int TerminusRootHelperMain(void)
{
    char executable[PATH_MAX] = {0};
    uint32_t executableSize = sizeof(executable);
    if (_NSGetExecutablePath(executable, &executableSize) != 0) {
        return 1;
    }
    char directory[PATH_MAX] = {0};
    if (strlcpy(directory, executable, sizeof(directory)) >=
        sizeof(directory)) {
        return 2;
    }
    char *slash = strrchr(directory, '/');
    if (!slash || slash == directory) {
        return 3;
    }
    *slash = '\0';
    char proofPath[PATH_MAX] = {0};
    int proofLength = snprintf(proofPath, sizeof(proofPath),
        "%s/Documents/r", directory);
    if (proofLength <= 0 || (size_t)proofLength >= sizeof(proofPath)) {
        return 4;
    }
    uid_t realUid = getuid();
    uid_t effectiveUid = geteuid();
    int fd = open(proofPath, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd >= 0) {
        char line[1024] = {0};
        int length = snprintf(line, sizeof(line),
            "uid=%u euid=%u getuid=%u geteuid=%u pid=%d executable=%s\n",
            (unsigned)realUid, (unsigned)effectiveUid,
            (unsigned)getuid(), (unsigned)geteuid(),
            (int)getpid(), executable);
        if (length > 0 && (size_t)length < sizeof(line)) {
            write(fd, line, (size_t)length);
        }
        fsync(fd);
        close(fd);
        chown(proofPath, 0, 0);
        chmod(proofPath, 0644);
    }
    for (;;) {
        sleep(60);
    }
    return 0;
}

static NSString *SystemValue(const char *name)
{
    size_t size = 0;
    if (sysctlbyname(name, NULL, &size, NULL, 0) != 0 || size < 2) {
        return @"?";
    }

    NSMutableData *data = [NSMutableData dataWithLength:size];
    if (sysctlbyname(name, data.mutableBytes, &size, NULL, 0) != 0) {
        return @"?";
    }
    return [NSString stringWithUTF8String:data.bytes] ?: @"?";
}

static void TerminusConsole(NSString *line)
{
    if (!line.length) return;
    fprintf(stderr, "TERMINUS %s\n", line.UTF8String);
    fflush(stderr);
}

@interface TerminusViewController : UIViewController
@property(nonatomic) UITextView *output;
@property(nonatomic) UIButton *runButton;
@property(nonatomic) NSMutableArray<NSString *> *pendingLogs;
@property(nonatomic) BOOL logFlushPending;
@property(nonatomic) BOOL running;
@property(nonatomic) BOOL autoStarted;
@end

@implementation TerminusViewController

- (NSString *)headerText
{
    return [NSString stringWithFormat:
        @"Terminus\n%@ / %@\n\nTap RUN TESTS to initialize and verify kernel I/O.\n",
        SystemValue("hw.machine"), SystemValue("kern.osversion")];
}

- (void)viewDidLoad
{
    [super viewDidLoad];
    self.view.backgroundColor = UIColor.blackColor;

    self.output = [UITextView new];
    self.output.translatesAutoresizingMaskIntoConstraints = NO;
    self.output.backgroundColor = UIColor.blackColor;
    self.output.textColor = UIColor.whiteColor;
    self.output.font = [UIFont monospacedSystemFontOfSize:12
                                                   weight:UIFontWeightRegular];
    self.output.editable = NO;
    self.output.alwaysBounceVertical = YES;
    self.output.text = self.headerText;
    self.pendingLogs = [NSMutableArray array];

    self.runButton = [UIButton buttonWithType:UIButtonTypeSystem];
    self.runButton.translatesAutoresizingMaskIntoConstraints = NO;
    self.runButton.backgroundColor = UIColor.whiteColor;
    self.runButton.tintColor = UIColor.blackColor;
    self.runButton.titleLabel.font = [UIFont monospacedSystemFontOfSize:14
                                                               weight:UIFontWeightSemibold];
    [self.runButton setTitle:@"RUN TESTS" forState:UIControlStateNormal];
    [self.runButton addTarget:self action:@selector(run)
             forControlEvents:UIControlEventTouchUpInside];

    [self.view addSubview:self.output];
    [self.view addSubview:self.runButton];
    UILayoutGuide *safe = self.view.safeAreaLayoutGuide;
    [NSLayoutConstraint activateConstraints:@[
        [self.output.topAnchor constraintEqualToAnchor:safe.topAnchor],
        [self.output.leadingAnchor constraintEqualToAnchor:safe.leadingAnchor
                                                  constant:12],
        [self.output.trailingAnchor constraintEqualToAnchor:safe.trailingAnchor
                                                   constant:-12],
        [self.output.bottomAnchor constraintEqualToAnchor:self.runButton.topAnchor],
        [self.runButton.leadingAnchor constraintEqualToAnchor:self.output.leadingAnchor],
        [self.runButton.trailingAnchor constraintEqualToAnchor:self.output.trailingAnchor],
        [self.runButton.bottomAnchor constraintEqualToAnchor:safe.bottomAnchor
                                                    constant:-10],
        [self.runButton.heightAnchor constraintEqualToConstant:44],
    ]];
}

- (void)viewDidAppear:(BOOL)animated
{
    [super viewDidAppear:animated];
    NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
    BOOL noArguments = arguments.count <= 1;
    if (self.autoStarted ||
        (!noArguments && ![arguments containsObject:@"--auto"])) {
        return;
    }
    self.autoStarted = YES;
    if (noArguments) {
        // airbridge launches without argv; make that launch run the SPTM
        // stale-GMMU-mapping / UPT page-table injection experiment.
        setenv("TERMINUS_DEFAULT_SPTM_BYPASS", "1", 1);
    }
    [UIApplication sharedApplication].idleTimerDisabled = YES;
    [self run];
}

- (void)appendNow:(NSString *)line
{
    self.output.text = [self.output.text stringByAppendingFormat:@"%@\n", line];
    [self.output scrollRangeToVisible:NSMakeRange(self.output.text.length, 0)];
}

- (void)flushLogs
{
    if (!self.pendingLogs.count) return;
    [self appendNow:[self.pendingLogs componentsJoinedByString:@"\n"]];
    [self.pendingLogs removeAllObjects];
}

- (void)append:(NSString *)line
{
    if (!line.length) return;
    TerminusConsole(line);
    dispatch_async(dispatch_get_main_queue(), ^{
        [self flushLogs];
        [self appendNow:line];
    });
}

- (void)appendLog:(NSString *)line
{
    if (!line.length) return;
    TerminusConsole(line);
    dispatch_async(dispatch_get_main_queue(), ^{
        [self.pendingLogs addObject:line];
        if (self.logFlushPending) return;
        self.logFlushPending = YES;
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 250 * NSEC_PER_MSEC),
                       dispatch_get_main_queue(), ^{
            self.logFlushPending = NO;
            [self flushLogs];
        });
    });
}

- (void)appendStage:(NSString *)title
{
    [self append:[NSString stringWithFormat:@"\n== %@ ==", title]];
}

- (void)setRunTitle:(NSString *)title
{
    dispatch_async(dispatch_get_main_queue(), ^{
        [self.runButton setTitle:title forState:UIControlStateNormal];
    });
}

- (void)finish:(int)status
{
    dispatch_async(dispatch_get_main_queue(), ^{
        self.running = NO;
        self.runButton.enabled = status != KRWStatusOK;
        [self.runButton setTitle:status == KRWStatusOK ? @"PASS" : @"TRY AGAIN"
                         forState:UIControlStateNormal];
    });
}

- (void)run
{
    if (self.running) return;
    self.running = YES;
    self.runButton.enabled = NO;
    self.output.text = self.headerText;
    [self.runButton setTitle:@"INITIALIZING" forState:UIControlStateNormal];
    [self appendStage:@"1/2  Initialize"];
    [self append:@"Resolving KASLR and preparing the kernel primitive."];

    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
        NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
        BOOL kaslrOnly = [arguments containsObject:@"--kaslr-only"];
        BOOL standardProofDuringInit =
            [arguments containsObject:@"--krw-proof"];
        BOOL bulkProofDuringInit =
            [arguments containsObject:@"--fast-bulk-rw-proof"];
        BOOL proofDuringInit = standardProofDuringInit || bulkProofDuringInit;
        krw_log_block_t logger = ^(NSString *line) {
            [self appendLog:line];
        };
        int status = krw_init(logger);

        if (status == KRWStatusSlideStaged) {
            if (kaslrOnly) {
                [self appendStage:@"PASS"];
                [self append:@"KASLR slide resolved and cached for this boot."];
                [self finish:KRWStatusOK];
                return;
            }
            [self append:@"KASLR slide cached. Continuing initialization."];
            status = krw_init(logger);
        }
        if (status != KRWStatusOK) {
            [self appendStage:@"FAIL"];
            [self append:krw_last_error() ?: @"Initialization failed."];
            [self finish:status];
            return;
        }

        NSString *machine = [SystemValue("hw.machine") lowercaseString];
        NSString *build = SystemValue("kern.osversion");
        // A zero read guard is reported only after this session has opened
        // its socket carrier and stopped ANE. Select its cleanup path from
        // that live state rather than from a fixed device name.
        KRWInfo sessionInfo = krw_info();
        BOOL stableSocket = sessionInfo.primitiveReadSize == sizeof(uint64_t) &&
            sessionInfo.sourceGuardSize == 0;
        NSString *suite = @"kernel I/O conformance";
        if (stableSocket) {
            suite = @"stable socket regression";
        } else if (bulkProofDuringInit) {
            suite = @"bulk regression";
        } else if ([machine isEqualToString:@"iphone19,4"] &&
                   [build isEqualToString:@"24A94425"]) {
            suite = @"libkrw conformance";
        }
        BOOL signalScan = [arguments containsObject:@"--signal-root-scan"];
        BOOL signalExploit = [arguments containsObject:@"--signal-root"] ||
            [arguments containsObject:@"--signal-self"];
        if (signalScan || signalExploit) {
            [self setRunTitle:signalScan ? @"SCANNING" : @"SIGNALING"];
            [self appendStage:[NSString stringWithFormat:@"2/2  %@",
                signalScan ? @"root daemon scan" : @"root signal frame"]];
            [self append:signalScan ?
                @"Walking allproc from kernproc and reporting root processes read-only." :
                @"Arming a root daemon signal-frame command through the kernel relay."];
            BOOL signalOK = krw_signal_root_run(logger, signalScan);
            NSString *signalError = signalOK ? nil :
                [krw_last_error() ?: @"root signal path failed" copy];
            status = krw_deinit();
            if (status != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self append:[NSString stringWithFormat:
                    @"Socket cleanup failed: %@", krw_last_error()]];
                [self finish:status];
                return;
            }
            if (!signalOK) {
                [self appendStage:@"FAIL"];
                [self append:signalError ?: @"Root signal path failed."];
                [self finish:KRWStatusPrimitiveFailed];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:signalScan ?
                @"Root daemon scan passed." : @"Root signal command executed."];
            [self finish:KRWStatusOK];
            return;
        }

        if ([arguments containsObject:@"--sptm-probe"]) {
            [self setRunTitle:@"SPTM PROBE"];
            [self appendStage:@"2/2  SPTM probe"];
            [self append:@"Reading SPTM retype-gate globals and tables "
                @"through the kernel I/O primitive (read-only)."];
            BOOL probeOK = krw_sptm_probe();
            NSString *probeError = probeOK ? nil :
                [krw_last_error() ?: @"SPTM probe failed" copy];
            status = krw_deinit();
            if (status != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self append:[NSString stringWithFormat:
                    @"Socket cleanup failed: %@", krw_last_error()]];
                [self finish:status];
                return;
            }
            if (!probeOK) {
                [self appendStage:@"FAIL"];
                [self append:probeError ?: @"SPTM probe failed."];
                [self finish:KRWStatusPrimitiveFailed];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"SPTM probe completed."];
            [self finish:KRWStatusOK];
            return;
        }

        if ([arguments containsObject:@"--sptm-bypass"] ||
            [NSProcessInfo.processInfo.environment[@"TERMINUS_DEFAULT_SPTM_BYPASS"] boolValue]) {
            [self setRunTitle:@"SPTM BYPASS"];
            [self appendStage:@"2/2  SPTM GPU stale-mapping probe"];
            [self append:@"Mapping user pages into the GPU GMMU, releasing "
                @"the CPU pages, forcing page-table churn, and classifying "
                @"what physical page the stale GMMU translation resolves to."];
            BOOL bypassOK = sptm_bypass_run(logger);
            NSString *bypassError = bypassOK ? nil :
                [krw_last_error() ?: @"SPTM bypass probe failed" copy];
            status = krw_deinit();
            if (status != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self append:[NSString stringWithFormat:
                    @"Socket cleanup failed: %@", krw_last_error()]];
                [self finish:status];
                return;
            }
            if (!bypassOK) {
                [self appendStage:@"FAIL"];
                [self append:bypassError ?: @"SPTM bypass probe failed."];
                [self finish:KRWStatusPrimitiveFailed];
                return;
            }
            [self appendStage:@"PASS"];
            [self append:@"SPTM bypass probe completed."];
            [self finish:KRWStatusOK];
            return;
        }

        if (stableSocket || !proofDuringInit) {
            [self setRunTitle:@"TESTING"];
            [self appendStage:[NSString stringWithFormat:@"2/2  %@", suite]];
            [self append:stableSocket ?
                @"Checking a kernel read, write, restore, and 128 socket reads." :
                @"Verifying read, write, allocation and exact restore."];
            status = krw_run_probe();
            if (status != KRWStatusOK) {
                NSString *proofError = [krw_last_error() copy];
                if (stableSocket) {
                    int closeStatus = krw_deinit();
                    if (closeStatus != KRWStatusOK) {
                        [self append:[NSString stringWithFormat:
                            @"Cleanup failed: %@", krw_last_error()]];
                    }
                }
                [self appendStage:@"FAIL"];
                [self append:proofError ?: @"Conformance failed."];
                [self finish:status];
                return;
            }
        }

        KRWInfo info = krw_info();
        if (stableSocket) {
            status = krw_deinit();
            if (status != KRWStatusOK) {
                [self appendStage:@"FAIL"];
                [self append:[NSString stringWithFormat:
                    @"Socket cleanup failed: %@", krw_last_error()]];
                [self finish:status];
                return;
            }
        }
        [self appendStage:@"PASS"];
        [self append:[NSString stringWithFormat:@"%@ passed.", suite]];
        [self append:[NSString stringWithFormat:
            @"Kernel base: %#llx\nKernel slide: %#llx\nCapabilities: %#llx",
            info.kernelBase, info.kernelSlide, info.capabilities]];
        [self finish:KRWStatusOK];
    });
}

@end


@interface TerminusSceneDelegate : UIResponder <UIWindowSceneDelegate>
@property(nonatomic) UIWindow *window;
@end

@implementation TerminusSceneDelegate

- (void)scene:(UIScene *)scene
    willConnectToSession:(UISceneSession *)session
                 options:(UISceneConnectionOptions *)options
{
    (void)session;
    (void)options;
    if (![scene isKindOfClass:UIWindowScene.class]) return;

    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    self.window.rootViewController = [TerminusViewController new];
    [self.window makeKeyAndVisible];
}

@end


@interface TerminusAppDelegate : UIResponder <UIApplicationDelegate>
@end

@implementation TerminusAppDelegate

- (BOOL)application:(UIApplication *)application
    didFinishLaunchingWithOptions:(NSDictionary *)options
{
    (void)options;
    application.idleTimerDisabled = YES;
    return YES;
}

@end


int main(int argc, char *argv[])
{
    if (getuid() == 0 || geteuid() == 0) {
        return TerminusRootHelperMain();
    }
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil,
            NSStringFromClass(TerminusAppDelegate.class));
    }
}
