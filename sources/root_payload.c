#include <dlfcn.h>
#include <fcntl.h>
#include <limits.h>
#include <notify.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* Patched in-memory by Terminus before writing the dylib to its tmp dir. */
char gTerminusContainer[256] = "@TERMINUS_CONTAINER@";

static void TerminusWriteProof(const char *path, const char *dylibPath)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        return;
    }
    char line[1024];
    int length = snprintf(line, sizeof(line),
        "uid=%u euid=%u getuid=%u geteuid=%u pid=%d dylib=%s\n",
        (unsigned)getuid(), (unsigned)geteuid(),
        (unsigned)getuid(), (unsigned)geteuid(),
        (int)getpid(), dylibPath ? dylibPath : "?");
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
static void TerminusRootPayloadLoad(void)
{
    uid_t realUid = getuid();
    uid_t effectiveUid = geteuid();

    /* First prove dylib load and report whether this is a real root process. */
    (void)notify_post("com.0xjohnny.Terminus.payload");
    if (realUid == 0 && effectiveUid == 0) {
        (void)notify_post("com.0xjohnny.Terminus.rootproof");
    } else {
        (void)notify_post("com.0xjohnny.Terminus.nonroot");
    }

    Dl_info info;
    memset(&info, 0, sizeof(info));
    if (dladdr((void *)&TerminusRootPayloadLoad, &info) == 0 ||
        info.dli_fname == NULL) {
        return;
    }

    char container[PATH_MAX];
    if (gTerminusContainer[0] != '@' && gTerminusContainer[0] != '\0') {
        if (strlcpy(container, gTerminusContainer, sizeof(container)) >=
            sizeof(container)) {
            return;
        }
    } else {
        if (strlcpy(container, info.dli_fname, sizeof(container)) >=
            sizeof(container)) {
            return;
        }
        /* dli_fname is <container>/tmp/<name>: strip filename and tmp. */
        char *slash = strrchr(container, '/');
        if (slash == NULL) return;
        *slash = '\0';
        slash = strrchr(container, '/');
        if (slash == NULL) return;
        *slash = '\0';
    }

    char proofPath[PATH_MAX];
    int proofLength = snprintf(proofPath, sizeof(proofPath),
        "%s/Documents/r", container);
    if (proofLength > 0 && (size_t)proofLength < sizeof(proofPath)) {
        TerminusWriteProof(proofPath, info.dli_fname);
    }
    proofLength = snprintf(proofPath, sizeof(proofPath),
        "%s/tmp/r", container);
    if (proofLength > 0 && (size_t)proofLength < sizeof(proofPath)) {
        TerminusWriteProof(proofPath, info.dli_fname);
    }

    /* Keep the calling root daemon thread alive briefly so the constructor
     * side effects are observable before the interrupted thread returns. */
    sleep(3);
}
