/* Observe only the two pinned checker executables directly under the replay driver. */
#include <errno.h>
#include <inttypes.h>
#include <libproc.h>
#include <limits.h>
#include <mach/mach_time.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

static int usage(pid_t pid, struct rusage_info_v4 *info) {
    return proc_pid_rusage(pid, RUSAGE_INFO_V4, (rusage_info_t *)info);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: darwin_checker_usage DRIVER_PID PINNED_BIN_DIRECTORY\n");
        return 2;
    }
    char *end = NULL;
    long value = strtol(argv[1], &end, 10);
    if (*end || value < 1 || value > INT_MAX) return 2;
    pid_t parent = (pid_t)value;
    char directory[PATH_MAX];
    if (!realpath(argv[2], directory)) return 2;
    char allowed[2][PROC_PIDPATHINFO_MAXSIZE];
    const char *names[2] = {"con-ron", "leanchecker"};
    for (int k=0; k<2; k++) {
        if (snprintf(allowed[k], sizeof(allowed[k]), "%s/%s", directory, names[k])
            >= (int)sizeof(allowed[k])) return 2;
    }
    struct rusage_info_v4 start = {0};
    if (usage(parent, &start)) { perror("read replay driver"); return 1; }
    mach_timebase_info_data_t clock;
    if (mach_timebase_info(&clock) != KERN_SUCCESS || !clock.denom) return 1;
    printf("{\"timebase_numer\":%u,\"timebase_denom\":%u,\"poll_seconds\":5}\n", clock.numer, clock.denom);
    int observed = 0;
    for (;;) {
        struct rusage_info_v4 driver = {0};
        if (usage(parent, &driver) || driver.ri_proc_start_abstime != start.ri_proc_start_abstime) break;
        pid_t children[16];
        int bytes = proc_listpids(PROC_PPID_ONLY, (uint32_t)parent, children, sizeof(children));
        if (bytes < 0 || bytes == sizeof(children)) return 1;
        for (size_t j=0; j<(size_t)bytes/sizeof(*children); j++) {
            char path[PROC_PIDPATHINFO_MAXSIZE] = {0};
            if (proc_pidpath(children[j], path, sizeof(path)) <= 0) continue;
            for (int k=0; k<2; k++) {
                if (strcmp(allowed[k], path)) continue;
                struct rusage_info_v4 child = {0};
                if (usage(children[j], &child)) continue;
                time_t now = time(NULL);
                printf("{\"epoch\":%lld,\"tool\":\"%s\",\"user_ticks\":%" PRIu64
                       ",\"system_ticks\":%" PRIu64 ",\"footprint_bytes\":%" PRIu64
                       ",\"peak_footprint_bytes\":%" PRIu64 ",\"driver_reaped_user_ticks\":%" PRIu64
                       ",\"driver_reaped_system_ticks\":%" PRIu64 "}\n",
                       (long long)now, names[k], child.ri_user_time, child.ri_system_time,
                       child.ri_phys_footprint, child.ri_lifetime_max_phys_footprint,
                       driver.ri_child_user_time, driver.ri_child_system_time);
                observed = 1;
            }
        }
        fflush(stdout);
        sleep(5);
    }
    return observed ? 0 : 1;
}
