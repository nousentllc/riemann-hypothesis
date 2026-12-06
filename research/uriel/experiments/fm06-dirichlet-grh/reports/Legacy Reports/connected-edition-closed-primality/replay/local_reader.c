/* Inspect only a child checker and release consumed blocks of the private replay file. */
#include <fcntl.h>
#include <libproc.h>
#include <stdint.h>
#include <sys/proc_info.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <unistd.h>
int fm_sample(int pid, uint64_t inode, uint64_t *rss, uint64_t *footprint, int64_t *offset) {
    struct rusage_info_v2 u = {0};
    if (proc_pid_rusage(pid, RUSAGE_INFO_V2, (rusage_info_t *)&u)) return -1;
    *rss = u.ri_resident_size; *footprint = u.ri_phys_footprint; *offset = -1;
    struct proc_fdinfo fds[128];
    int n = proc_pidinfo(pid,PROC_PIDLISTFDS,0,fds,sizeof fds);
    if (n < 0 || n == sizeof fds) return -2;
    for (size_t i=0; i<(size_t)n/sizeof *fds; i++) {
        if(fds[i].proc_fdtype != PROX_FDTYPE_VNODE) continue;
        struct vnode_fdinfo v = {0};
        if (proc_pidfdinfo(pid,fds[i].proc_fd,PROC_PIDFDVNODEINFO,&v,sizeof v)==sizeof v
            && v.pvi.vi_stat.vst_ino==inode && v.pfi.fi_offset>*offset) *offset=v.pfi.fi_offset;
    }
    return 0;
}
int fm_punch(int fd, int64_t offset, int64_t length) {
    struct fpunchhole h={0};
    h.fp_offset=offset; h.fp_length=length;
    return fcntl(fd,F_PUNCHHOLE,&h);
}
