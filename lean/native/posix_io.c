/* JomoDB Lean port — POSIX shim behind JomoDB/File.lean.
 *
 * This file plays exactly the role decision D2 assigns to the C++
 * File class: it is the single place where the platform C interface
 * is wrapped. Lean's IO.FS.Handle offers neither positioned I/O
 * (no seek) nor fsync, so the operations the C++ File class wraps
 * (::open, ::close, ::pread, ::pwrite, ::fsync, ::fdatasync,
 * ::fstat) plus ::rename and a directory fsync for the D8(b)
 * rebuild are bound here. Everything above this layer is pure Lean.
 *
 * Conventions: fallible operations return the errno (0 = success)
 * alongside their result, mirroring how the C++ preserves errno in
 * ErrorState.os_error. pread/pwrite loop over EINTR and short
 * transfers exactly like File::read_at / File::write_at; a short
 * read at EOF and a zero-progress write are reported by a short
 * byte count with errno 0, which the Lean side maps to Error::Io
 * with an empty os_error, as the C++ does.
 */
#include <lean/lean.h>

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <unistd.h>

static lean_obj_res io_ok(lean_obj_arg v) { return lean_io_result_mk_ok(v); }

static lean_obj_res mk_pair(lean_obj_arg a, lean_obj_arg b) {
    lean_obj_res p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a);
    lean_ctor_set(p, 1, b);
    return p;
}

static lean_obj_res pair_i32_i32(int32_t a, int32_t b) {
    return io_ok(mk_pair(lean_box_uint32((uint32_t)a),
                         lean_box_uint32((uint32_t)b)));
}

static lean_obj_res pair_u64_i32(uint64_t a, int32_t b) {
    return io_ok(mk_pair(lean_box_uint64(a),
                         lean_box_uint32((uint32_t)b)));
}

/* (fd, errno); fd = -1 on failure. */
lean_obj_res jomo_posix_open(lean_obj_arg path, int32_t flags, int32_t mode,
                             lean_obj_arg w) {
    int fd = open(lean_string_cstr(path), (int)flags, (mode_t)mode);
    return pair_i32_i32(fd, fd < 0 ? errno : 0);
}

lean_obj_res jomo_posix_close(int32_t fd, lean_obj_arg w) {
    if (fd >= 0) {
        close((int)fd);
    }
    return io_ok(lean_box(0));
}

/* (bytes read, errno): the byte array is short exactly at EOF. */
lean_obj_res jomo_posix_pread(int32_t fd, uint64_t offset, uint64_t count,
                              lean_obj_arg w) {
    lean_obj_res arr = lean_alloc_sarray(1, 0, (size_t)count);
    uint8_t *buf = lean_sarray_cptr(arr);
    size_t done = 0;
    int err = 0;
    while (done < (size_t)count) {
        ssize_t n = pread((int)fd, buf + done, (size_t)count - done,
                          (off_t)(offset + done));
        if (n < 0) {
            if (errno == EINTR) continue;
            err = errno;
            break;
        }
        if (n == 0) break; /* EOF: short read */
        done += (size_t)n;
    }
    ((lean_sarray_object *)arr)->m_size = done;
    return io_ok(mk_pair(arr, lean_box_uint32((uint32_t)err)));
}

/* (bytes written, errno). */
lean_obj_res jomo_posix_pwrite(int32_t fd, uint64_t offset, lean_obj_arg data,
                               lean_obj_arg w) {
    size_t count = lean_sarray_size(data);
    const uint8_t *buf = lean_sarray_cptr(data);
    size_t done = 0;
    int err = 0;
    while (done < count) {
        ssize_t n = pwrite((int)fd, buf + done, count - done,
                           (off_t)(offset + done));
        if (n < 0) {
            if (errno == EINTR) continue;
            err = errno;
            break;
        }
        if (n == 0) break; /* no progress: caller reports Io */
        done += (size_t)n;
    }
    return pair_u64_i32((uint64_t)done, err);
}

/* errno; data_only != 0 selects ::fdatasync (Linux). */
lean_obj_res jomo_posix_fsync(int32_t fd, uint8_t data_only, lean_obj_arg w) {
    int rc = data_only ? fdatasync((int)fd) : fsync((int)fd);
    return io_ok(lean_box_uint32((uint32_t)(rc != 0 ? errno : 0)));
}

/* (size, errno). */
lean_obj_res jomo_posix_fsize(int32_t fd, lean_obj_arg w) {
    struct stat st;
    if (fstat((int)fd, &st) != 0) {
        return pair_u64_i32(0, errno);
    }
    return pair_u64_i32((uint64_t)st.st_size, 0);
}

/* errno. */
lean_obj_res jomo_posix_rename(lean_obj_arg old_path, lean_obj_arg new_path,
                               lean_obj_arg w) {
    int rc = rename(lean_string_cstr(old_path), lean_string_cstr(new_path));
    return io_ok(lean_box_uint32((uint32_t)(rc != 0 ? errno : 0)));
}

/* Test-only fault injection, mirroring the C++ tx/shutdown test
 * technique: cap RLIMIT_FSIZE at `cap` bytes (saving the prior
 * limit and the prior SIGXFSZ handler, which is set to SIG_IGN so
 * an over-limit write fails with EFBIG instead of killing the
 * process). jomo_posix_restore_fsize restores both. Returns the
 * errno of the failing call, or 0. */
static struct rlimit saved_fsize_limit;
static void (*saved_xfsz_handler)(int) = SIG_DFL;
static int fsize_cap_active = 0;

lean_obj_res jomo_posix_cap_fsize(uint64_t cap, lean_obj_arg w) {
    if (getrlimit(RLIMIT_FSIZE, &saved_fsize_limit) != 0) {
        return io_ok(lean_box_uint32((uint32_t)errno));
    }
    saved_xfsz_handler = signal(SIGXFSZ, SIG_IGN);
    struct rlimit capped = saved_fsize_limit;
    capped.rlim_cur = (rlim_t)cap;
    if (setrlimit(RLIMIT_FSIZE, &capped) != 0) {
        int err = errno;
        signal(SIGXFSZ, saved_xfsz_handler);
        return io_ok(lean_box_uint32((uint32_t)err));
    }
    fsize_cap_active = 1;
    return io_ok(lean_box_uint32(0));
}

/* errno: restore the limit and handler saved by the cap call. */
lean_obj_res jomo_posix_restore_fsize(lean_obj_arg w) {
    if (!fsize_cap_active) {
        return io_ok(lean_box_uint32(0));
    }
    int err = 0;
    if (setrlimit(RLIMIT_FSIZE, &saved_fsize_limit) != 0) {
        err = errno;
    }
    signal(SIGXFSZ, saved_xfsz_handler);
    fsize_cap_active = 0;
    return io_ok(lean_box_uint32((uint32_t)err));
}

/* 1 if fd refers to a terminal (::isatty), else 0. Used by the
 * REPL (Cli/Main.lean) to decide whether to print its prompt,
 * exactly as src/cli/main.cpp does with ::isatty(STDIN_FILENO). */
lean_obj_res jomo_posix_isatty(int32_t fd, lean_obj_arg w) {
    (void)w;
    return lean_io_result_mk_ok(lean_box(isatty((int)fd) != 0 ? 1 : 0));
}

/* errno: open the directory, fsync it, close it (D8(b) step 4). */
lean_obj_res jomo_posix_sync_dir(lean_obj_arg path, lean_obj_arg w) {
    int fd = open(lean_string_cstr(path), O_RDONLY | O_DIRECTORY);
    if (fd < 0) {
        return io_ok(lean_box_uint32((uint32_t)errno));
    }
    int rc = fsync(fd);
    int err = rc != 0 ? errno : 0;
    close(fd);
    return io_ok(lean_box_uint32((uint32_t)err));
}
