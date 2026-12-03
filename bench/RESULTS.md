# Throughput benchmark results (mvcc-and-super-enhance)

Benchmark: `jomodb-bench` (bench/throughput.cpp). Each
configuration runs 3 times; the median committed ops/sec is
reported. Each thread runs a fixed 4000 committed transactions
(1500 for shared-write) after a warm-up that is not timed: 300
transactions per thread for the disjoint workloads, 100
read-modify-write attempts per thread for shared-write. A
transaction here is one single-key read-modify-write (write
workloads) or one single-key read (disjoint-read), committed
through the full WAL path.

**These results supersede the pre-enhancement results
previously recorded here.** The concurrency model changed
underneath the benchmark: SS2PL-NoWait became MVCC snapshot
reads plus strict 2PL with *waiting* locks and deadlock
detection, and the WAL became an ARIES segmented log with
fuzzy checkpoints and full-page images. Absolute numbers are
therefore not directly comparable to the old ones; where the
old numbers are mentioned below it is for orientation only.

Two harness repairs were needed to run the old program against
the new code at all; neither changes a workload, a count, or
the warm-up:

- `cleanup()` now also unlinks the WAL segment files
  (`<db>.wal.NNNNNNNNNN`). It previously removed only the base
  file and the pre-ARIES single WAL file, after which the next
  open of the same path refused the database (a segment family
  with no meta page is not a fresh database) and repetitions
  2–3 of every configuration silently scored zero.
- An opt-in environment variable (`JOMODB_BENCH_LOG_DIR`)
  makes the harness write a `<db>.conf` next to each benchmark
  database that enables the text log for that database. The
  config sets nothing else, so the measured runs below use
  stock settings throughout — checkpoint interval 300 s, WAL
  threshold 64 MiB, vacuum interval 600 s, vacuum
  garbage-share trigger 20 %, buffer pool 1024 frames. The
  background-event counts in this report come from those logs.
  (A second variable, `JOMODB_BENCH_CONF_EXTRA`, appends extra
  config lines; it was used only for the labelled diagnostic
  variant at the end of this report.)

## Environment

- Machine: Muse's Linux VM (shared host)
- CPU: AMD EPYC 9D25 126-Core Processor, `nproc` = 4 logical
  cores
- **Caveat: the VM has a shared ~1.5-CPU quota** — verified
  again for these runs: process CPU time / wall time for
  disjoint-write (Debug) is 1.00 at 1 thread and 1.42 / 1.44 /
  1.45 at 2 / 4 / 8 threads. The process saturates the quota
  from 2 threads on; scaling expectations must be read
  against the quota, not against `nproc`.
- Kernel: Linux 7.0.0-44-generic x86_64
- Compiler: g++ 13.3.0, `-std=c++23`
- Database files under /tmp (tmpfs; fsync is nearly free
  there, so these numbers do not include real device sync
  latency)

## Results (project Debug build)

Committed ops/sec, median of 3 runs:

| Workload       | 1 thread | 2 threads | 4 threads | 8 threads |
|----------------|---------:|----------:|----------:|----------:|
| disjoint-write |    1,239 |     1,653 |     1,467 |     1,403 |
| disjoint-read  |   49,773 |    83,699 |    56,260 |    44,201 |
| shared-write   |     —    |     —     |     —     |     —     |

shared-write produces no number under stock settings: the
measured phase does not terminate at any thread count. See
"BufferFull" below.

## Results (Release build, -O2)

Committed ops/sec, median of 3 runs:

| Workload       | 1 thread | 2 threads | 4 threads | 8 threads |
|----------------|---------:|----------:|----------:|----------:|
| disjoint-write |    7,437 |     9,887 |     8,080 |     7,316 |
| disjoint-read  |  501,528 |   620,557 |   560,005 |   252,524 |
| shared-write   |     —    |     —     |     —     |     —     |

The Release disjoint-read repetitions finish in tens of
milliseconds and are correspondingly noisy (the 8-thread
median is one slow repetition away from the 4-thread value);
read them as an order of magnitude, as with the previous
report.

## Aborts

The harness counts a failed transaction attempt as an abort
and, for shared-write, retries it. Under the new lock manager
the two failure kinds must be reported separately:

- **Lock aborts (deadlock victims and lock-wait timeouts):
  zero, everywhere.** Both disjoint workloads record zero
  aborts at every thread count in both builds (no lock
  conflicts, as constructed). For shared-write, the text logs
  of every run contain no `[deadlock]` event at all, and the
  attribution probes below saw no `TxAborted` either: these
  transactions each touch a single key, so they cannot form a
  wait cycle, and a wait on one hot key is short. Where the
  old code aborted and retried under contention (NoWait), the
  new code waits.
- **BufferFull failures: see the next section.** They are not
  lock aborts and are not folded into any abort count here.

## BufferFull: why shared-write does not terminate

`Error::BufferFull` has two sources in the code: buffer-pool
exhaustion (no unpinned frame) and the one-leaf version-chain
bound (design-mvcc/01 §3.3: all retained versions of one key
must fit in a single 4 KiB leaf page). A probe replicating
the shared-write workload exactly (same keys, seeds and
counts, with per-call error tallies) attributes the failure
unambiguously to the second source:

- 1 thread: the first 600 commits are clean; `put` →
  BufferFull failures have begun by attempt 603; progress
  slows as key after key reaches the bound, and stops
  permanently at **861 of 1500 commits**. Every subsequent
  attempt (59,139 of them, up to the probe's cap) fails with
  `put` → BufferFull. Zero `TxAborted`.
- 4 threads: **561 of 6000 commits**, then the same stall;
  59,439 failures, all `put` → BufferFull, zero `TxAborted`.

The arithmetic is inherent to the workload as constructed:
1500 commits per thread over 16 keys is ~94 updates per key
even at 1 thread, while a leaf holds only on the order of
30–60 versions of a key with a 64-byte value (a version cell
is ~120–130 bytes). The old code kept one version per key, so
the workload never approached any such bound. Vacuum is the
designed relief, but under stock settings it never fires
inside these runs (next section): the interval is 600 s, and
the garbage-share trigger divides ~0.1 MB of dead-version
bytes by the whole database file — which leaf splits have
grown to ~4 MB — for a share of ~2–3 %, far under 20 %.

While stalled, the retries are not free: each failed `put`
still splits leaves and logs page images, so the WAL grows
at ~2.9 MB/s (Debug, 1 thread) and the 64 MiB checkpoint
threshold fires every ~22 s (Debug) or ~1.8 s (Release).
The process burns its full CPU quota producing log, not
commits. The stock shared-write runs were stopped during
the first repetition (≈90 s Debug, ≈97 s Release) once
non-termination was established.

## Background events during the stock runs

Counted from the text logs, per database instance (one
instance = one repetition of one configuration). Every
instance additionally shows the two sharp checkpoints that
bracket it — one at creation, one at shutdown — which are
open/close bookkeeping, not background work, and are not
counted here.

- **Vacuum rounds: none, in any instance of any workload in
  either build.** The 600 s interval exceeds every instance
  lifetime (≤ 25 s), the garbage-share arm peaked far below
  its 20 % trigger (see above), and the workloads perform no
  deletes for the delete-count arm.
- **Background checkpoints (fuzzy, `wal_threshold` trigger;
  the 300 s interval arm was never reached):**
  - disjoint-write, Debug: 1 per repetition at 4 threads
    (≈ +7.1 to +7.8 s into the instance), 3 per repetition
    at 8 threads (≈ +7.4 s, +15.7 s, +23.5 s); none at 1–2
    threads (a repetition's WAL stays under 64 MiB).
  - disjoint-write, Release: the same counts (1 at 4
    threads, 3 at 8) inside the much shorter instances.
  - disjoint-read: none (read-only transactions write no
    WAL; the population transaction is far below the
    threshold).
  - shared-write (the stopped first repetitions): 4 in
    89.4 s (Debug) and 54 in 97.0 s (Release), all
    `wal_threshold`, all fuelled by the failure spin
    described above; each truncated the log as designed.
- **Deadlock events: none, in any log.**

The checkpoint counts also quantify the write path's WAL
appetite: a disjoint-write repetition at 8 threads appends
at least 3 × 64 MiB ≈ 192 MiB of WAL for 32,000 committed
transactions — roughly 6 KB of log per committed
transaction, dominated by leaf-split records and full-page
images as version chains grow and leaves split (the
checkpoints at 4–8 threads report ~1,014–1,024 dirty pages
of the 1,024-frame pool). This, plus MVCC version
maintenance, is why the write rates above are far below the
pre-enhancement code's (Debug disjoint-write 1,239 vs
16,584 ops/sec at 1 thread): the comparison is between two
different durability/concurrency designs, not two tunings of
one design. Read rates are much closer to the old code
(Release disjoint-read 501,528 vs 709k at 1 thread).

## Scaling note

Disjoint-write scales from 1 to 2 threads (×1.33 Debug,
×1.33 Release) and then plateaus — the same shape as before,
and the CPU/wall ratios above attribute it to the same
cause: the ~1.5-CPU quota is saturated from 2 threads on, so
more threads cannot add CPU. Per-operation CPU cost
(Debug disjoint-write) grows from ~770 µs at 1 thread to
~1,020 µs at 8 threads; the growth coincides with the
thread counts at which in-run checkpoints start flushing
~1,000 dirty pages inside the measured window. Disjoint-read
scales to 2 threads and declines after, within repetition
noise. Nothing in these runs contradicts the quota
attribution; equally, nothing here can demonstrate scaling
beyond ~1.5 cores on this VM.

## Diagnostic variants (not stock results)

Two follow-up runs isolate the BufferFull cause. They are
diagnostics, not benchmark results:

1. **Vacuum interval 1 s** (Debug bench, everything else
   stock; config line `vacuum.interval_seconds = 1` added
   through the harness's diagnostic variable): shared-write
   at 1 thread **completes** — median 1,277 ops/sec, with
   137–165 BufferFull failures per 1500 commits, each
   transient and retried successfully after a later round.
   The log shows vacuum rounds firing back-to-back on the
   garbage-share arm (~200 rounds/s, nearly all collecting)
   once the first interval round starts them. At 2 threads
   the first repetition had still not finished after 371 s
   when the run was stopped (rounds mostly idle under
   two-thread snapshot pinning; 22 `wal_threshold`
   checkpoints in that window), so the cadence fix is
   complete at 1 thread and only partial under contention
   within any practical measurement window. Disjoint-write
   with the same setting scored 1,270 / 1,666 / 1,417 /
   1,333 — statistically the stock numbers; no interval
   round reported work.
2. **Buffer pool 16,384 frames** (probe runs; the pool size
   cannot be varied through the benchmark's config file —
   on the public open path `Options::frame_count` overrides
   the `frame_count` config key — so the probe passes it
   through `Options`): the stall point is identical to the
   commit — 861 commits at 1 thread, 561 at 4 threads, same
   BufferFull tallies. Pool exhaustion is excluded.

Conclusion: the shared-write failure is the one-leaf
version-chain bound interacting with vacuum's stock
cadence, exactly the relief path design-mvcc/01 §3.3 names.
The workload as parameterised (1500 commits/thread over 16
keys) needs either a vacuum cadence far shorter than the
stock 600 s / 20 % defaults or a larger version budget per
leaf; under stock settings it has no finite running time,
and no ops/sec figure is reported for it.

## Evidence

Per-run outputs and database text logs for the diagnostic
variants (vacuum-cadence and 16,384-frame probe runs) are kept
with the project's working copy (bench-runs/), together with
the probe source (jomodb-probes/). The headline stock numbers
were reproduced within noise by an independent re-run during
review (all medians within ~4 %, most within 1 %); the probe
stall counts (861 commits at both pool sizes) reproduced
exactly.
