# Throughput benchmark results (mvcc-and-super-enhance, post-spill)

Benchmark: `jomodb-bench` (bench/throughput.cpp). Each
configuration runs 3 times; the median committed ops/sec is
reported. Each thread runs a fixed 4000 committed transactions
(1500 for shared-write) after a warm-up that is not timed: 300
transactions per thread for the disjoint workloads, 100
read-modify-write attempts per thread for shared-write. A
transaction here is one single-key read-modify-write (write
workloads) or one single-key read (disjoint-read), committed
through the full WAL path.

**These results supersede the previous mvcc report recorded
here.** One design change separates the two measurements:
version chains now spill to overflow batches
(design-mvcc/01 §3.4) — when a key's in-leaf version segment
would grow past its placement budget (1,536 bytes), the oldest
versions move into a per-key overflow batch, so a chain is no
longer required to fit in a single leaf page. The one-leaf
chain bound that made shared-write non-terminating in the
previous report no longer exists. Leaf version cells also
grew from 48 to 56 bytes in the same change, which shifts the
other workloads' numbers somewhat. The concurrency model is
unchanged from the previous report: MVCC snapshot reads plus
strict 2PL with *waiting* locks and deadlock detection, over
an ARIES segmented WAL with fuzzy checkpoints and full-page
images.

Two harness repairs were needed to run the old program
against the post-enhancement code at all; neither changes a
workload, a count, or the warm-up:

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
  config lines; it was used only for the pre-spill diagnostic
  variants summarised in the historical note at the end of
  this report, never for the stock runs.)

## Environment

- Machine: Muse's Linux VM (shared host)
- CPU: AMD EPYC 9D64 88-Core Processor (the model string the
  host currently reports; the previous report's host reported
  a 9D25 — the VM's host CPU string changed between the two
  measurements, so cross-report deltas include a possible
  host component in addition to the code changes above),
  `nproc` = 4 logical cores
- **Caveat: the VM has a shared ~1.5-CPU quota** — verified
  again for these runs: process CPU time / wall time for
  disjoint-write (Debug) is 1.00 at 1 thread and 1.44 / 1.45 /
  1.44 at 2 / 4 / 8 threads. The process saturates the quota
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
| disjoint-write |      883 |     1,141 |       951 |       900 |
| disjoint-read  |   34,454 |    53,054 |    36,458 |    29,003 |
| shared-write   |      944 |     1,141 |     1,071 |     1,003 |

## Results (Release build, -O2)

Committed ops/sec, median of 3 runs:

| Workload       | 1 thread | 2 threads | 4 threads | 8 threads |
|----------------|---------:|----------:|----------:|----------:|
| disjoint-write |    6,245 |     6,579 |     5,331 |     4,842 |
| disjoint-read  |  453,942 |   410,052 |   370,258 |   172,533 |
| shared-write   |    6,710 |     7,799 |     6,415 |     5,685 |

The Release disjoint-read repetitions finish in tens of
milliseconds and are correspondingly noisy (the 8-thread
figure especially); read them as an order of magnitude, as
with the previous report.

**shared-write now completes at every thread count in both
builds** — the acceptance criterion for the spill change.
Every repetition committed the full 1500 transactions per
thread (1,500 / 3,000 / 6,000 / 12,000 total commits at
1 / 2 / 4 / 8 threads), with zero failed attempts of any
kind; see the next two sections.

Against the previous (pre-spill) report, the disjoint
numbers are lower — Debug disjoint-write 883 vs 1,239
ops/sec at 1 thread, Release disjoint-read 453,942 vs
501,528 — consistent with the larger 56-byte version cells
(more bytes moved per version, more split and full-page-image
work) and possibly with the host CPU change noted above.
The shape is unchanged: everything saturates at 2 threads
under the CPU quota.

## Aborts

The harness counts a failed transaction attempt as an abort
and, for shared-write, retries it. Both failure kinds are
zero in these runs:

- **Lock aborts (deadlock victims and lock-wait timeouts):
  zero, everywhere.** The disjoint workloads record zero
  aborts at every thread count in both builds (no lock
  conflicts, as constructed). shared-write also records zero:
  its transactions each touch a single key, so they cannot
  form a wait cycle, a wait on one hot key is short, and the
  text logs of every run contain no `[deadlock]` event.
  Where the pre-enhancement code aborted and retried under
  contention (NoWait), this code waits.
- **BufferFull failures: zero, everywhere.** See the next
  section.

## BufferFull: the chain bound is gone

`Error::BufferFull` previously had two sources: buffer-pool
exhaustion (no unpinned frame) and the one-leaf version-chain
bound (all retained versions of one key had to fit in a
single 4 KiB leaf page). The spill change (design-mvcc/01
§3.4) removes the second source by construction: a key's
in-leaf segment is capped by a placement budget, the oldest
versions move into an overflow batch as part of the operation
that would exceed it, and the split machinery's partition
search therefore always succeeds. `BufferFull` now designates
pool exhaustion only.

In these runs it was **not observed at all**: every
repetition of every workload in both builds finished with
`aborts=0`, and shared-write — the workload that previously
stalled permanently at 861 of 1500 commits (1 thread) — ran
to its full commit count at every thread count. A hot key
now accumulates its history as a short in-leaf segment plus a
chain of spill batches instead of failing once the segment
outgrows a page.

## Background events during the stock runs

Counted from the text logs, per database instance (one
instance = one repetition of one configuration). Every
instance additionally shows the two sharp checkpoints that
bracket it — one at creation, one at shutdown — which are
open/close bookkeeping, not background work, and are not
counted here.

- **Vacuum rounds: none, in any instance of any workload in
  either build — including shared-write.** This is the same
  outcome as the previous report, and the mechanism is worth
  stating because shared-write now generates version garbage
  continuously for the whole run:
  - The 600 s interval exceeds every instance lifetime
    (≤ ~41 s, warm-up included).
  - The garbage-share arm compares the free-space map's total
    garbage bytes against 20 % of the database's page bytes.
    A spill batch's garbage figure is only written when a
    vacuum round evaluates the batch (design-mvcc/05 §3's
    refresh), so before the first round ever runs, the total
    counts essentially only in-leaf garbage. In shared-write
    the in-leaf segments are capped at 1,536 bytes per key and
    hold mostly live versions, while the page count grows
    with every spill batch — the share stays far below 20 %
    for the entire run, and the arm never becomes due. The
    trigger's bootstrap depends on a first round that, at
    these lifetimes, only the interval arm could supply.
  - The workloads perform no deletes for the delete-count arm.
  
  So the versions shared-write retires are spilled but not
  reclaimed inside these runs; reclamation would begin with
  the first round at the 600 s interval (or a manual round).
  Nothing about completion depends on it — that is precisely
  the property the spill change adds.
- **Background checkpoints (fuzzy, `wal_threshold` trigger;
  the 300 s interval arm was never reached):**
  - disjoint-write, Debug: 1 per repetition at 4 threads
    (≈ +11.3 to +11.7 s into the instance), 2 per repetition
    at 8 threads (≈ +11.4 to +12.2 s and ≈ +23.7 to +25.1 s);
    none at 1–2 threads (a repetition's WAL stays under
    64 MiB).
  - disjoint-write, Release: the same counts (1 at 4 threads
    ≈ +2.0 to +2.1 s; 2 at 8 threads ≈ +2.0 to +2.2 s and
    ≈ +4.5 to +4.7 s) inside the much shorter instances.
  - disjoint-read: none (read-only transactions write no
    WAL; the population transaction is far below the
    threshold).
  - shared-write: none at 1–4 threads (an instance's WAL
    stays under 64 MiB); 1 per repetition at 8 threads in
    both builds (Debug ≈ +12.0 to +12.3 s, Release ≈ +2.1 to
    +2.2 s).
  - The fuzzy checkpoints report 1,021–1,024 dirty pages of
    the 1,024-frame pool in both write workloads — the write
    working set still saturates the pool, as before.
- **Deadlock events: none, in any log.**

The checkpoint counts and the log stream lengths quantify
the write path's WAL appetite, re-derived from these runs'
logs: a disjoint-write instance at 8 threads appends
≈ 204 MB of WAL in total (the shutdown checkpoint's stream
position) for its 32,000 measured commits plus warm-up —
roughly 6 KB of log per committed transaction, as in the
previous report, dominated by leaf-split records and
full-page images. shared-write at 8 threads appends
≈ 70 MB for 12,000 measured commits plus warm-up — roughly
5.8 KB per commit, now including the spill batches' page
images. This WAL volume, plus MVCC version maintenance, is
why the write rates remain far below the pre-enhancement
code's; the comparison is between two different
durability/concurrency designs, not two tunings of one
design. Read rates are much closer to the old code (Release
disjoint-read 453,942 vs 709k ops/sec at 1 thread,
pre-enhancement).

## Scaling note

Disjoint-write scales from 1 to 2 threads (×1.29 Debug,
×1.05 Release) and then plateaus or declines — the same
shape as before, and the CPU/wall ratios above attribute it
to the same cause: the ~1.5-CPU quota is saturated from
2 threads on, so more threads cannot add CPU. Per-operation
CPU cost (Debug disjoint-write) grows from ~1,130 µs at
1 thread to ~1,590 µs at 8 threads; the growth coincides with
the thread counts at which in-run checkpoints start flushing
~1,000 dirty pages inside the measured window. shared-write
peaks at 2 threads in both builds and declines gently after
(1,141 → 1,003 Debug; 7,799 → 5,685 Release, 2 → 8 threads):
past the quota, additional threads only queue on the 16 hot
keys' locks. Disjoint-read scales to 2 threads and declines
after, within repetition noise. Nothing in these runs
contradicts the quota attribution; equally, nothing here can
demonstrate scaling beyond ~1.5 cores on this VM.

## Historical note (pre-spill diagnostics)

The previous version of this report documented
shared-write's non-termination under stock settings and two
diagnostic variants that isolated the cause: a 1 s vacuum
interval (shared-write completed at 1 thread, median
1,277 ops/sec, and only partially under contention) and a
16,384-frame buffer pool (the stall point was identical,
excluding pool exhaustion). Those variants diagnosed the
one-leaf version-chain bound that design-mvcc/01 §3.4 has
since removed; they are diagnostics of a fixed defect and no
longer describe the code. Their raw outputs are kept with
the working copy (bench-runs/) alongside this report's.

## Evidence

Per-run outputs and database text logs for these stock runs
are kept with the project's working copy: bench-runs/
(`bench-stock-debug-out.txt`, `bench-stock-release-out.txt`
and the `logs-stock-debug/` / `logs-stock-release/` text
logs, with the instance-splitting parser `parse_logs.py`).
The pre-spill diagnostic material (vacuum-cadence and
16,384-frame probe runs, probe source in jomodb-probes/) is
kept in the same place.
