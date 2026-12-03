#!/usr/bin/env bash
# tools/coverage.sh — measure test-suite code coverage of the
# JomoDB library sources (src/ and include/) with gcov.
#
# Usage:
#   tools/coverage.sh [--extended-fuzz]
#
# What it does:
#   1. configures a separate coverage build in ./build-coverage
#      (override with JOMODB_COVERAGE_BUILD_DIR) with
#      -DJOMODB_COVERAGE=ON, leaving the normal build untouched;
#   2. builds it, zeroes the gcov counters, and runs the full
#      ctest suite;
#   3. with --extended-fuzz, additionally runs longer fuzz
#      campaigns (fresh seed ranges, so they add new coverage
#      rather than replaying the ctest campaigns);
#   4. prints a per-file line/branch coverage summary (also
#      saved to build-coverage/coverage-summary.txt).
#
# Requirements: g++, gcov and python3 — all stock toolchain, no
# gcovr/lcov needed (tools/coverage_summary.py parses gcov's
# JSON output directly). The summary is printed even when a
# stage fails; the script then exits with the first failing
# stage's status.
set -uo pipefail

cd "$(dirname "$0")/.."
BUILD_DIR="${JOMODB_COVERAGE_BUILD_DIR:-build-coverage}"
EXTENDED_FUZZ=0
for arg in "$@"; do
  case "$arg" in
    --extended-fuzz) EXTENDED_FUZZ=1 ;;
    *) echo "unknown argument: $arg" >&2; exit 2 ;;
  esac
done

cmake -S . -B "$BUILD_DIR" -DCMAKE_BUILD_TYPE=Debug \
  -DJOMODB_COVERAGE=ON >/dev/null || exit $?
cmake --build "$BUILD_DIR" -j"$(nproc)" || exit $?

# Start from zeroed counters so the summary reflects this run.
find "$BUILD_DIR" -name '*.gcda' -delete

first_rc=0
(cd "$BUILD_DIR" && ctest --output-on-failure) || first_rc=$?

if [ "$EXTENDED_FUZZ" -eq 1 ]; then
  # Fresh seed ranges (the ctest campaigns use seeds from 1):
  #   jomodb-fuzz_ops-test   [seed_count] [ops_per_seed] [first_seed]
  #   jomodb-fuzz_bytes-test [iterations] [first_seed]
  "$BUILD_DIR/jomodb-fuzz_ops-test" 40 1500 5001
  rc=$?
  if [ "$first_rc" -eq 0 ]; then first_rc=$rc; fi
  "$BUILD_DIR/jomodb-fuzz_bytes-test" 400 5001
  rc=$?
  if [ "$first_rc" -eq 0 ]; then first_rc=$rc; fi
fi

summary_rc=0
python3 tools/coverage_summary.py "$BUILD_DIR" \
  | tee "$BUILD_DIR/coverage-summary.txt" || summary_rc=$?
if [ "$first_rc" -eq 0 ]; then first_rc=$summary_rc; fi

exit "$first_rc"
