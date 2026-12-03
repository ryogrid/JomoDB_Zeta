cmake_minimum_required(VERSION 3.20)
project(jomodb CXX)

# The project is C++23: this selects the C++23 mode
# (-std=c++23 on GCC 13).
set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Debug)
endif()

add_compile_options(-Wall -Wextra)

# Code coverage (task F2): opt-in gcov instrumentation for
# measuring how much of the library the test suite exercises.
# OFF by default and the normal build is completely unaffected;
# when ON, every target below is compiled and linked with
# --coverage. Driven by tools/coverage.sh, which also summarizes
# the results per file.
option(JOMODB_COVERAGE "Build with gcov coverage instrumentation" OFF)
if(JOMODB_COVERAGE)
  add_compile_options(--coverage)
  add_link_options(--coverage)
endif()

add_library(jomodb
  src/core/jomodb.cpp
  src/storage/file.cpp
  src/storage/page.cpp
  src/storage/meta_page.cpp
  src/storage/free_space_map.cpp
  src/storage/disk_manager.cpp
  src/storage/buffer_pool.cpp
  src/core/db_inner.cpp
  src/tree/overflow_chain.cpp
  src/tree/tree.cpp
  src/wal/log_record.cpp
  src/wal/log_manager.cpp
  src/wal/checkpoint.cpp
  src/tx/lock_manager.cpp
  src/tx/version_store.cpp
  src/tx/spill_file.cpp
  src/recovery/recovery.cpp
  src/scheduler/scheduler.cpp
  src/scheduler/vacuum.cpp
  src/core/tx.cpp
  src/common/config.cpp
  src/common/text_log.cpp)
target_include_directories(jomodb PUBLIC include)
# Internal headers are included by path relative to src/
# (design-mvcc/00-overview.md section 3), so the library target
# itself needs src/ on its include path, as the tests already do.
target_include_directories(jomodb PRIVATE src)

add_executable(jomodb-cli src/cli/main.cpp)
target_link_libraries(jomodb-cli PRIVATE jomodb)

enable_testing()
add_executable(jomodb-smoke tests/smoke.cpp)
target_link_libraries(jomodb-smoke PRIVATE jomodb)
add_test(NAME smoke COMMAND jomodb-smoke)

# Unit tests. They exercise internal components (page layer, disk
# manager, buffer pool, DbInner, log/lock managers, recovery), so
# they also see src/.
foreach(test_name page disk buffer_pool db tree log lock tx recovery config mvcc)
  add_executable(jomodb-${test_name}-test tests/${test_name}_test.cpp)
  target_include_directories(jomodb-${test_name}-test PRIVATE src)
  target_link_libraries(jomodb-${test_name}-test PRIVATE jomodb)
  add_test(NAME ${test_name} COMMAND jomodb-${test_name}-test)
endforeach()

# The config test also parses the shipped jomodb.conf itself and
# compares it field-by-field to the compiled-in defaults, so the
# two can never drift apart.
target_compile_definitions(jomodb-config-test PRIVATE JOMODB_CONF_PATH="${CMAKE_SOURCE_DIR}/jomodb.conf")

# Text logger tests (design-mvcc/00-overview.md section 5): line
# format, level filtering, disabled mode, rotation, and
# append-at-open size adoption.
add_executable(jomodb-text_log-test tests/text_log_test.cpp)
target_include_directories(jomodb-text_log-test PRIVATE src)
target_link_libraries(jomodb-text_log-test PRIVATE jomodb)
add_test(NAME text_log COMMAND jomodb-text_log-test)

# Crash harness (Phase 3): a helper process runs transactions
# against a database and is killed with SIGKILL at random points;
# the driver reopens the database and checks the committed-prefix
# model. The helper is a separate executable so the kill is real.
add_executable(jomodb-crash-helper tests/crash_helper.cpp)
target_include_directories(jomodb-crash-helper PRIVATE src)
target_link_libraries(jomodb-crash-helper PRIVATE jomodb)
add_executable(jomodb-crash-test tests/crash_test.cpp)
target_include_directories(jomodb-crash-test PRIVATE src)
target_link_libraries(jomodb-crash-test PRIVATE jomodb)
add_test(NAME crash COMMAND jomodb-crash-test)

# Concurrency suite (Phase 4): one binary, scenarios selected by
# argv — multithreaded stress with a version-counter
# serializability check, contention behaviour, a buffer-pool fetch
# storm, and the log manager under concurrent appenders/flushers.
add_executable(jomodb-concurrency-test tests/concurrency_test.cpp)
target_include_directories(jomodb-concurrency-test PRIVATE src)
target_link_libraries(jomodb-concurrency-test PRIVATE jomodb)
add_test(NAME stress COMMAND jomodb-concurrency-test stress)
add_test(NAME contention COMMAND jomodb-concurrency-test contention)
add_test(NAME storm COMMAND jomodb-concurrency-test storm)
add_test(NAME log_concurrency COMMAND jomodb-concurrency-test logmt)

# Phase 6 tests: WAL scanner fuzzing (hand-rolled truncation /
# corruption loops over analyze_log, the record codec, and
# Db::open recovery), public-API boundary tests (size limits,
# empty value, single-entry database, multi-level growth, scan
# edges), and graceful-shutdown tests (Db::shutdown and the
# checkpoint pair). Phase 1 of the mvcc enhancement replaces the
# D8(b) torn-page rebuild tests with the restart tests (fast
# restart, crash during recovery, the 03 section 6.5 meta
# ladder, torn pages with/without a PageImage). All see src/
# for the internal headers they exercise.
foreach(test_name wal_fuzz boundary shutdown restart checkpoint overflow memory fsm scheduler vacuum spill fuzz_ops fuzz_bytes stream)
  add_executable(jomodb-${test_name}-test tests/${test_name}_test.cpp)
  target_include_directories(jomodb-${test_name}-test PRIVATE src)
  target_link_libraries(jomodb-${test_name}-test PRIVATE jomodb)
  add_test(NAME ${test_name} COMMAND jomodb-${test_name}-test)
endforeach()

# Whole-database fuzzing (task F1): the operation-sequence model
# fuzzer and the byte-level robustness fuzzer. Both are seeded
# and deterministic; their campaigns are sized for a few minutes
# of Debug ctest time, and the timeout keeps a hang (itself a
# finding) from blocking the suite forever.
set_tests_properties(fuzz_ops fuzz_bytes PROPERTIES TIMEOUT 900)

# End-to-end REPL test (Phase 5): a pure driver that forks and
# execs the jomodb-cli binary (found as a sibling of the test
# binary) and checks scripted sessions over pipes byte-for-byte,
# including persistence across processes and a kill -9 smoke test
# (08-client-repl.md section 6). It uses no library API itself.
add_executable(jomodb-repl-test tests/repl_test.cpp)
add_test(NAME repl COMMAND jomodb-repl-test)
set_tests_properties(repl PROPERTIES TIMEOUT 120)

# Throughput benchmark (Phase 4, decision D15): a standalone
# driver, deliberately not a CTest test. Results are recorded in
# bench/RESULTS.md.
add_executable(jomodb-bench bench/throughput.cpp)
target_link_libraries(jomodb-bench PRIVATE jomodb)
