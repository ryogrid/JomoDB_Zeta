# JomoDB application sample

`sample.cpp` is a small, complete program that uses JomoDB the
way an application would: through the public header
`jomodb/jomodb.hpp` only. It opens a database, inserts entries
in one transaction, reads them back with a point get and a range
scan, updates and deletes in a second transaction, demonstrates
snapshot reads (a transaction keeps seeing the state as of its
own begin), and shuts down cleanly. Running it prints each step.
Every fallible call returns `std::expected<T, ErrorState>`; the
sample checks each one and reports failures by error name.

## Build and run — from the JomoDB source tree

```sh
cmake -S . -B build
cmake --build build
./build/sample /tmp/sample.db
```

This uses `add_subdirectory` on the JomoDB checkout
(`CMakeLists.txt` in this directory, way 1) and links the
resulting `jomodb` library target. The sample lives in the
repository at `app-sample/`, so by default it finds the checkout
in its parent directory. If you copy `app-sample/` elsewhere,
say where the checkout is:

```sh
cmake -S . -B build -DJOMODB_SOURCE_DIR=/path/to/JomoDB
```

Run the binary a second time over the same database file: the
output is the same, because the first transaction rewrites the
same keys with the same values.

## Build and run — against a prebuilt static library

Build the library once (from the repository root):

```sh
cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF
cmake --build build-release --target jomodb
```

Then either uncomment way 2 in this directory's `CMakeLists.txt`
and configure with `-DJOMODB_BUILD_DIR=<that build directory>`,
or compile the sample directly:

```sh
g++ -std=c++23 -I /path/to/JomoDB/include sample.cpp \
    /path/to/JomoDB/build-release/libjomodb.a -pthread -o sample
./sample /tmp/sample.db
```

## Requirements

A C++23-conforming compiler (GCC ≥ 13 or Clang ≥ 17) and
CMake ≥ 3.20 — the same as JomoDB itself.
