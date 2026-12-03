cmake_minimum_required(VERSION 3.20)
project(jomodb-app-sample CXX)

# The sample, like JomoDB itself, is C++23.
set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

# Where the JomoDB source checkout lives. The default is this
# sample's parent directory, which is the repository root when the
# sample is used in place (the sample ships in the repository at
# app-sample/). If you copy app-sample/ elsewhere, point this at
# the checkout instead:
#
#   cmake -S . -B build -DJOMODB_SOURCE_DIR=/path/to/JomoDB
#
set(JOMODB_SOURCE_DIR "${CMAKE_CURRENT_SOURCE_DIR}/.."
    CACHE PATH "Path to the JomoDB source tree")
# Resolve it to an absolute path so add_subdirectory works the
# same whether it was given relatively or absolutely.
get_filename_component(JOMODB_SOURCE_DIR "${JOMODB_SOURCE_DIR}"
                       ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")

# --- Way 1 (default): build JomoDB from source, in-tree. --------
# add_subdirectory brings in the `jomodb` library target; the
# sample links only that target. EXCLUDE_FROM_ALL keeps the
# repository's tests, benchmark, and REPL client out of this
# build — the library itself is built because the sample depends
# on it.
add_subdirectory("${JOMODB_SOURCE_DIR}" "${CMAKE_BINARY_DIR}/jomodb"
                 EXCLUDE_FROM_ALL)

# --- Way 2 (alternative): link a prebuilt static library. -------
# To use a libjomodb.a you built beforehand (see the "Using
# JomoDB as a library" section of the top-level README.md),
# comment out the add_subdirectory block above and uncomment this
# block, passing the build directory that holds the archive:
#
#   cmake -S . -B build -DJOMODB_BUILD_DIR=/path/to/JomoDB/build-release
#
# set(JOMODB_BUILD_DIR "" CACHE PATH "Directory containing libjomodb.a")
# add_library(jomodb STATIC IMPORTED)
# set_target_properties(jomodb PROPERTIES
#   IMPORTED_LOCATION "${JOMODB_BUILD_DIR}/libjomodb.a"
#   INTERFACE_INCLUDE_DIRECTORIES "${JOMODB_SOURCE_DIR}/include")

add_executable(sample sample.cpp)
target_link_libraries(sample PRIVATE jomodb)

# JomoDB's background scheduler uses std::thread; on some
# toolchains that needs the threads library spelled out.
find_package(Threads REQUIRED)
target_link_libraries(sample PRIVATE Threads::Threads)
