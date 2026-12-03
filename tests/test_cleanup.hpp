#pragma once

// Shared scratch-file cleanup for the test suites: removes the
// database file at `base`, a legacy single-file WAL if one is
// present, every WAL segment file (base + ".wal." + ten digits,
// design-mvcc/03 section 5), and a rebuild scratch file. Suites
// share scratch names across scenarios, so a leftover segment
// from one scenario would silently become the next scenario's
// log — this helper is the one place that knows the full set of
// files a database consists of.

#include <filesystem>
#include <string>
#include <system_error>

#include <unistd.h>

namespace jomodb_test {

inline void remove_db_files(const std::string& base) {
    ::unlink(base.c_str());
    ::unlink((base + ".wal").c_str());
    ::unlink((base + ".rebuild").c_str());
    const std::filesystem::path db_path(base);
    const std::string prefix = db_path.filename().string() + ".wal.";
    const std::filesystem::path dir = db_path.parent_path().empty()
                                          ? std::filesystem::path(".")
                                          : db_path.parent_path();
    std::error_code ec;
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (name.size() == prefix.size() + 10 &&
            name.compare(0, prefix.size(), prefix) == 0) {
            ::unlink(entry.path().c_str());
        }
    }
    // Spill files (design-mvcc/07 section 6): "<base>.spill.<txid>".
    const std::string spill_prefix = db_path.filename().string() + ".spill.";
    for (const auto& entry : std::filesystem::directory_iterator(dir, ec)) {
        const std::string name = entry.path().filename().string();
        if (name.compare(0, spill_prefix.size(), spill_prefix) == 0) {
            ::unlink(entry.path().c_str());
        }
    }
}

}  // namespace jomodb_test
