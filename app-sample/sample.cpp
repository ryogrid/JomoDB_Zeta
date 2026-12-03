// A minimal end-to-end JomoDB application: the smallest useful
// tour of the public API in `jomodb/jomodb.hpp`.
//
// It opens (creating if needed) the database named on the command
// line, writes a few entries in one transaction, reads them back
// with a point get and a range scan, updates and deletes in a
// second transaction, and finally demonstrates snapshot reads: a
// transaction keeps seeing the state as of its own begin, even
// while a later transaction commits changes underneath it.
//
// Running it twice over the same database file is safe and gives
// the same output: the first transaction rewrites the same keys
// with the same values, so each run starts from the same state.
//
// Build and run instructions are in app-sample/README.md and in
// the "Using JomoDB as a library" section of the top-level
// README.md. Only the public header is used — nothing under src/.

#include <cstdio>
#include <cstdlib>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "jomodb/jomodb.hpp"

namespace {

// Values are arbitrary byte arrays; this sample stores text, so it
// needs the two conversions between text and bytes. `put` takes a
// span of bytes (a view — the library copies what it needs), and
// `get`/`scan_range` return owned byte vectors.
std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

// Every fallible call returns std::expected<T, ErrorState>. The
// sample's policy is simple: report the error and stop. A real
// application would branch on `error().error` instead — e.g.
// Error::NotFound from `get` is a normal outcome (the transaction
// stays active), while Error::TxAborted means the transaction was
// rolled back and can be retried from the top.
[[noreturn]] void fail(const char* what, const jomodb::ErrorState& state) {
    std::fprintf(stderr, "%s failed: %s\n", what,
                 jomodb::to_string(state.error));
    std::exit(1);
}

template <typename T>
T unwrap(std::expected<T, jomodb::ErrorState>&& result, const char* what) {
    if (!result) fail(what, result.error());
    return std::move(*result);
}

void unwrap(std::expected<void, jomodb::ErrorState>&& result,
            const char* what) {
    if (!result) fail(what, result.error());
}

void print_value(jomodb::Tx& tx, std::string_view key) {
    auto value = tx.get(key);
    if (!value) {
        // NotFound is not fatal: the transaction continues.
        if (value.error().error == jomodb::Error::NotFound) {
            std::printf("  get %-8s -> (not found)\n",
                        std::string(key).c_str());
            return;
        }
        fail("get", value.error());
    }
    std::printf("  get %-8s -> %s\n", std::string(key).c_str(),
                string_of(*value).c_str());
}

}  // namespace

int main(int argc, char** argv) {
    const std::string path = argc > 1 ? argv[1] : "./sample.db";

    // Open (or create) the database. `Db` is a copyable handle and
    // is safe to share across threads; this sample is
    // single-threaded.
    auto db = unwrap(jomodb::Db::open(path), "Db::open");
    std::printf("opened %s\n", path.c_str());

    // --- Transaction 1: insert a few entries and commit. --------
    {
        auto tx = unwrap(db.begin(), "Db::begin");
        unwrap(tx.put("apple", bytes_of("red apple")), "put");
        unwrap(tx.put("apricot", bytes_of("orange apricot")), "put");
        unwrap(tx.put("banana", bytes_of("yellow banana")), "put");
        unwrap(tx.put("cherry", bytes_of("dark cherry")), "put");
        // Commit is the durability point: the WAL is flushed past
        // the Commit record before this returns.
        unwrap(tx.commit(), "commit");
        std::puts("tx1: inserted apple, apricot, banana, cherry; committed");
    }

    // --- Read back: a point get and a prefix range scan. --------
    {
        auto tx = unwrap(db.begin(), "Db::begin");
        print_value(tx, "apple");
        // All entries with "a" <= key < "b", in ascending order:
        // the keys starting with 'a'. An empty end would mean "no
        // upper bound"; an empty start scans from the first key.
        auto entries = unwrap(tx.scan_range("a", "b"), "scan_range");
        std::printf("  scan_range(\"a\", \"b\") -> %zu entries:\n",
                    entries.size());
        for (const auto& e : entries) {
            std::printf("    %s = %s\n", e.key.c_str(),
                        string_of(e.value).c_str());
        }
        unwrap(tx.rollback(), "rollback");  // read-only; nothing to undo
    }

    // --- Transaction 2: update one key, delete another. ---------
    {
        auto tx = unwrap(db.begin(), "Db::begin");
        unwrap(tx.put("banana", bytes_of("ripe banana")), "put");
        unwrap(tx.delete_("cherry"), "delete_");
        unwrap(tx.commit(), "commit");
        std::puts("tx2: updated banana, deleted cherry; committed");
    }
    {
        auto tx = unwrap(db.begin(), "Db::begin");
        print_value(tx, "banana");
        print_value(tx, "cherry");  // demonstrates the NotFound path
        unwrap(tx.rollback(), "rollback");
    }

    // --- Snapshot reads: a transaction sees its own begin state. -
    {
        // The reader's snapshot is fixed here, at its begin.
        auto reader = unwrap(db.begin(), "Db::begin");
        {
            auto writer = unwrap(db.begin(), "Db::begin");
            unwrap(writer.put("apple", bytes_of("green apple")), "put");
            unwrap(writer.commit(), "commit");
        }
        // Reads take no locks, so the writer above never waited
        // for the reader — and the reader still sees the value as
        // of its own snapshot, not the just-committed one.
        std::puts("snapshot demo:");
        print_value(reader, "apple");  // still "red apple"
        unwrap(reader.rollback(), "rollback");

        auto fresh = unwrap(db.begin(), "Db::begin");
        print_value(fresh, "apple");  // a new transaction sees "green apple"
        unwrap(fresh.rollback(), "rollback");
    }

    // Graceful shutdown: the only public termination operation.
    // It takes a final checkpoint and closes the files; calling it
    // again on success is a no-op. (Letting the last Db handle be
    // destroyed without shutdown also closes the database, but
    // best-effort and with no way to report errors.)
    unwrap(db.shutdown(), "Db::shutdown");
    std::puts("shutdown complete");
    return 0;
}
