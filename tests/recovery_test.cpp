// Recovery tests (design-mvcc/04-aries-recovery.md): torn WAL
// tails, redo of a committed transaction whose pages never
// reached the DB file, span-rewind undo of a loser that wrote
// after the winner, transaction-ID non-reuse across crashes,
// and checkpoint-start recovery. The kill -9 scenarios live in
// crash_test.cpp; the torn-meta / torn-page ladder scenarios
// live in restart_test.cpp. Plain main() + checks, in the style
// of the other suites.
//
// The predecessor suite hand-crafted logical WAL records; with
// physiological records the equivalent scenarios are built from
// real sessions frozen by copying the files mid-session (the
// copies are exactly what a crash leaves), plus one codec-level
// crafted record where the property under test (tx-id seeding)
// cannot be produced by a real session.

#include <cstdio>
#include <cstring>
#include <optional>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

#include "core/db_inner.hpp"
#include "storage/file.hpp"
#include "jomodb/jomodb.hpp"
#include "storage/meta_page.hpp"
#include "storage/page.hpp"
#include "wal/log_manager.hpp"
#include "wal/log_record.hpp"
#include "recovery/recovery.hpp"
#include "test_cleanup.hpp"

namespace {

int failures = 0;

#define CHECK(cond)                                                     \
    do {                                                                \
        if (!(cond)) {                                                  \
            std::fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__,          \
                         __LINE__, #cond);                              \
            ++failures;                                                 \
        }                                                               \
    } while (0)

using namespace jomodb;

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-recovery-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

std::span<const std::byte> bytes_of(std::string_view s) {
    return std::as_bytes(std::span<const char>(s.data(), s.size()));
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

void commit_kv(Db& db, const std::string& key, const std::string& val) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(val)).has_value());
    CHECK(tx.value().commit().has_value());
}

std::optional<std::string> committed_get(Db& db, const std::string& key) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return std::nullopt;
    auto value = tx.value().get(key);
    std::optional<std::string> out;
    if (value) {
        out = string_of(value.value());
    } else {
        CHECK(value.error().error == Error::NotFound);
    }
    CHECK(tx.value().commit().has_value());
    return out;
}

std::vector<std::byte> read_whole_file(const std::string& path) {
    auto file = File::open(path, O_RDONLY);
    CHECK(file.has_value());
    if (!file) return {};
    auto size = file.value().size();
    CHECK(size.has_value());
    std::vector<std::byte> bytes(size ? size.value() : 0);
    if (!bytes.empty()) {
        CHECK(file.value().read_at(0, bytes).has_value());
    }
    file.value().close();
    return bytes;
}

void write_whole_file(const std::string& path,
                      std::span<const std::byte> bytes) {
    auto file = File::open(path, O_RDWR | O_CREAT | O_TRUNC);
    CHECK(file.has_value());
    if (!file) return;
    if (!bytes.empty()) {
        CHECK(file.value().write_at(0, bytes).has_value());
    }
    file.value().close();
}

// The segment files of `base`, in index order.
std::vector<std::string> segment_files(const std::string& base) {
    std::vector<std::string> out;
    for (int i = 1;; ++i) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i);
        const std::string path = base + suffix;
        if (::access(path.c_str(), F_OK) != 0) break;
        out.push_back(path);
    }
    return out;
}

// Copies a whole database (DB file + every segment) — a frozen
// crash state.
void copy_db_files(const std::string& base, const std::string& copy) {
    write_whole_file(copy, read_whole_file(base));
    int i = 1;
    for (const std::string& segment : segment_files(base)) {
        char suffix[32];
        std::snprintf(suffix, sizeof suffix, ".wal.%010d", i++);
        write_whole_file(copy + suffix, read_whole_file(segment));
    }
}

// Appends raw bytes at the end of segment 1 (these scenarios'
// logs never leave it).
void append_to_segment(const std::string& base,
                       std::span<const std::byte> bytes) {
    const std::string segment = base + ".wal.0000000001";
    auto wal = File::open(segment, O_RDWR);
    CHECK(wal.has_value());
    if (!wal) return;
    auto size = wal.value().size();
    CHECK(size.has_value());
    if (size) {
        CHECK(wal.value().write_at(size.value(), bytes).has_value());
    }
    wal.value().close();
}

std::uint64_t segment_size(const std::string& base) {
    auto wal = File::open(base + ".wal.0000000001", O_RDONLY);
    CHECK(wal.has_value());
    if (!wal) return 0;
    auto size = wal.value().size();
    return size ? size.value() : 0;
}

// The meta state an open would load (both copies read raw).
MetaPage read_meta(const std::string& db_path) {
    auto read_copy = [&](PageId id) {
        auto file = File::open(db_path, O_RDONLY);
        PageImage image{};
        if (file) {
            auto read = file.value().read_at(id * kPageSize, image);
            (void)read;
            file.value().close();
        }
        return image;
    };
    return select_meta_page(read_copy(kMetaCopyAPageId),
                            read_copy(kMetaCopyBPageId))
        .meta;
}

// Builds a database with two committed keys and shuts it down
// cleanly (its log therefore ends with the shutdown checkpoint
// pair and its meta page carries the clean-shutdown flag).
std::string make_db(const char* name) {
    const std::string base = scratch_path(name);
    cleanup(base);
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        commit_kv(db.value(), "alpha", "1");
        commit_kv(db.value(), "beta", "2");
        CHECK(db.value().shutdown().has_value());
    }
    return base;
}

void check_two_keys(const std::string& base) {
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "alpha") == "1");
    CHECK(committed_get(db.value(), "beta") == "2");
    CHECK(db.value().shutdown().has_value());
}

// A torn tail (partial record, then garbage) is ignored; the
// database opens, the committed prefix is intact, and new appends
// overwrite the tail so the database keeps working.
void torn_tail_is_ignored() {
    const std::string base = make_db("torn");
    // A partial record: the first 10 bytes of a valid one.
    LogRecord partial;
    partial.type = LogRecordType::kCommit;
    partial.tx_id = 99;
    const auto encoded = encode_log_record(partial);
    append_to_segment(base, std::span<const std::byte>(encoded.data(), 10));
    // Plus raw garbage after it.
    const std::string garbage = "\xde\xad\xbe\xef not a record at all";
    append_to_segment(base, std::as_bytes(
                                std::span<const char>(garbage.data(),
                                                      garbage.size())));
    check_two_keys(base);
    // New appends start at the valid end, overwriting the tail.
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (db) {
            commit_kv(db.value(), "gamma", "3");
            CHECK(db.value().shutdown().has_value());
        }
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "gamma") == "3");
        CHECK(committed_get(db.value(), "alpha") == "1");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// A full-length record whose CRC fails is a torn tail too — and
// scanning stops there even if valid records follow it: the
// valid record appended after the broken one (a Commit for a
// transaction that never wrote anything) must leave no trace in
// the recovered log, because recovery's own appends resume at
// the valid end and overwrite both.
void bad_crc_stops_the_scan() {
    const std::string base = make_db("badcrc");
    LogRecord bad;
    bad.type = LogRecordType::kCommit;
    bad.tx_id = 50;
    auto encoded = encode_log_record(bad);
    encoded[10] = encoded[10] ^ std::byte{0x01};  // break the CRC
    append_to_segment(base, encoded);
    LogRecord unreachable;
    unreachable.type = LogRecordType::kCommit;
    unreachable.tx_id = 77;
    append_to_segment(base, encode_log_record(unreachable));

    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "alpha") == "1");
        CHECK(db.value().shutdown().has_value());
    }
    // Walk the recovered log: no record of tx 77 anywhere.
    auto reader = LogReader::open(base, kLogSegmentSize);
    CHECK(reader.has_value());
    if (reader) {
        auto scanner = reader.value().scanner_from(0);
        bool saw_77 = false;
        for (;;) {
            auto item = scanner.next();
            CHECK(item.has_value());
            if (!item || !item.value()) break;
            if (item.value()->decoded.record.tx_id == 77) saw_77 = true;
        }
        CHECK(!saw_77);
    }
    // The scan still stops at the same record on the next open:
    // the value is unchanged.
    auto db2 = Db::open(base);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(committed_get(db2.value(), "alpha") == "1");
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
}

// Redo + undo over a frozen crash state: session 2 commits
// k=win and an unrelated key, then a loser overwrites the same
// key (its records carried into the log by a later commit's
// flush). The DB file in the frozen state holds only session
// 1's shutdown state, so the winner exists only in the log
// (redo must establish it) and the loser's later write must be
// removed by undo without disturbing it — the decisive ARIES
// property for same-page winner/loser overlap.
void committed_redo_and_loser_undo() {
    const std::string base = scratch_path("crafted");
    const std::string copy = scratch_path("crafted-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "committed");
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        // The winner commits first (releasing the key lock); the
        // loser then overwrites the same key and never finishes.
        // A later unrelated commit carries the loser's records
        // into the frozen log.
        commit_kv(db.value(), "k", "win");
        auto loser = db.value().begin();
        CHECK(loser.has_value());
        if (!loser) return;
        CHECK(loser.value().put("k", bytes_of("lose")).has_value());
        commit_kv(db.value(), "z", "1");
        // Freeze the crash state and abandon the session (the
        // loser is never rolled back in-process).
        copy_db_files(base, copy);
    }
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "k") == "win");
        CHECK(committed_get(db.value(), "z") == "1");
        CHECK(db.value().shutdown().has_value());
    }
    // Recovery is idempotent: a second open sees the same state.
    auto db2 = Db::open(copy);
    CHECK(db2.has_value());
    if (db2) {
        CHECK(committed_get(db2.value(), "k") == "win");
        CHECK(db2.value().shutdown().has_value());
    }
    cleanup(base);
    cleanup(copy);
}

// A transaction ID from the WAL must never be reused: if it were,
// a later loser's records would inherit an earlier incarnation's
// Commit record. A real session cannot mint a huge ID, so one
// physiological record pair is crafted at the codec level: an
// Update whose only span replaces eight bytes of the root page
// with themselves (a true no-op), committed by tx 1000000. The
// open must seed its ID counter past it — checked directly on
// DbInner — and a new transaction that rolls back must stay
// rolled back at the next recovery.
void tx_ids_not_reused() {
    const std::string base = scratch_path("txids");
    cleanup(base);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "v1");
        CHECK(db.value().shutdown().has_value());
    }
    const std::uint64_t end = segment_size(base);
    LogRecord upd;
    upd.type = LogRecordType::kUpdate;
    upd.tx_id = 1'000'000;
    upd.page_id = kFirstTreePageId;
    {
        // The span's before/after are the root page's current
        // bytes at that range: applying it changes nothing.
        auto root = read_whole_file(base);
        CHECK(root.size() >= (kFirstTreePageId + 1) * kPageSize);
        LogSpan span;
        span.offset = 200;
        const std::size_t at = kFirstTreePageId * kPageSize + 200;
        span.before.assign(root.begin() + at, root.begin() + at + 8);
        span.after = span.before;
        upd.spans.push_back(std::move(span));
    }
    append_to_segment(base, encode_log_record(upd));
    LogRecord commit;
    commit.type = LogRecordType::kCommit;
    commit.tx_id = 1'000'000;
    commit.prev_lsn = end;
    append_to_segment(base, encode_log_record(commit));
    {
        auto inner = DbInner::open_existing(base, Options{});
        CHECK(inner.has_value());
        if (!inner) return;
        CHECK(inner.value()->allocate_tx_id() > 1'000'000);
        CHECK(inner.value()->shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        CHECK(committed_get(db.value(), "k") == "v1");
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", bytes_of("v3")).has_value());
        CHECK(tx.value().rollback().has_value());
        CHECK(db.value().shutdown().has_value());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "k") == "v1");
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// An aborted-at-runtime transaction whose undo pages reached the
// DB file (forced by a tiny buffer pool) stays aborted after
// reopen: its runtime rollback already restored the values, and
// recovery finds its chain fully compensated.
void runtime_abort_survives_reopen() {
    const std::string base = scratch_path("abortreopen");
    cleanup(base);
    {
        auto db = Db::open_with_options(base, Options{.frame_count = 4});
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "k", "orig");
        auto tx = db.value().begin();
        CHECK(tx.has_value());
        CHECK(tx.value().put("k", bytes_of("changed")).has_value());
        // Many more keys, to force the changed page out of the
        // small pool during the transaction.
        for (int i = 0; i < 200; ++i) {
            char key[16];
            std::snprintf(key, sizeof(key), "filler%03d", i);
            CHECK(tx.value().put(key, bytes_of("f")).has_value());
        }
        CHECK(tx.value().rollback().has_value());
        CHECK(db.value().shutdown().has_value());
    }
    auto db = Db::open(base);
    CHECK(db.has_value());
    if (db) {
        CHECK(committed_get(db.value(), "k") == "orig");
        CHECK(committed_get(db.value(), "filler000") == std::nullopt);
        CHECK(db.value().shutdown().has_value());
    }
    cleanup(base);
}

// ----------------------------------------------------------------
// Checkpoint-start recovery, the end-to-end form: session 1
// commits data and shuts down cleanly, so the log holds a
// checkpoint and the DB file is durable through it. Session 2
// adds a committed write and an uncommitted one, then "crashes"
// — the crash state is frozen by copying the files mid-session.
// Reopening the copies must show the pre-checkpoint data intact,
// the post-checkpoint commit present, and the uncommitted write
// absent; and analysis of the frozen log must start from the
// checkpoint, not from LSN 0.
// ----------------------------------------------------------------
void checkpoint_start_recovers_post_checkpoint_work() {
    const std::string base = scratch_path("ckptstart");
    const std::string copy = scratch_path("ckptstart-copy");
    cleanup(base);
    cleanup(copy);
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        commit_kv(db.value(), "pre", "old");
        commit_kv(db.value(), "keep", "1");
        CHECK(db.value().shutdown().has_value());
    }
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        auto ghost = db.value().begin();
        CHECK(ghost.has_value());
        if (!ghost) return;
        CHECK(ghost.value().put("ghost", bytes_of("x")).has_value());
        // A commit after the ghost's put: its flush carries the
        // ghost's records into the file copy below, so the loser
        // is genuinely present in the crash state's WAL.
        commit_kv(db.value(), "post", "new");
        copy_db_files(base, copy);
        // The session is destroyed without shutdown — for the
        // copies, this is the crash.
    }
    // The frozen log has a checkpoint to start from, with records
    // after it, and analysis does not start at LSN 0.
    {
        auto reader = LogReader::open(copy, kLogSegmentSize);
        CHECK(reader.has_value());
        if (!reader) return;
        const MetaPage meta = read_meta(copy);
        auto analysis = analyze_log(reader.value(), meta);
        CHECK(analysis.has_value());
        if (analysis) {
            CHECK(!analysis.value().fast_path);
            CHECK(analysis.value().last_checkpoint_end_lsn > 0);
            CHECK(analysis.value().scan_start_lsn > 0);
            CHECK(analysis.value().last_checkpoint_end_lsn <
                  analysis.value().valid_log_end);
        }
    }
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), "pre") == "old");
    CHECK(committed_get(db.value(), "keep") == "1");
    CHECK(committed_get(db.value(), "post") == "new");
    CHECK(committed_get(db.value(), "ghost") == std::nullopt);
    CHECK(db.value().shutdown().has_value());
    cleanup(base);
    cleanup(copy);
}

// ----------------------------------------------------------------
// Regression (fuzz_ops seed 14): the undo anchor replay parses
// the leaf states around a loser's Update, and a state can
// legitimately contain a long key whose creating transaction
// has SINCE ended — here A, whose runtime abort removed the
// key's cell and freed its key chain, after which C's commit
// reused the chain's page for a value chain. The replay must
// not read that chain through its current contents when
// reconstructing B's (the loser's) effect: B never touched the
// long key. Before the fix, opening the frozen copy failed
// with Error::Corrupt (the reused page held a value chain
// where the historical descriptor named a key chain).
// ----------------------------------------------------------------
// One raw page of a DB file, read directly (the read_meta
// pattern above, generalised to any page).
PageImage read_raw_page(const std::string& db_path, PageId id) {
    auto file = File::open(db_path, O_RDONLY);
    CHECK(file.has_value());
    PageImage image{};
    if (file) {
        CHECK(file.value().read_at(id * kPageSize, image).has_value());
        file.value().close();
    }
    return image;
}

// The head page of the first chain of `kind` published in the
// log of `base`: a chain page's first publication is a
// PageImage record naming the page, and the page's overflow
// header names its chain kind. The record is the chain's
// identity as created — a later free and reuse of the page
// does not rewrite it.
PageId first_published_chain_head(const std::string& base,
                                  std::uint16_t kind) {
    auto reader = LogReader::open(base, kLogSegmentSize);
    CHECK(reader.has_value());
    if (!reader) return kNoPage;
    auto scanner = reader.value().scanner_from(0);
    for (;;) {
        auto item = scanner.next();
        CHECK(item.has_value());
        if (!item || !item.value()) break;
        const LogRecord& record = item.value()->decoded.record;
        if (record.type != LogRecordType::kPageImage) continue;
        PageImage image = record.page_image;
        if (!OverflowPage::is_overflow_image(image)) continue;
        OverflowPage page(image);
        if (page.kind() == kind) return record.page_id;
    }
    return kNoPage;
}

// The value_chain_head in `key`'s leaf cell descriptor, read
// from the raw root leaf of the DB file at `db_path` — the
// state a clean shutdown leaves on disk.
PageId raw_value_chain_head(const std::string& db_path,
                            const std::string& key) {
    const MetaPage meta = read_meta(db_path);
    PageImage image = read_raw_page(db_path, meta.root_page_id);
    TreePage page(image);
    for (std::size_t slot = 0; slot < page.cell_count(); ++slot) {
        const auto cell = page.leaf_cell(slot);
        if (cell.key_length == key.size() &&
            std::string(reinterpret_cast<const char*>(cell.key.data()),
                        cell.key.size()) == key) {
            return cell.value_chain_head;
        }
    }
    return kNoPage;
}

void loser_replay_tolerates_reused_key_chain_page() {
    const std::string base = scratch_path("reusedchain");
    const std::string copy = scratch_path("reusedchain-copy");
    cleanup(base);
    cleanup(copy);
    const std::string long_key(1101, 'x');
    PageId a_key_head = kNoPage;
    {
        auto db = Db::open(base);
        CHECK(db.has_value());
        if (!db) return;
        // A creates the long key (its key chain takes the first
        // overflow page) on the tree's single leaf.
        auto a = db.value().begin();
        CHECK(a.has_value());
        if (!a) return;
        CHECK(a.value().put(long_key, bytes_of("v1")).has_value());
        // B writes another key on the same leaf: its Update's
        // before-state is the leaf still holding A's cell.
        auto b = db.value().begin();
        CHECK(b.has_value());
        if (!b) return;
        CHECK(b.value().put("k2", bytes_of("b-value")).has_value());
        // A aborts: undo removes the long key's cell, and the
        // abort cleanup releases its key chain — deferred, per
        // 06 section 5.3, until every transaction that was
        // active at the abort has ended. B is the last witness:
        // its commit is what drains the deferral and actually
        // frees the page. (While B stayed open the page would
        // remain allocated, however many allocations passed.)
        CHECK(a.value().rollback().has_value());
        CHECK(b.value().commit().has_value());
        // C commits a value of exactly one chain page: the
        // allocator reuses the freed page as a VALUE chain.
        commit_kv(db.value(), "c", std::string(4032, 'z'));
        // E, the loser, writes and stays open.
        auto e = db.value().begin();
        CHECK(e.has_value());
        if (!e) return;
        CHECK(e.value().put("e", bytes_of("loser-value")).has_value());
        copy_db_files(base, copy);
        // A's key chain head, from the chain's first
        // publication in the frozen log — the page A's
        // rollback released and C's commit then reused.
        a_key_head = first_published_chain_head(copy, kChainKindKey);
        // The session is destroyed without shutdown — for the
        // copy, this is the crash, with E still open.
    }
    auto db = Db::open(copy);
    CHECK(db.has_value());
    if (!db) return;
    CHECK(committed_get(db.value(), long_key) == std::nullopt);
    CHECK(committed_get(db.value(), "k2") == std::string("b-value"));
    CHECK(committed_get(db.value(), "e") == std::nullopt);
    CHECK(committed_get(db.value(), "c") == std::string(4032, 'z'));
    CHECK(db.value().shutdown().has_value());
    // The reuse this scenario is built on, asserted rather
    // than assumed from the allocator's habits: C's value
    // chain head (its final leaf descriptor, read raw) is
    // the very page A's key chain head named.
    const PageId c_value_head = raw_value_chain_head(copy, "c");
    CHECK(a_key_head != kNoPage);
    CHECK(c_value_head != kNoPage);
    CHECK(a_key_head == c_value_head);
    cleanup(base);
    cleanup(copy);
}

}  // namespace

int main() {
    torn_tail_is_ignored();
    bad_crc_stops_the_scan();
    committed_redo_and_loser_undo();
    tx_ids_not_reused();
    runtime_abort_survives_reopen();
    checkpoint_start_recovers_post_checkpoint_work();
    loser_replay_tolerates_reused_key_chain_page();
    if (failures == 0) {
        std::printf("recovery_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "recovery_test: %d failure(s)\n", failures);
    return 1;
}
