// Byte-level robustness fuzzing: mutational fuzzing of the
// byte structures the library parses from disk, driven through
// the real entry points. Two parts:
//
//   Part A fuzzes the config parser (common/config.hpp's
//   parse_config_text — a pure function) over mutated config
//   texts: it must always return, with the same verdict on a
//   repeat parse.
//
//   Part B fuzzes database files. A pristine baseline database
//   (multi-level tree, key and value overflow chains, a hot key
//   with version spill batches, tombstones) is built once; each
//   iteration restores it, applies one seeded mutation — byte
//   flips, header-field corruption, bogus cross-references,
//   page transposition, truncation, page zeroing, WAL segment
//   damage — and exercises the copy through Db::open (the real
//   recovery path) plus reads, a write, shutdown, and the tree
//   invariant checker. Some modes reseal the mutated page's
//   checksum afterwards, so the structural parsers (page codec,
//   chain walkers, the checker) see the damage, not only the
//   CRC check. The assertion is the robustness one: the
//   exercise must terminate with clean success or a clean
//   ErrorState — never a crash, a hang, or UB. Each iteration
//   therefore runs in a forked child under a parent-enforced
//   timeout (the crash_test.cpp pattern): a signal or a timeout
//   in the child is a failure that names the seed.
//
//   A second baseline additionally carries streamed
//   artefacts (design-mvcc/08): a committed multi-page bit-1
//   streamed chain, a streamed value that finished
//   inline-sized, and a streamed chain vacuum collected after
//   its key was overwritten. A tenth mutation mode runs only
//   against that baseline (chosen by a side hash of the seed,
//   so the original modes' seeded sequences — the pinned
//   regressions included — are bit-for-bit the ones they
//   always were): it rewrites one header field of one page
//   of the live streamed-big chain — the pages walked from
//   the tree-reported chain head at baseline build time, so
//   every such mutation lands on a chain the exercise
//   actually reads (cumulative total length, the streamed
//   flag, the next pointer, the payload length, the chain
//   kind) and reseals the checksum, so the strict chain
//   reader is what must reject the damage. That mode's
//   exercise is stricter than robustness: the live streamed
//   values, read back through get and stream_get, must come
//   back byte-exact or fail cleanly — a wrong-bytes success
//   is a misread and fails the iteration.
//
// WAL record streams have their own dedicated fuzzing in
// tests/wal_fuzz_test.cpp (analysis oracle, codec canonical
// form, tail-damage recovery); Part B's segment modes only add
// damage outside that suite's tail-confined region.
//
// Reproduction:
//   jomodb-fuzz-bytes-test [iterations] [first_seed]
//   JOMODB_FUZZ_BYTES_SEED=<n>   run exactly iteration seed <n>
// A failure line names the seed and the mutation mode; rerunning
// that seed replays the identical mutation.

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <map>
#include <optional>
#include <random>
#include <string>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "common/config.hpp"
#include "core/db_inner.hpp"
#include "jomodb/jomodb.hpp"
#include "scheduler/scheduler.hpp"
#include "storage/page.hpp"
#include "tree/tree.hpp"
#include "test_cleanup.hpp"
#include "tree_checker.hpp"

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
    return "/tmp/jomodb-fuzzbytes-test-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name;
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
    ::unlink((base + ".conf").c_str());
    ::unlink((base + ".test.conf").c_str());
}

std::span<const std::byte> bytes_of(const std::string& s) {
    return {reinterpret_cast<const std::byte*>(s.data()), s.size()};
}

std::string string_of(const std::vector<std::byte>& v) {
    return {reinterpret_cast<const char*>(v.data()), v.size()};
}

void write_text_file(const std::string& path, const std::string& text) {
    FILE* f = std::fopen(path.c_str(), "w");
    if (!f) return;
    std::fwrite(text.data(), 1, text.size(), f);
    std::fclose(f);
}

std::vector<std::byte> read_whole_file(const std::string& path) {
    FILE* f = std::fopen(path.c_str(), "rb");
    if (!f) return {};
    std::vector<std::byte> bytes;
    std::byte buf[8192];
    std::size_t n;
    while ((n = std::fread(buf, 1, sizeof buf, f)) > 0) {
        bytes.insert(bytes.end(), buf, buf + n);
    }
    std::fclose(f);
    return bytes;
}

void write_whole_file(const std::string& path,
                      const std::vector<std::byte>& bytes) {
    FILE* f = std::fopen(path.c_str(), "wb");
    if (!f) return;
    if (!bytes.empty()) {
        std::fwrite(bytes.data(), 1, bytes.size(), f);
    }
    std::fclose(f);
}

// ----------------------------------------------------------------
// Part A: config text fuzzing.
// ----------------------------------------------------------------

void config_fuzz() {
    const std::string seed_text =
        "# a comment\n"
        "frame_count = 128\n"
        "storage.max_key_bytes = 1048576\n"
        "storage.max_value_bytes = 10737418240\n"
        "checkpoint.interval_seconds = 0\n"
        "checkpoint.wal_threshold_bytes = 67108864\n"
        "wal.segment_size_bytes = 16384\n"
        "vacuum.interval_seconds = 600 # trailing comment\n"
        "vacuum.dead_percent_threshold = 20\n"
        "vacuum.delete_threshold = 10000\n"
        "vacuum.max_pages = 64\n"
        "vacuum.max_ms = 25\n"
        "scheduler.backoff_max_seconds = 3600\n"
        "deadlock.detection_interval_ms = 100\n"
        "tx.lock_wait_timeout_ms = 5000\n"
        "memory.transaction_limit_bytes = 268435456\n"
        "log.file = /tmp/somewhere.log\n"
        "log.level = info\n"
        "log.max_file_bytes = 16777216\n"
        "log.max_files = 5\n"
        "log.stderr = false\n";
    std::mt19937_64 rng(0xC0FFEE);
    for (int iter = 0; iter < 30000; ++iter) {
        std::string text = seed_text;
        const int mutations = 1 + static_cast<int>(rng() % 4);
        for (int m = 0; m < mutations; ++m) {
            if (text.empty()) text = "x";  // a truncation may empty it
            switch (rng() % 6) {
                case 0: {  // flip a byte to a random printable
                    const std::size_t at = rng() % text.size();
                    text[at] = static_cast<char>(32 + rng() % 95);
                    break;
                }
                case 1: {  // truncate
                    text.resize(rng() % (text.size() + 1));
                    break;
                }
                case 2: {  // duplicate a random line
                    const std::size_t at = rng() % text.size();
                    const std::size_t nl = text.find('\n', at);
                    if (nl != std::string::npos) {
                        text.insert(nl + 1, text.substr(at, nl - at + 1));
                    }
                    break;
                }
                case 3: {  // append digits (overflow the value)
                    const std::size_t at = rng() % text.size();
                    text.insert(at, "99999999999999999999");
                    break;
                }
                case 4: {  // insert a random token
                    static const char* kTokens[] = {
                        "=", "frame_count", "#", "\n", "  ", "true",
                        "log.level =", "0x10", "-1", "1e3", ".."};
                    const std::size_t at = rng() % (text.size() + 1);
                    text.insert(at, kTokens[rng() % 11]);
                    break;
                }
                default: {  // delete a span
                    const std::size_t at = rng() % text.size();
                    const std::size_t len =
                        std::min<std::size_t>(1 + rng() % 24,
                                              text.size() - at);
                    text.erase(at, len);
                    break;
                }
            }
        }
        if (text.empty()) continue;
        auto first = internal::parse_config_text(text, "fuzz");
        auto second = internal::parse_config_text(text, "fuzz");
        // The parser is pure: it returns, and it agrees with
        // itself. (Either verdict is acceptable.)
        CHECK(first.has_value() == second.has_value());
        if (failures > 20) return;
    }
}

// ----------------------------------------------------------------
// Part B: database file fuzzing.
// ----------------------------------------------------------------

struct Pristine {
    std::vector<std::byte> db_file;
    std::map<int, std::vector<std::byte>> segments;  // index -> bytes
    std::string conf_text;
    std::size_t page_count = 0;
    // Page indices of the LIVE streamed-big value chain —
    // the streamed-header mode's targets, walked from the
    // chain head the tree reports for the key at build time
    // (see build_pristine). Not every bit-1 page the file
    // image holds: the vacuum-collected streamed-gone
    // chain's pages stay bit-1 in the image, and a mutation
    // there would be inert. Empty in the plain baseline.
    std::vector<std::size_t> streamed_pages;
};

// The streamed baseline's live values, set at build time and
// inherited by the forked exercise children: mode 9's reads
// must reproduce them exactly or fail cleanly.
std::string g_streamed_big_expected;
std::string g_streamed_small_expected;
// The mutation mode of the iteration being exercised (-1 =
// not mode 9); read by the child after fork.
int g_exercise_mode = -1;

void commit_put(Db& db, const std::string& key, const std::string& value) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    CHECK(tx.value().put(key, bytes_of(value)).has_value());
    CHECK(tx.value().commit().has_value());
}

// Commits one streamed value (design-mvcc/08): opened,
// written in `chunk`-byte pieces, finished, committed.
void commit_stream_put(Db& db, const std::string& key,
                       const std::string& value, std::size_t chunk) {
    auto tx = db.begin();
    CHECK(tx.has_value());
    if (!tx) return;
    auto stream = tx.value().stream_put(key);
    CHECK(stream.has_value());
    if (!stream) return;
    std::size_t pos = 0;
    while (pos < value.size()) {
        const std::size_t n = std::min(chunk, value.size() - pos);
        CHECK(stream.value()
                  .write(bytes_of(value.substr(pos, n)))
                  .has_value());
        pos += n;
    }
    CHECK(stream.value().finish().has_value());
    CHECK(tx.value().commit().has_value());
}

// A deterministic streamed-baseline pattern (distinguishable
// from the plain baseline's letter fills).
std::string streamed_pattern(std::size_t size, unsigned seed) {
    std::string v(size, '\0');
    for (std::size_t i = 0; i < size; ++i) {
        v[i] = static_cast<char>((seed * 131 + i * 7 + (i >> 4)) & 0xFF);
    }
    return v;
}

std::vector<std::pair<int, std::string>> segment_files(
    const std::string& base) {
    std::vector<std::pair<int, std::string>> out;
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
            out.emplace_back(std::atoi(name.c_str() + prefix.size()),
                             entry.path().string());
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

Pristine build_pristine(const std::string& base, bool with_streamed) {
    cleanup(base);
    Pristine pristine;
    pristine.conf_text =
        "wal.segment_size_bytes = 16384\n"
        "checkpoint.interval_seconds = 0\n"
        "checkpoint.wal_threshold_bytes = 0\n"
        "vacuum.interval_seconds = 0\n"
        "vacuum.dead_percent_threshold = 0\n"
        "vacuum.delete_threshold = 0\n";
    write_text_file(base + ".test.conf", pristine.conf_text);
    {
        auto db = Db::open_with_options(
            base, Options{.frame_count = 128,
                          .config_path = base + ".test.conf"});
        CHECK(db.has_value());
        if (!db) return pristine;
        // A few hundred small keys: a multi-level tree.
        for (int i = 0; i < 240; ++i) {
            char key[16];
            std::snprintf(key, sizeof key, "b%03d", i);
            std::string value((i * 37) % 280 + 20,
                              static_cast<char>('a' + i % 26));
            commit_put(db.value(), key, value);
        }
        // Long keys (key overflow chains).
        commit_put(db.value(), std::string(1100, 'x') + "A", "long-a");
        commit_put(db.value(), std::string(1100, 'x') + "B", "long-b");
        commit_put(db.value(), std::string(2500, 'y'), "long-y");
        // Big values (value overflow chains).
        commit_put(db.value(), "big0", std::string(5000, 'p'));
        commit_put(db.value(), "big1", std::string(12000, 'q'));
        commit_put(db.value(), "big2", std::string(30000, 'r'));
        commit_put(db.value(), "big3", std::string(4032, 's'));
        commit_put(db.value(), "big4", std::string(4033, 't'));
        // A hot key: hundreds of versions, spill batches.
        for (int i = 0; i < 260; ++i) {
            commit_put(db.value(), "hot",
                       "hv" + std::to_string(i) +
                           std::string(36, '.'));
        }
        // Tombstones.
        for (int i = 0; i < 240; i += 6) {
            char key[16];
            std::snprintf(key, sizeof key, "b%03d", i);
            auto tx = db.value().begin();
            CHECK(tx.has_value());
            if (!tx) return pristine;
            CHECK(tx.value().delete_(key).has_value());
            CHECK(tx.value().commit().has_value());
        }
        {
            auto tx = db.value().begin();
            CHECK(tx.has_value());
            if (!tx) return pristine;
            CHECK(tx.value().delete_("big2").has_value());
            CHECK(tx.value().commit().has_value());
        }
        if (with_streamed) {
            // Streamed artefacts (design-mvcc/08): a live
            // multi-page bit-1 chain, a streamed value that
            // finishes inline-sized, and a streamed chain
            // whose key is then overwritten — the vacuum pass
            // below collects that chain, so the baseline
            // carries a vacuumed streamed chain's pages too.
            g_streamed_big_expected = streamed_pattern(20000, 5);
            g_streamed_small_expected = streamed_pattern(500, 6);
            commit_stream_put(db.value(), "streamed-big",
                              g_streamed_big_expected, 3000);
            commit_stream_put(db.value(), "streamed-small",
                              g_streamed_small_expected, 128);
            commit_stream_put(db.value(), "streamed-gone",
                              streamed_pattern(12000, 7), 4032);
            commit_put(db.value(), "streamed-gone", "gone");
        }
        CHECK(db.value().shutdown().has_value());
    }
    if (with_streamed) {
        // One driven vacuum + checkpoint round (the
        // fuzz_ops task-phase pattern): collects the dead
        // streamed chain and flushes every page to the DB
        // file, so the byte image below holds the streamed
        // pages themselves.
        internal::LoadedConfig loaded;
        loaded.config.frame_count = 128;
        loaded.config.checkpoint_interval_seconds = 0;
        loaded.config.checkpoint_wal_threshold_bytes = 0;
        loaded.config.vacuum_interval_seconds = 0;
        loaded.config.vacuum_dead_percent_threshold = 0;
        loaded.config.vacuum_delete_threshold = 0;
        loaded.config.vacuum_max_pages = 100000;
        loaded.config.vacuum_max_ms = 10000;
        auto inner = DbInner::open_existing(base, Options{}, loaded);
        CHECK(inner.has_value());
        if (inner) {
            CHECK(inner.value()->scheduler()
                      .run_task_now("vacuum")
                      .has_value());
            CHECK(inner.value()->scheduler()
                      .run_task_now("checkpoint")
                      .has_value());
            // Mode 9's targets: exactly the live streamed-big
            // chain's pages, walked now — from the head the
            // tree reports for the key, along the next
            // pointers — while the state that defines
            // "live" is open. (Scanning the file image for
            // bit-1 pages instead would also index the
            // vacuum-collected streamed-gone chain's pages:
            // still bit-1 in the image, referenced by
            // nothing, and mutations there are inert.)
            Tree tree(*inner.value());
            std::vector<Tree::VersionInfo> versions;
            auto visited = tree.visit_chain(
                "streamed-big",
                [&](const std::vector<Tree::VersionInfo>& c) {
                    versions = c;
                });
            CHECK(visited.has_value());
            CHECK(versions.size() == 1);
            if (versions.size() == 1) {
                CHECK(versions[0].value_chain_head != kNoPage);
                const std::size_t want =
                    (versions[0].value_length +
                     kOverflowPayloadSize - 1) /
                    kOverflowPayloadSize;
                PageId page = versions[0].value_chain_head;
                while (page != kNoPage) {
                    pristine.streamed_pages.push_back(page);
                    auto guard = inner.value()->pool.fetch(
                        page, LatchMode::kRead);
                    CHECK(guard.has_value());
                    if (!guard) break;
                    page = OverflowPage(guard.value().bytes())
                               .next_page();
                }
                CHECK(pristine.streamed_pages.size() == want);
            }
            CHECK(inner.value()->shutdown().has_value());
        }
    }
    pristine.db_file = read_whole_file(base);
    for (const auto& [index, path] : segment_files(base)) {
        pristine.segments[index] = read_whole_file(path);
    }
    pristine.page_count = pristine.db_file.size() / kPageSize;
    cleanup(base);
    return pristine;
}

void store_u64(std::vector<std::byte>& bytes, std::size_t off,
               std::uint64_t v) {
    for (int i = 0; i < 8; ++i) {
        bytes[off + i] = static_cast<std::byte>((v >> (8 * i)) & 0xFF);
    }
}
void store_u16(std::vector<std::byte>& bytes, std::size_t off,
               std::uint16_t v) {
    bytes[off] = static_cast<std::byte>(v & 0xFF);
    bytes[off + 1] = static_cast<std::byte>((v >> 8) & 0xFF);
}

// Reseals the checksum of the page starting at `page_off`, so a
// structural mutation reaches the parsers behind the CRC.
void reseal(std::vector<std::byte>& file, std::size_t page_off) {
    std::array<std::byte, kPageSize> image;
    std::memcpy(image.data(), file.data() + page_off, kPageSize);
    seal_page_checksum(image);
    std::memcpy(file.data() + page_off, image.data(), kPageSize);
}

// Applies one mutation; returns a short mode name for reports.
const char* apply_mutation(Pristine& files, std::mt19937_64& rng,
                           int mode) {
    auto& db = files.db_file;
    const std::size_t pages = files.page_count;
    auto flip = [&](std::vector<std::byte>& bytes, std::size_t lo,
                    std::size_t hi, int count) {
        for (int i = 0; i < count && hi > lo; ++i) {
            const std::size_t at = lo + rng() % (hi - lo);
            bytes[at] = bytes[at] ^
                        static_cast<std::byte>(1 + rng() % 255);
        }
    };
    switch (mode) {
        case 0:  // byte flips anywhere in the DB file
            flip(db, 0, db.size(), 1 + static_cast<int>(rng() % 10));
            return "db-flips";
        case 1: {  // flips inside one page's header
            const std::size_t page = rng() % pages;
            flip(db, page * kPageSize, page * kPageSize + 64,
                 1 + static_cast<int>(rng() % 6));
            return "header-flips";
        }
        case 2: {  // header field corruption, checksum resealed
            const std::size_t page = rng() % pages;
            const std::size_t off = page * kPageSize;
            const std::uint8_t type =
                std::to_integer<std::uint8_t>(db[off]);
            struct Field {
                std::size_t off;
                int width;  // bytes: 1, 2, or 8
            };
            std::vector<Field> fields;
            if (type == kOverflowPageType) {
                fields = {{2, 2}, {4, 2}, {16, 8}, {24, 8}, {32, 8}};
            } else {
                fields = {{0, 1}, {2, 2},  {4, 2},  {6, 2},
                          {16, 8}, {24, 2}, {32, 8}, {40, 8}};
            }
            const Field f = fields[rng() % fields.size()];
            if (f.width == 1) {
                db[off + f.off] =
                    static_cast<std::byte>(rng() % 256);
            } else if (f.width == 2) {
                store_u16(db, off + f.off,
                          static_cast<std::uint16_t>(rng() % 65536));
            } else {
                store_u64(db, off + f.off, rng());
            }
            reseal(db, off);
            return "field-corruption";
        }
        case 3: {  // bogus cross-reference, checksum resealed
            const std::size_t page = rng() % pages;
            const std::size_t off = page * kPageSize;
            static const std::uint64_t kBogus[] = {
                0, 1, 0xFFFF'FFFF'FFFF'FFFFull, 777777};
            const std::uint64_t bogus = kBogus[rng() % 4];
            std::size_t field;
            if (rng() % 3 == 0) {
                // A random aligned offset in the content area:
                // child pointers, chain heads, cell fields.
                field = 64 + 8 * (rng() % ((kPageSize - 64) / 8));
            } else {
                const std::uint8_t type =
                    std::to_integer<std::uint8_t>(db[off]);
                if (type == kOverflowPageType) {
                    field = rng() % 2 == 0 ? 16 : 32;
                } else {
                    field = rng() % 2 == 0 ? 16 : 40;
                }
            }
            store_u64(db, off + field, bogus);
            reseal(db, off);
            return "bogus-reference";
        }
        case 4: {  // truncate the DB file (both meta pages stay)
            const std::size_t len =
                8192 + rng() % (db.size() - 8192);
            db.resize(len);
            return "db-truncate";
        }
        case 5: {  // zero one whole page
            const std::size_t page = rng() % pages;
            std::memset(db.data() + page * kPageSize, 0, kPageSize);
            return "page-zero";
        }
        case 6: {  // page transposition: both pages stay
                   // checksum-valid, each at the other's PageId
            std::size_t a = rng() % pages, b = rng() % pages;
            if (a == b) b = (b + 1) % pages;
            std::swap_ranges(db.begin() + a * kPageSize,
                             db.begin() + (a + 1) * kPageSize,
                             db.begin() + b * kPageSize);
            return "page-swap";
        }
        case 9: {  // streamed-chain header corruption, resealed
            // One header field of one bit-1 overflow page of
            // the streamed baseline (offsets per
            // storage/page.cpp's overflow header): the
            // cumulative total length, the streamed flag
            // itself, the next pointer, the payload length,
            // or the chain kind. The checksum is resealed, so
            // the strict chain reader — its cumulative-length
            // validation, its kind and walk bounds — is what
            // must reject the damage (08 sections 3.2/4.2).
            if (files.streamed_pages.empty()) {
                flip(db, 0, db.size(), 1);  // no target: a plain flip
                return "streamed-header";
            }
            const std::size_t page =
                files.streamed_pages[rng() % files.streamed_pages.size()];
            const std::size_t off = page * kPageSize;
            switch (rng() % 5) {
                case 0:  // cumulative total length
                    store_u64(db, off + 24, rng());
                    break;
                case 1:  // clear the streamed flag (bit 1)
                    db[off + 1] = static_cast<std::byte>(
                        std::to_integer<unsigned>(db[off + 1]) & ~2u);
                    break;
                case 2:  // next pointer: plausible-but-wrong page
                    store_u64(db, off + 16, rng() % (pages + 64));
                    break;
                case 3:  // payload length
                    store_u16(db, off + 4,
                              static_cast<std::uint16_t>(rng() % 8192));
                    break;
                default:  // chain kind
                    store_u16(db, off + 2,
                              static_cast<std::uint16_t>(rng() % 8));
                    break;
            }
            reseal(db, off);
            return "streamed-header";
        }
        case 7: {  // byte flips in a random WAL segment
            auto it = files.segments.begin();
            std::advance(it, rng() % files.segments.size());
            flip(it->second, 0, it->second.size(),
                 1 + static_cast<int>(rng() % 10));
            return "wal-flips";
        }
        default: {  // truncate a random WAL segment
            auto it = files.segments.begin();
            std::advance(it, rng() % files.segments.size());
            it->second.resize(rng() % (it->second.size() + 1));
            return "wal-truncate";
        }
    }
}

// The child-side exercise: open the mutated copy and use it.
// Every API result — success or any ErrorState — is acceptable;
// only a crash, a hang, or UB fails (the parent observes the
// first two). Returns a process exit code.
int exercise(const std::string& base) {
    Options options;
    options.frame_count = 64;
    options.config_path = base + ".test.conf";
    auto opened = Db::open_with_options(base, options);
    if (!opened) return 0;  // clean rejection
    bool scanned = false;
    {
        Db db = std::move(opened).value();
        auto scan = [&]() {
            auto tx = db.begin();
            if (!tx) return false;
            auto entries = tx.value().scan_range("", "");
            if (!entries) return false;
            auto got = tx.value().get("b100");
            (void)got;
            return tx.value().commit().has_value();
        };
        scanned = scan();
        {
            auto tx = db.begin();
            if (tx) {
                auto put = tx.value().put(
                    "fuzz-probe", bytes_of(std::string("x")));
                if (put) {
                    auto done = tx.value().commit();
                    (void)done;
                } else {
                    auto rolled = tx.value().rollback();
                    (void)rolled;
                }
            }
        }
        if (g_exercise_mode == 9) {
            // The streamed baseline's live values, read back
            // through the one-shot path and the streaming
            // strict reader: a clean error is acceptable, the
            // exact pristine bytes are acceptable, and
            // anything else — wrong bytes, a wrong total at
            // open, a cleanly truncated stream — is a misread
            // and fails the iteration (exit code 3, which the
            // parent reports like any other child failure).
            auto tx = db.begin();
            if (tx) {
                auto got = tx.value().get("streamed-big");
                if (got && string_of(got.value()) !=
                               g_streamed_big_expected) {
                    return 3;
                }
                auto small = tx.value().get("streamed-small");
                if (small && string_of(small.value()) !=
                                 g_streamed_small_expected) {
                    return 3;
                }
                auto streamed = tx.value().stream_get("streamed-big");
                if (streamed) {
                    if (streamed.value().size() !=
                        g_streamed_big_expected.size()) {
                        return 3;
                    }
                    std::string assembled;
                    bool read_error = false;
                    std::vector<std::byte> buf(5000);
                    while (assembled.size() <
                           g_streamed_big_expected.size()) {
                        auto n = streamed.value().read(buf);
                        if (!n) {
                            read_error = true;
                            break;
                        }
                        if (n.value() == 0) break;
                        assembled.append(
                            reinterpret_cast<const char*>(buf.data()),
                            n.value());
                    }
                    if (!read_error &&
                        assembled != g_streamed_big_expected) {
                        return 3;
                    }
                }
                auto rolled = tx.value().rollback();
                (void)rolled;
            }
        }
        auto shut = db.shutdown();
        (void)shut;
    }  // the handle is gone before the checker scope below
    if (scanned) {
        // The invariant checker over whatever the recovery
        // produced: its verdict is meaningless on a mutated
        // tree (false is expected), but it must not crash.
        auto inner = DbInner::open_existing(base, Options{});
        if (inner) {
            jomodb_test::InvariantChecker checker(*inner.value());
            (void)checker.run();
            auto done = inner.value()->shutdown();
            (void)done;
        }
    }
    return 0;
}

void db_fuzz(long iterations, std::uint64_t first_seed) {
    const std::string pristine_base = scratch_path("pristine");
    Pristine pristine = build_pristine(pristine_base, false);
    CHECK(pristine.page_count > 10);
    CHECK(!pristine.segments.empty());
    if (pristine.page_count <= 10) return;
    std::printf("fuzz_bytes: pristine baseline %zu pages, %zu "
                "segment(s)\n",
                pristine.page_count, pristine.segments.size());
    const std::string streamed_base = scratch_path("pristine-streamed");
    Pristine streamed = build_pristine(streamed_base, true);
    CHECK(streamed.page_count > 10);
    if (streamed.page_count <= 10) return;
    std::printf("fuzz_bytes: streamed baseline %zu pages, %zu "
                "live streamed-chain page(s)\n",
                streamed.page_count, streamed.streamed_pages.size());

    const std::string base = scratch_path("case");
    long accepted = 0, rejected = 0;
    long mode9_iters = 0;
    for (long iter = 0; iter < iterations; ++iter) {
        const std::uint64_t seed = first_seed + iter;
        std::mt19937_64 rng(seed * 0xD1B54A32D192ED03ull + 3);
        // The streamed-header mode is chosen by a side hash
        // of the seed, never from `rng`: the original modes'
        // draws stay bit-for-bit the ones they always were
        // (the pinned seeds 5358/5366 included — neither
        // hashes to the targeted residue).
        const bool targeted = ((seed * 2654435761ull) >> 32) % 5 == 0;
        if (targeted) ++mode9_iters;
        Pristine files = targeted ? streamed : pristine;
        const int mode = targeted ? 9 : static_cast<int>(rng() % 9);
        const char* mode_name = apply_mutation(files, rng, mode);
        g_exercise_mode = mode;
        cleanup(base);
        write_whole_file(base, files.db_file);
        for (const auto& [index, bytes] : files.segments) {
            char suffix[32];
            std::snprintf(suffix, sizeof suffix, ".wal.%010d", index);
            write_whole_file(base + suffix, bytes);
        }
        write_text_file(base + ".test.conf", files.conf_text);

        std::fflush(nullptr);
        const pid_t pid = ::fork();
        if (pid == 0) {
            ::_exit(exercise(base));
        }
        // Parent: wait with a timeout — a hang is a finding,
        // not a stalled suite.
        int status = 0;
        bool exited = false;
        for (int waited = 0; waited < 300; ++waited) {
            const pid_t done = ::waitpid(pid, &status, WNOHANG);
            if (done == pid) {
                exited = true;
                break;
            }
            pollfd pfd{/*fd=*/-1, 0, 0};
            ::poll(&pfd, 0, 100);  // 100 ms slices, 30 s total
        }
        if (!exited) {
            ::kill(pid, SIGKILL);
            ::waitpid(pid, &status, 0);
            std::fprintf(stderr,
                         "FAIL fuzz_bytes seed %llu mode %s: hang "
                         "(child killed after 30 s)\n",
                         static_cast<unsigned long long>(seed),
                         mode_name);
            ++failures;
        } else if (WIFSIGNALED(status)) {
            std::fprintf(stderr,
                         "FAIL fuzz_bytes seed %llu mode %s: child "
                         "killed by signal %d\n",
                         static_cast<unsigned long long>(seed),
                         mode_name, WTERMSIG(status));
            ++failures;
        } else if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
            std::fprintf(stderr,
                         "FAIL fuzz_bytes seed %llu mode %s: child "
                         "exit status %d\n",
                         static_cast<unsigned long long>(seed),
                         mode_name,
                         WIFEXITED(status) ? WEXITSTATUS(status) : -1);
            ++failures;
        }
        if (failures > 10) break;
        (void)accepted;
        (void)rejected;
    }
    if (iterations > 1) {
        // Every mode-9 iteration mutates one of the live
        // streamed-big chain's pages (build_pristine's walk),
        // so this count is the mode's effective coverage.
        std::printf("fuzz_bytes: %ld of %ld iterations ran "
                    "mode 9 against the live streamed chain\n",
                    mode9_iters, iterations);
    }
    cleanup(base);
}

}  // namespace

int main(int argc, char** argv) {
    long iterations = 150;
    std::uint64_t first_seed = 1;
    bool explicit_selection = false;
    if (const char* env = std::getenv("JOMODB_FUZZ_BYTES_SEED")) {
        first_seed = std::strtoull(env, nullptr, 10);
        iterations = 1;
        explicit_selection = true;
    }
    if (argc > 1) iterations = std::strtol(argv[1], nullptr, 10);
    if (argc > 2) first_seed = std::strtoull(argv[2], nullptr, 10);
    if (argc > 1) explicit_selection = true;

    config_fuzz();
    db_fuzz(iterations, first_seed);
    if (!explicit_selection) {
        // Pinned regression seeds, run as part of the default
        // (ctest) campaign only: each was found by the extended
        // campaign and names a fixed memory-safety defect in the
        // page parsers, so the default suite must keep exercising
        // them. 5358: page-swap putting an overflow page's bytes
        // where a leaf was expected (a garbage key length became
        // an out-of-page descriptor span). 5366: a corrupted cell
        // count sending the open-time FSM rebuild's slot walk
        // past the page image.
        db_fuzz(1, 5358);
        db_fuzz(1, 5366);
    }
    if (failures == 0) {
        std::printf("fuzz_bytes_test: all checks passed\n");
        return 0;
    }
    std::fprintf(stderr, "fuzz_bytes_test: %d failure(s)\n", failures);
    return 1;
}
