// Phase 5 end-to-end test: drives the real jomodb-cli binary over
// pipes through scripted sessions (08-client-repl.md sections 4
// and 6). Scenarios:
//   1. the section 4 example session, verbatim (fresh database);
//   2. persistence across processes (a second invocation on the
//      same file sees the committed data);
//   3. error behaviour (no active transaction, already active,
//      not found, unknown command, usage errors, empty scan,
//      oversized key/value rejected with the bracketed error
//      format while the transaction stays active) and EOF with a
//      transaction active (rolled back before exit);
//   4. kill -9 smoke test: killed between put and commit, a
//      restart shows the uncommitted change absent and the
//      previously committed data intact;
//   5. invocation failures (no argument, unopenable path) exit 1;
//   6. a CRLF-scripted session behaves exactly like the LF one.
// Because stdin is a pipe, the client prints no prompt, so the
// expected transcripts below are exact byte-for-byte stdout.

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <string>
#include <string_view>

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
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

std::string cli_path(const char* argv0) {
    const auto sibling =
        std::filesystem::path(argv0).parent_path() / "jomodb-cli";
    if (std::filesystem::exists(sibling)) return sibling.string();
    return "./jomodb-cli";
}

std::string scratch_path(const char* name) {
    return "/tmp/jomodb-repl-" +
           std::to_string(static_cast<long>(::getpid())) + "-" + name +
           ".db";
}

void cleanup(const std::string& base) {
    jomodb_test::remove_db_files(base);
}

// One running jomodb-cli process with piped stdin/stdout. Output is
// accumulated in `pending`; nothing is consumed implicitly, so a
// scenario can inspect everything the client printed.
struct Session {
    pid_t pid = -1;
    int to_child = -1;
    int from_child = -1;
    std::string pending;
};

Session spawn(const std::string& cli, const std::string& db) {
    int in_pipe[2];
    int out_pipe[2];
    CHECK(::pipe(in_pipe) == 0);
    CHECK(::pipe(out_pipe) == 0);
    const pid_t pid = ::fork();
    CHECK(pid >= 0);
    if (pid == 0) {
        ::dup2(in_pipe[0], STDIN_FILENO);
        ::dup2(out_pipe[1], STDOUT_FILENO);
        ::close(in_pipe[0]);
        ::close(in_pipe[1]);
        ::close(out_pipe[0]);
        ::close(out_pipe[1]);
        ::execl(cli.c_str(), cli.c_str(), db.c_str(),
                static_cast<char*>(nullptr));
        ::_exit(127);
    }
    ::close(in_pipe[0]);
    ::close(out_pipe[1]);
    Session session;
    session.pid = pid;
    session.to_child = in_pipe[1];
    session.from_child = out_pipe[0];
    return session;
}

void send(Session& s, std::string_view text) {
    while (!text.empty()) {
        const ssize_t n = ::write(s.to_child, text.data(), text.size());
        if (n < 0) {
            if (errno == EINTR) continue;
            CHECK(n >= 0);
            return;
        }
        text.remove_prefix(static_cast<std::size_t>(n));
    }
}

// One poll/read step; returns false on EOF or timeout (20 s without
// output: the client is hung).
bool pump(Session& s) {
    int idle_polls = 0;
    while (true) {
        pollfd pfd{s.from_child, POLLIN, 0};
        const int ready = ::poll(&pfd, 1, /*timeout_ms=*/100);
        if (ready < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (ready == 0) {
            if (++idle_polls > 200) return false;
            continue;
        }
        char chunk[4096];
        const ssize_t n = ::read(s.from_child, chunk, sizeof(chunk));
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;  // EOF
        s.pending.append(chunk, static_cast<std::size_t>(n));
        return true;
    }
}

// Reads until `needle` has occurred `count` times in the output so
// far (used to synchronise with the client before killing it).
bool read_until(Session& s, const std::string& needle, int count) {
    auto occurrences = [&s, &needle] {
        int found = 0;
        std::size_t pos = 0;
        while ((pos = s.pending.find(needle, pos)) != std::string::npos) {
            ++found;
            pos += needle.size();
        }
        return found;
    };
    while (occurrences() < count) {
        if (!pump(s)) return false;
    }
    return true;
}

// Closes the client's stdin, drains its remaining output, waits for
// it, and returns its exit status (-1 if it did not exit normally).
// The wait is bounded: a wedged client fails this test instead of
// hanging the whole suite.
int finish(Session& s) {
    ::close(s.to_child);
    s.to_child = -1;
    while (pump(s)) {
    }
    ::close(s.from_child);
    s.from_child = -1;
    int status = 0;
    for (int i = 0; i < 200; ++i) {  // up to ~10 s
        const pid_t done = ::waitpid(s.pid, &status, WNOHANG);
        if (done == s.pid) {
            return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
        }
        if (done < 0) return -1;  // no such child (already reaped)
        ::usleep(50'000);
    }
    std::fprintf(stderr, "FAIL: client (pid %ld) did not exit\n",
                 static_cast<long>(s.pid));
    ++failures;
    ::kill(s.pid, SIGKILL);
    ::waitpid(s.pid, &status, 0);
    return -1;
}

void kill_and_reap(Session& s) {
    ::kill(s.pid, SIGKILL);
    int status = 0;
    ::waitpid(s.pid, &status, 0);
    CHECK(WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL);
    ::close(s.to_child);
    ::close(s.from_child);
}

void check_transcript(const char* scenario, const std::string& actual,
                      const std::string& expected) {
    if (actual == expected) return;
    std::fprintf(stderr,
                 "FAIL %s: transcript mismatch\n--- expected ---\n%s"
                 "--- actual ---\n%s---\n",
                 scenario, expected.c_str(), actual.c_str());
    ++failures;
}

// Scenarios 1+2: the section 4 example session verbatim, then a
// second process on the same file.
void example_and_persistence(const std::string& cli) {
    const std::string db = scratch_path("example");
    cleanup(db);
    {
        Session s = spawn(cli, db);
        send(s,
             "begin\n"
             "put apple red\n"
             "put banana yellow\n"
             "put cherry dark red\n"
             "get apple\n"
             "scan a c\n"
             "commit\n"
             "begin\n"
             "del banana\n"
             "scan\n"
             "rollback\n"
             "begin\n"
             "get banana\n"
             "commit\n"
             "quit\n");
        CHECK(finish(s) == 0);
        check_transcript("example session", s.pending,
                         "JomoDB REPL — opened " + db + " (created)\n"
                         "ok\n"          // begin
                         "ok\n"          // put apple
                         "ok\n"          // put banana
                         "ok\n"          // put cherry
                         "red\n"         // get apple
                         "apple = red\n"
                         "banana = yellow\n"
                         "(2 entries)\n"  // scan a c
                         "ok\n"           // commit
                         "ok\n"           // begin
                         "ok\n"           // del banana
                         "apple = red\n"
                         "cherry = dark red\n"
                         "(2 entries)\n"  // scan
                         "ok\n"           // rollback
                         "ok\n"           // begin
                         "yellow\n"       // get banana
                         "ok\n"           // commit
                         "bye\n");
    }
    {
        Session s = spawn(cli, db);
        send(s,
             "begin\n"
             "get apple\n"
             "get cherry\n"
             "scan b\n"
             "scan\n"
             "commit\n"
             "quit\n");
        CHECK(finish(s) == 0);
        check_transcript("persistence", s.pending,
                         "JomoDB REPL — opened " + db + " (recovered)\n"
                         "ok\n"  // begin
                         "red\n"
                         "dark red\n"
                         "banana = yellow\n"
                         "cherry = dark red\n"
                         "(2 entries)\n"  // scan b (open-ended)
                         "apple = red\n"
                         "banana = yellow\n"
                         "cherry = dark red\n"
                         "(3 entries)\n"  // scan (everything)
                         "ok\n"           // commit
                         "bye\n");
    }
    cleanup(db);
}

// Scenario 3: error behaviour, then EOF with a transaction active.
void errors_and_eof(const std::string& cli) {
    const std::string db = scratch_path("errors");
    cleanup(db);
    // A 1,025-byte key and a 5,000-byte value: past the old
    // format limits, ordinary chained data since design-mvcc/06
    // (the configured limits are far above these), so both puts
    // succeed inside the error-behaviour scenario.
    const std::string big_key(1025, 'k');
    const std::string big_value(5000, 'v');
    {
        Session s = spawn(cli, db);
        send(s,
             "put x y\n"        // no transaction
             "get x\n"          // no transaction
             "commit\n"         // no transaction
             "rollback\n"       // no transaction
             "begin\n"
             "begin\n"          // already active
             "get nosuch\n"
             "del nosuch\n"
             "bogus cmd\n"
             "put\n"            // usage
             "get\n"            // usage
             "del\n"            // usage
             "scan q z\n"       // empty range
             "\n");             // blank line: ignored
        send(s, "put " + big_key + " v\n");       // ok (chained key)
        send(s, "put bigval " + big_value + "\n");  // ok (chained value)
        send(s,
             "put marker alive\n"  // succeeds: the tx stayed active
             "commit\n"
             "begin\n"
             "put temp ephemeral\n");
        // No quit: closing stdin is EOF with a transaction active,
        // which must roll back before exiting (08 section 3).
        CHECK(finish(s) == 0);
        check_transcript("errors and EOF", s.pending,
                         "JomoDB REPL — opened " + db + " (created)\n"
                         "error: no active transaction (use 'begin')\n"
                         "error: no active transaction (use 'begin')\n"
                         "error: no active transaction (use 'begin')\n"
                         "error: no active transaction (use 'begin')\n"
                         "ok\n"  // begin
                         "error: transaction already active\n"
                         "(not found)\n"  // get nosuch
                         "(not found)\n"  // del nosuch
                         "error: unknown command 'bogus'\n"
                         "error: usage: put <key> <value...>\n"
                         "error: usage: get <key>\n"
                         "error: usage: del <key>\n"
                         "(0 entries)\n"  // scan q z
                         "ok\n"  // put big_key
                         "ok\n"  // put bigval
                         "ok\n"  // put marker alive
                         "ok\n"  // commit
                         "ok\n"  // begin
                         "ok\n"  // put temp ephemeral
                         "bye\n");
    }
    {
        // The commit after the validation errors persisted `marker`;
        // the EOF rollback left no trace of `temp`.
        Session s = spawn(cli, db);
        send(s, "begin\nget marker\nget temp\ncommit\nquit\n");
        CHECK(finish(s) == 0);
        check_transcript("EOF rollback", s.pending,
                         "JomoDB REPL — opened " + db + " (recovered)\n"
                         "ok\n"
                         "alive\n"        // get marker
                         "(not found)\n"  // get temp
                         "ok\n"
                         "bye\n");
    }
    cleanup(db);
}

// Scenario 4: kill -9 between put and commit (08 section 6).
void kill9_smoke(const std::string& cli) {
    const std::string db = scratch_path("kill9");
    cleanup(db);
    {
        Session s = spawn(cli, db);
        send(s, "begin\nput keep committed\ncommit\nquit\n");
        CHECK(finish(s) == 0);
        check_transcript("kill9 setup", s.pending,
                         "JomoDB REPL — opened " + db + " (created)\n"
                         "ok\nok\nok\nbye\n");
    }
    {
        Session s = spawn(cli, db);
        send(s, "begin\n");
        CHECK(read_until(s, "ok\n", 1));
        send(s, "put ghost uncommitted\n");
        CHECK(read_until(s, "ok\n", 2));  // the put is acknowledged
        kill_and_reap(s);
    }
    {
        Session s = spawn(cli, db);
        send(s,
             "begin\n"
             "get ghost\n"
             "get keep\n"
             "scan\n"
             "commit\n"
             "quit\n");
        CHECK(finish(s) == 0);
        check_transcript("kill9 restart", s.pending,
                         "JomoDB REPL — opened " + db + " (recovered)\n"
                         "ok\n"             // begin
                         "(not found)\n"    // ghost never committed
                         "committed\n"      // keep survived
                         "keep = committed\n"
                         "(1 entries)\n"
                         "ok\n"  // commit
                         "bye\n");
    }
    cleanup(db);
}

// Scenario 5: invocation failures exit 1 without a session.
void invocation_failures(const std::string& cli) {
    auto run = [&cli](const char* arg) {
        const pid_t pid = ::fork();
        CHECK(pid >= 0);
        if (pid == 0) {
            const int devnull = ::open("/dev/null", O_WRONLY);
            if (devnull >= 0) {
                ::dup2(devnull, STDOUT_FILENO);
                ::dup2(devnull, STDERR_FILENO);
            }
            if (arg) {
                ::execl(cli.c_str(), cli.c_str(), arg,
                        static_cast<char*>(nullptr));
            } else {
                ::execl(cli.c_str(), cli.c_str(),
                        static_cast<char*>(nullptr));
            }
            ::_exit(127);
        }
        int status = 0;
        ::waitpid(pid, &status, 0);
        return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    };
    CHECK(run(nullptr) == 1);                     // usage
    CHECK(run("/nonexistent-dir/db.db") == 1);    // cannot open
}

// Scenario 6: CRLF line endings are accepted like LF ones (the
// client strips one trailing '\r' per line); the client's own
// output is unchanged, so the transcript is the LF one.
void crlf_session(const std::string& cli) {
    const std::string db = scratch_path("crlf");
    cleanup(db);
    {
        Session s = spawn(cli, db);
        send(s,
             "begin\r\n"
             "put crlf works\r\n"
             "get crlf\r\n"
             "commit\r\n"
             "quit\r\n");
        CHECK(finish(s) == 0);
        check_transcript("CRLF session", s.pending,
                         "JomoDB REPL — opened " + db + " (created)\n"
                         "ok\n"     // begin
                         "ok\n"     // put crlf works
                         "works\n"  // get crlf
                         "ok\n"     // commit
                         "bye\n");
    }
    cleanup(db);
}

}  // namespace

int main(int argc, char** argv) {
    (void)argc;
    const std::string cli = cli_path(argv[0]);
    example_and_persistence(cli);
    errors_and_eof(cli);
    kill9_smoke(cli);
    invocation_failures(cli);
    crlf_session(cli);
    if (failures != 0) {
        std::fprintf(stderr, "repl_test: %d check(s) failed\n",
                     failures);
        return 1;
    }
    std::puts("repl_test: all checks passed");
    return 0;
}
