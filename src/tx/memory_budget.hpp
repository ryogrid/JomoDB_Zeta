#pragma once

// Memory budget (design-mvcc/07-memory-limit-and-spill.md
// section 3): the single counter every transaction's staged
// bytes are charged against. The configured limit is a SOFT
// steering threshold: it decides where staged bytes live
// (memory or the spill file), never whether work proceeds —
// charging never blocks, never fails an operation, and no
// transaction is ever aborted for memory alone (07 section
// 3.3). A limit of 0 disables the mechanism: nothing spills and
// staging behaves as the pre-enhancement library did, though
// the counter still tracks the total so tests and operators can
// see what transactions hold.
//
// Charges are taken through the move-only RAII handle
// MemoryCharge: construction adds bytes to the total,
// destruction subtracts them, so clearing a transaction's
// staged write set at its terminal transition releases
// everything it held, on every path, with no per-path release
// code to forget (07 section 3.2, invariant 1).

#include <cstdint>
#include <mutex>
#include <optional>
#include <utility>

namespace jomodb {

class MemoryBudget;

// One RAII charge against a MemoryBudget (07 section 3.2).
// Move-only: moving transfers the obligation, and reset() (or
// destruction) discharges it exactly once. A default-constructed
// or moved-from handle charges nothing.
class MemoryCharge {
  public:
    MemoryCharge() = default;
    MemoryCharge(const MemoryCharge&) = delete;
    MemoryCharge& operator=(const MemoryCharge&) = delete;
    MemoryCharge(MemoryCharge&& other) noexcept
        : budget_(other.budget_), bytes_(other.bytes_) {
        other.budget_ = nullptr;
        other.bytes_ = 0;
    }
    MemoryCharge& operator=(MemoryCharge&& other) noexcept {
        if (this != &other) {
            reset();
            budget_ = other.budget_;
            bytes_ = other.bytes_;
            other.budget_ = nullptr;
            other.bytes_ = 0;
        }
        return *this;
    }
    ~MemoryCharge() { reset(); }

    // Discharges the charge now (idempotent).
    void reset();
    std::uint64_t bytes() const { return bytes_; }
    bool active() const { return budget_ != nullptr && bytes_ > 0; }

  private:
    friend class MemoryBudget;
    MemoryCharge(MemoryBudget* budget, std::uint64_t bytes)
        : budget_(budget), bytes_(bytes) {}

    MemoryBudget* budget_ = nullptr;  // non-owning; the budget
                                      // lives in DbInner, which
                                      // outlives every charge
    std::uint64_t bytes_ = 0;
};

class MemoryBudget {
  public:
    explicit MemoryBudget(std::uint64_t limit_bytes) : limit_(limit_bytes) {}

    MemoryBudget(const MemoryBudget&) = delete;
    MemoryBudget& operator=(const MemoryBudget&) = delete;

    // The configured soft limit (0 = disabled, 07 section 9.1).
    std::uint64_t limit() const { return limit_; }
    bool enabled() const { return limit_ > 0; }

    // The current charged total: the sum over all live
    // transactions of their staged payloads, retained keys,
    // bookkeeping and transient operation copies (07 section
    // 2). Test-visible (the suites assert the soft-limit
    // behaviour against it through DbInner's accessor).
    std::uint64_t charged_bytes() const {
        std::lock_guard<std::mutex> lock(mutex_);
        return total_;
    }

    // charge(n): always succeeds (07 section 3.2). Used for
    // bookkeeping and for payloads below the spill granularity,
    // which are memory-resident by rule.
    MemoryCharge charge(std::uint64_t bytes) {
        add(bytes);
        return MemoryCharge(this, bytes);
    }

    // try_charge(n): succeeds only if the budget admits the
    // bytes (total + n <= limit, or the limit is disabled).
    // Used for spill candidates, whose caller spills instead
    // when it fails (07 sections 3.2 and 5.2). Never blocks.
    std::optional<MemoryCharge> try_charge(std::uint64_t bytes) {
        std::lock_guard<std::mutex> lock(mutex_);
        if (limit_ > 0 && bytes > limit_ - std::min(total_, limit_)) {
            return std::nullopt;
        }
        total_ += bytes;
        return MemoryCharge(this, bytes);
    }

  private:
    friend class MemoryCharge;

    void add(std::uint64_t bytes) {
        std::lock_guard<std::mutex> lock(mutex_);
        total_ += bytes;
    }
    void release(std::uint64_t bytes) {
        std::lock_guard<std::mutex> lock(mutex_);
        // Charges are released exactly once by construction
        // (one handle, one discharge); the clamp only guards
        // against a bookkeeping bug turning the counter into a
        // wrapped-around fiction.
        total_ = bytes <= total_ ? total_ - bytes : 0;
    }

    const std::uint64_t limit_;
    mutable std::mutex mutex_;
    std::uint64_t total_ = 0;  // under mutex_
};

inline void MemoryCharge::reset() {
    if (budget_ != nullptr && bytes_ > 0) {
        budget_->release(bytes_);
    }
    budget_ = nullptr;
    bytes_ = 0;
}

}  // namespace jomodb
