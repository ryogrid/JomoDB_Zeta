# 用語集

<details>
<summary>関連ソースファイル</summary>

- [`src/core/tx_state.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/tx_state.hpp)
- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/storage/page.hpp)
- [`src/wal/log_record.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/wal/log_record.hpp)

</details>

このページは、JomoDB-Z 全体で使われる中核用語を、語彙の定義元である 3 つのヘッダー — トランザクション内部状態の `src/core/tx_state.hpp:TxState`、ページ形式の `src/storage/page.hpp`、WAL レコード形式の `src/wal/log_record.hpp` — に基づいて定義する用語集です。各用語は「どの型・定数・フィールドとして実装されているか」を出典付きで示すので、[2 コア:公開APIとトランザクション実行](2-Core.md) や [6 WALとチェックポイント](6-WAL-and-Checkpoint.md) などの個別ページを読む際の対応表として使えます。用語そのものがページの主題であるため、本ページでは個別ページのような単一コンポーネントの解説ではなく、3 ヘッダーにまたがる語彙の対応関係を扱います。

## 責務

- トランザクション用語の定義元を示すこと:`snapshot`(S(T))、書き込み集合(`write_set`)、段階書き込み集合(`staged_writes`)、終端遷移(terminal transition)などは `src/core/tx_state.hpp:TxState` のフィールドとコメントが正本です。
- ページ形式用語の定義元を示すこと:ページ、スロット、リーフセル、内部セル、オーバーフローページ、ハイキー、右リンクなどは `src/storage/page.hpp:TreePage` と同ファイルの定数群が正本です。
- WAL 用語の定義元を示すこと:レコード種別、LSN、prev LSN、スパン(span)、CLR、ATT、DPT、FsmSnapshot などは `src/wal/log_record.hpp:LogRecord` と `src/wal/log_record.hpp:LogRecordType` が正本です。
- 境界値を持つ用語については、定数名と実際の値を併記すること(例:インライン化の閾値 `kKeyInlineMax` = 1024 バイト)。

## 処理フロー

用語同士の関係は、1 回の Put がトランザクション状態・ページ・WAL の 3 層をどう横断するかで把握できます。

```mermaid
flowchart TD
    TX["公開ハンドル Tx"] --> ST["TxState スナップショット S(T) を保持"]
    ST -->|"Put / Delete"| SW["StagedWrite 段階書き込みエントリ"]
    SW -->|"メモリ常駐なら呼び出し中に適用"| CELL["リーフセル 固定部 56 バイト"]
    SW -->|"スピル時はコミット時に適用"| CELL
    CELL -->|"ページ変更をバイトスパンとして捕捉"| UR["LogRecord kUpdate"]
    UR --> WAL["WAL レコード列 LSN は論理ストリームのオフセット"]
    ST -->|"ロールバック"| UNDO["WriteEntry を逆順に undo し CLR を記録"]
    UNDO --> WAL
    WAL -->|"チェックポイント"| CKPT["LogRecord kEndCheckpoint ATT と DPT のスナップショット"]
```

読み取り(Get / ScanRange)は書き込みと逆で、`TxState.snapshot`(= S(T))に対して各キーのバージョン列を解決します。書き込みはスナップショットを無視し、キーロックの下で最新状態に対して作用します(`src/core/tx_state.hpp:TxState` の `snapshot` フィールドのコメント)。

## 主要ファイル

| ファイル | 役割 |
|---|---|
| `src/core/tx_state.hpp` | トランザクション内部状態の正本。`src/core/tx_state.hpp:TxState`、`src/core/tx_state.hpp:TxState::WriteEntry`、`src/core/tx_state.hpp:TxState::StagedWrite`、`src/core/tx_state.hpp:TxState::StreamSlot`、`src/core/tx_state.hpp:abort_transaction` |
| `src/storage/page.hpp` | ページ形式の正本。`src/storage/page.hpp:TreePage`、`src/storage/page.hpp:OverflowPage`、`src/storage/page.hpp:KeyDescriptor`、`src/storage/page.hpp:ValueData`、`src/storage/page.hpp:PageType`、および `kPageSize` などの形式定数 |
| `src/wal/log_record.hpp` | WAL レコード形式の正本。`src/wal/log_record.hpp:LogRecord`、`src/wal/log_record.hpp:LogRecordType`、`src/wal/log_record.hpp:LogSpan`、`src/wal/log_record.hpp:AttEntry`、`src/wal/log_record.hpp:DptEntry`、`src/wal/log_record.hpp:FsmSnapshotEntry`、`src/wal/log_record.hpp:encode_log_record`、`src/wal/log_record.hpp:decode_log_record` |

## 公開 API / エントリポイント

このページの 3 ヘッダーが他のコードに提供する主な入口は次のとおりです。

- `src/core/tx_state.hpp:abort_transaction` — `std::expected<void, ErrorState> abort_transaction(TxState& state)`。ARIES 形式のアボート手続きそのもの(詳細は「主要データ構造」の `TxState` の説明を参照)。
- `src/storage/page.hpp:TreePage::init` — ページイメージを空ページとして初期化する。`src/storage/page.hpp:TreePage::verify_checksum` / `src/storage/page.hpp:TreePage::seal_checksum` — チェックサムの検証と封印。
- `src/storage/page.hpp:verify_page_checksum` / `src/storage/page.hpp:seal_page_checksum` — 型バイトでディスパッチする、ツリーページ/オーバーフローページ両形式対応の検証・封印。
- `src/storage/page.hpp:OverflowPage::init` — オーバーフローページの初期化。`src/storage/page.hpp:OverflowPage::is_overflow_image` — 型バイトによるオーバーフロー判定。
- `src/wal/log_record.hpp:encode_log_record` — `LogRecord` を長さフィールドと CRC を埋めて直列化する。`src/wal/log_record.hpp:decode_log_record` — 先頭レコードを解析し、構造的欠陥はすべて `Error::Corrupt` を返す。

## 主要データ構造

### `TxState`(`src/core/tx_state.hpp:TxState`)

```cpp
struct TxState {
    enum class Phase { kActive, kCommitted, kAborted };

    DbInner* db = nullptr;  // non-owning; the Tx handle's
                            // shared_ptr<DbInner> keeps it alive
    TxId id = 0;
    Phase phase = Phase::kActive;

    // The terminal-transition claim (design-mvcc/02 section
    // 5.3's shutdown hazard): abort_transaction can be entered
    // for the same state from two threads at once — the owner
    // thread unwinding out of an interrupted lock wait, and
    // DbInner's shutdown/close abort pass — and the procedure
    // mutates shared per-transaction state (the write set, the
    // staged write set, the lock list), so it must run exactly
    // once. The first caller claims it here; a later caller
    // waits on terminal_done for the claim owner to finish and
    // then returns, rather than running the procedure twice.
    std::atomic<bool> abort_claimed{false};
    // Set when a terminal transition (abort, or a commit path
    // that finished the transaction) has fully run: releases
    // any abort_transaction caller waiting on the claim above.
    std::atomic<bool> terminal_done{false};

    // The MVCC snapshot sequence S(T) (design-mvcc/01 sections
    // 2 and 4.2): the commit sequence at Db::begin, fixed for
    // the transaction's life. Get/ScanRange resolve every key's
    // version chain against it; writes ignore it (they act on
    // the latest state under the key lock, 01 section 5.3).
    std::uint64_t snapshot = 0;

    // One entry per Put/Delete that modified a page, in operation
    // order. What rollback must do with the entry is fixed by
    // `kind` — the version-level inverse of the forward operation
    // (design-mvcc/01 sections 4.3 rule 2 and 5.3):
    //
    //   kInsertVersion — the operation inserted a new version
    //     cell (creator = this transaction). Undo removes that
    //     cell, exposing the previous head again. `before` is
    //     unused (nullopt).
    //   kOverwriteOwn — the operation rewrote this transaction's
    //     own live version in place. Undo rewrites the cell's
    //     value back to `before` (the representation the cell
    //     held).
    //   kDeleteMark — the operation set the head version's
    //     deleter field to this transaction. Undo clears the
    //     mark. `before` holds the marked version's value
    //     representation, informational only.
    //   kConvertValue — the operation converted ANOTHER
    //     transaction's head version from its inline value
    //     representation to a chained one (design-mvcc/06
    //     section 3.4's conversion, the side effect of inserting
    //     a newer version over an inline head). Undo rewrites
    //     the cell named by `target_creator` back to `before`
    //     (its inline representation). The entry is pushed
    //     BEFORE the kInsertVersion entry of the same Put, so
    //     reverse-order undo removes the new version first and
    //     converts back second — the order 06 section 5.4
    //     prescribes.
    //
    // `before` is a value REPRESENTATION (design-mvcc/06
    // section 3.1: stored bytes plus chain head), not just
    // bytes: undoing an overwrite or a conversion must restore
    // the cell's chain head too, and the chain it names must
    // still exist at undo time — which is why the chains an
    // operation detaches are freed only at commit / after the
    // abort's undo completes (see detached_chains below).
    //
    // Entries are processed in reverse order, so when an entry's
    // undo runs, every later operation on the same key has
    // already been undone and the chain head is exactly the cell
    // the entry's operation left behind. The undo itself is
    // applied through the tree with CLR logging (the WAL-side
    // mechanism of 03 section 2.6 / 04 section 6.2): the CLR
    // that compensates the entry's data update carries
    // undoNextLSN = first_lsn. `split` records whether the
    // forward operation performed a split (a nested top action
    // the abort procedure closes with a dummy CLR): the tree's
    // sink knows at write time — it is told structural changes
    // and page creations separately — so the fact is recorded
    // here rather than re-derived later by walking the chain
    // back.
    struct WriteEntry {
        enum class Kind {
            kInsertVersion,
            kOverwriteOwn,
            kDeleteMark,
            kConvertValue,
        };
        Kind kind = Kind::kInsertVersion;
        std::string key;
        std::optional<ValueData> before;
        TxId target_creator = 0;  // kConvertValue: the converted cell
        Lsn first_lsn = 0;  // chain head before the operation
        Lsn last_lsn = 0;   // the operation's last forward record
        bool split = false;  // the operation split a page
    };
    std::vector<WriteEntry> write_set;

    // The number of Update WAL records this transaction has
    // appended (design-mvcc/02 section 5.1, victim criterion 1:
    // "fewest Update records written"). Counted at the append
    // site in tx.cpp's CaptureSink — NOT derived from the
    // write set, which counts operations, not records: one
    // operation can append several Update records (a split
    // touches several pages), a conversion-plus-insert Put is
    // two write-set entries, and a delete mark is an entry
    // whose record count depends on the pages it touched.
    // Atomic: the lock manager's victim selection reads it
    // through DbInner's provider from another thread while the
    // owning thread appends.
    std::atomic<std::uint64_t> update_record_count{0};

    // Overflow chains this transaction created (design-mvcc/06
    // sections 5.3 and 5.4): the heads of the key chains, value
    // chains and conversion chains its operations wrote, in
    // creation order. On abort they are released after the undo
    // completes (the undo may still read them — a conversion's
    // undo restores the inline representation, after which the
    // conversion chain is unreferenced) — released, not freed:
    // DbInner's deferred-free rule (06 section 5.3) frees each
    // one only once every transaction that was active at the
    // abort has ended, because a reader may hold a conversion
    // chain's address under no latch. On commit they stay: the
    // committed cells reference them.
    std::vector<PageId> created_chains;
    // Overflow chains this transaction's operations detached
    // from their cells (the superseded value chain of an
    // in-place overwrite). They are freed at commit (after
    // publication) or after an abort's undo completes — never
    // earlier: until then, a rollback may still restore the
    // representation that references them.
    std::vector<PageId> detached_chains;

    // The keys for which this transaction inserted a version
    // cell, in operation order (design-mvcc/01 section 4.2): the
    // created-version list exists so commit/abort bookkeeping
    // and vacuum can find the transaction's versions without
    // scanning pages. (The write set above is the rollback
    // mechanism; this list is the census.)
    std::vector<std::string> created_versions;

    // Keys this transaction holds locks on, in acquisition order,
    // each at most once (re-requests do not duplicate the entry).
    // Release-all iterates this list (06 section 2.4).
    std::vector<std::string> lock_keys;

    // LSN of this transaction's most recent WAL record (0 = none
    // yet): the prev-LSN chain head for the next record the
    // transaction appends (Update, CLR, Commit, Abort, End).
    Lsn last_lsn = 0;

    // ---- Staged write set and memory accounting
    // (design-mvcc/07) ----------------------------------------
    // One entry per Put/Delete, in operation order (07 section
    // 4). This is the STAGING record of the operation — where
    // its key and payload live until they are applied — distinct
    // from `write_set` above, which is the rollback record of
    // the operations that DID apply (their version-level
    // inverses). A memory-staged entry is applied during the
    // Put/Delete call and then releases its value charge (its
    // bytes now live in pages and the WAL, which are not
    // charged); a spill-staged entry is NOT applied during the
    // call — it applies at commit, in operation order — and once
    // a key has an unapplied entry, every later entry for that
    // key defers too (07 sections 4 and 5.3, the contagion
    // rule). Own reads resolve through the latest entry (07
    // section 7.2).
    struct StagedWrite {
        enum class Kind { kPut, kDelete };
        Kind kind = Kind::kPut;
        // The retained key: `key` holds it when memory-resident;
        // `key_ref` names its spill record when spilled (the
        // entry then keeps no second copy — 07 invariant 2).
        std::string key;
        std::optional<SpillReference> key_ref;
        // For a Put, the payload: `value` when memory-resident,
        // `value_ref` when spilled. Resident whole or spilled
        // whole, never split (07 invariant 3). Cleared when the
        // entry applies (the bytes then live in pages/WAL).
        std::vector<std::byte> value;
        std::optional<SpillReference> value_ref;
        // The third payload home (design-mvcc/08 section 2.4):
        // chain-resident. A stream_put whose finish() deferred
        // behind an earlier unapplied entry leaves its value in
        // the overflow chain the stream already wrote; the entry
        // names that chain (head + total length) instead of
        // staged bytes or a spill reference. Mutually exclusive
        // with `value` / `value_ref` as the payload's home. The
        // chain is in the transaction's created_chains (the
        // stream registered it at its first page), so an abort
        // before commit frees it by the ordinary rule, and
        // commit-time application installs the cell naming it
        // directly — no re-read, no second chain. Cleared when
        // the entry applies, like the other homes.
        std::optional<PageId> value_chain_head;
        std::uint64_t value_chain_length = 0;  // with value_chain_head
        // FNV-1a hash of the key bytes: the overlay index's
        // bucket key. The index stores no key bytes itself, so a
        // spilled key is retained exactly once (in its file).
        std::uint64_t key_hash = 0;
        bool applied = false;  // the tree has seen this entry
        // Application is deferred to commit: the entry is
        // spill-staged, or an earlier entry for the same key is
        // unapplied and the contagion rule (07 section 4)
        // defers this one too.
        bool deferred = false;
        // RAII charges (07 section 3.2): the entry's descriptor
        // (a fixed bookkeeping amount), its resident key bytes,
        // and its resident value bytes. Releasing happens by
        // reset()/destruction — value_charge is reset when the
        // entry applies, the rest when the staged set is cleared
        // at the terminal transition.
        MemoryCharge descriptor_charge;
        MemoryCharge key_charge;
        MemoryCharge value_charge;
    };
    std::vector<StagedWrite> staged_writes;
    // The overlay index of 07 section 7.2: key hash -> the
    // staged_writes indices with that hash, in operation order.
    // The latest entry for a key is the last index in its bucket
    // whose key actually equals the query (hash collisions are
    // verified by comparison, against the staged copy or the
    // spill record). Reads never walk a key's earlier entries.
    std::unordered_map<std::uint64_t, std::vector<std::size_t>>
        staged_index;
    // This transaction's spill file, created lazily at its first
    // spill (07 section 6.1). Unlinked at the terminal
    // transition; a commit that fails midway leaves it for the
    // open-time cleanup (07 section 7.3).
    std::optional<SpillFile> spill_file;
    // The fixed per-transaction bookkeeping charge (07 section
    // 2): taken at Begin, released at the terminal transition
    // (or by destruction for a transaction that never began
    // cleanly).
    MemoryCharge bookkeeping_charge;

    // ---- The one-stream slot (design-mvcc/08 section 1.2)
    // --------------------------------------------------------
    // At most one stream is open on a transaction at any
    // moment — any kind, any key. The slot records the open
    // stream's kind and what the transaction layer's own checks
    // need without the stream object: a put stream's key (the
    // same-key exclusion for put/delete_) and a scan stream's
    // range bounds (the in-range write refusal of 08 section
    // 5.1). `owner` points at the stream's state object (a
    // PutStreamState / GetStreamState / ScanStreamState of
    // core/stream_state.hpp): the terminal transitions use it
    // to discard the stream (abort, rollback) or close it
    // (commit with a read stream open) without the stream
    // object's cooperation. Claimed only when an open succeeds;
    // released by finish()/close()/destruction, or by the
    // discard at the terminal transition.
    struct StreamSlot {
        enum class Kind { kNone, kPut, kGet, kScan };
        Kind kind = Kind::kNone;
        std::string key;         // kPut: the stream's key
        std::string scan_start;  // kScan: the bounds as given
        std::string scan_end;    // (empty = unbounded, as in scan_range)
        void* owner = nullptr;   // the stream state object
    };
    StreamSlot stream_slot;
};
```

公開ハンドル `Tx` の背後にあるトランザクションごとの内部状態で、`std::unique_ptr` で所有されアドレスが安定しているため、`DbInner` の生存中トランザクション登録簿がこれを指します。重要なフィールドは次のとおりです。

- `phase` — `Phase::kActive` / `kCommitted` / `kAborted` の 3 状態。終端遷移は一度だけ走らなければならず、それを保証するのが `abort_claimed` と `terminal_done` の 2 つの atomic フラグです(シャットダウン時の競合については「エッジケースと不変条件」を参照)。
- `snapshot` — MVCC スナップショット列 S(T)。`Db::begin` 時点のコミット列で、トランザクションの生存期間中固定されます。読み取りはこれに対してバージョン列を解決し、書き込みはこれを無視します。
- `write_set` — ページを変更した Put / Delete ごとの `WriteEntry` の列(操作順)。ロールバック機構そのもので、`staged_writes`(段階記録)とは別物です。
- `created_chains` / `detached_chains` — このトランザクションが作ったオーバーフローチェーンと、セルから切り離したチェーンの頭 PageId 列。解放のタイミングが不変条件になります(「エッジケースと不変条件」を参照)。
- `created_versions` — バージョンセルを挿入したキーの一覧(国勢調査用)。`write_set` がロールバック用なのに対し、こちらはコミット/アボートの簿記とバキュームがトランザクションのバージョンを探すためのものです。
- `lock_keys` — 取得順のロック対象キー列(重複なし)。解放はこの列を全件走査します。
- `last_lsn` — このトランザクションの直近の WAL レコードの LSN。次に追記するレコードの prev LSN 連鎖の頭です(0 = まだなし)。
- `staged_writes` / `staged_index` — 段階書き込み集合とそのオーバーレイ索引(キーハッシュ → エントリ番号列)。
- `spill_file` — 初回スピル時に遅延生成されるスピルファイル。終端遷移で unlink されます。
- `stream_slot` — 同時オープン可能なストリームが最大 1 本であることを表すスロット。

#### `TxState::WriteEntry`(`src/core/tx_state.hpp:TxState::WriteEntry`)

```cpp
    struct WriteEntry {
        enum class Kind {
            kInsertVersion,
            kOverwriteOwn,
            kDeleteMark,
            kConvertValue,
        };
        Kind kind = Kind::kInsertVersion;
        std::string key;
        std::optional<ValueData> before;
        TxId target_creator = 0;  // kConvertValue: the converted cell
        Lsn first_lsn = 0;  // chain head before the operation
        Lsn last_lsn = 0;   // the operation's last forward record
        bool split = false;  // the operation split a page
    };
```

`write_set` の 1 エントリで、ロールバック時に何をすべきかは `kind` で決まります。`kInsertVersion`(新しいバージョンセルを挿入した。undo はセルを取り除く)、`kOverwriteOwn`(自トランザクションの生きたバージョンをインプレースで書き換えた。undo は `before` に戻す)、`kDeleteMark`(先頭バージョンの deleter を自トランザクションに設定した。undo はマークを消す)、`kConvertValue`(他トランザクションの先頭バージョンをインライン表現からチェーン表現へ変換した。undo は `target_creator` のセルを `before` に戻す)の 4 種です。`before` はバイト列ではなく値の「表現」(格納バイト + チェーン頭)である点が重要です。エントリは逆順に処理されるため、あるエントリの undo が走る時点では同じキーへの後続操作はすべて undo 済みで、チェーン先頭はそのエントリの操作が残したセルちょうどそのものになっています。`split` は前方操作がページ分割を行ったかどうかを記録し、アボート手続きはこれをダミー CLR で閉じます。

### `KeyDescriptor`(`src/storage/page.hpp:KeyDescriptor`)

```cpp
struct KeyDescriptor {
    std::span<const std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool complete() const { return chain_head == 0; }
};
```

セルやページヘッダーに物理的に格納されたキー記述子です。`stored` が格納バイト、`total_length` がそれが表すバイト列全体の長さ、`chain_head` が残りを保持するオーバーフローチェーン(格納バイトが全体なら 0)です。`total_length` が 0 の場合は「文字列なし」(最左の疑似セル、ハイキーを持たないページ)を表し、実在するキーやセパレータが空になることはありません。表現は文字列と閾値の純粋関数で、チェーン頭が 0 でなければ格納長は `kKeyPrefixBytes`(64)になります。

### `ValueData`(`src/storage/page.hpp:ValueData`)

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

バージョンの値表現の所有形式です。`stored` はセルに格納されたバイト(チェーン頭が 0 なら値全体、そうでなければ空)、`total_length` は値全体の長さ、`chain_head` は値オーバーフローチェーンの頭(値がセル内にある場合のみ 0)です。`WriteEntry.before` が保持するのはこの表現であり、undo はバイトだけでなくチェーン頭も復元しなければなりません。

### `TreePage::LeafCell`(`src/storage/page.hpp:TreePage::LeafCell`)

```cpp
    struct LeafCell {
        std::uint64_t key_length = 0;
        PageId key_chain_head = 0;
        std::uint64_t value_length = 0;
        PageId value_chain_head = 0;
        TxId creator = 0;
        TxId deleter = 0;
        // The newest spill batch of this key's version group
        // (design-mvcc/01 section 3.4); meaningful only on the
        // group's oldest cell, 0 elsewhere.
        PageId version_chain_head = 0;
        std::span<const std::byte> key;
        std::span<const std::byte> value;
    };
```

リーフセルをデコードした姿です。固定部は 8 バイトフィールド 7 つ = `kLeafCellOverhead`(56 バイト)で、キーの総長、キーチェーン頭、値の総長、値チェーン頭、creator TxId、deleter TxId、バージョンチェーン頭を持ちます。`version_chain_head` はそのキーのバージョングループの最古セルの上でのみ意味を持ち(そのキーの最新スピルバッチを指す)、他のセルでは 0 です。`key` / `value` はセル内に格納されたバイトであり、対応するチェーン頭が 0 の場合に限り全体を表します。

### `LogRecordType`(`src/wal/log_record.hpp:LogRecordType`)

```cpp
enum class LogRecordType : std::uint8_t {
    kUpdate = 1,          // one page changed, as byte spans (03 section 2.3)
    kCommit = 2,          // empty body
    kAbort = 3,           // empty body
    kEnd = 4,             // empty body; commit/abort fully processed
    kCLR = 5,             // undo compensation (03 section 2.4)
    kPageImage = 6,       // full-page pre-image / first publication (03 section 3)
    kBeginCheckpoint = 7, // empty body
    kEndCheckpoint = 8,   // ATT/DPT snapshot + redo point (03 section 4.2)
    kFsmSnapshot = 9,     // one chunk of the free-space-map snapshot (03 section 2.6)
    kPageRewrite = 10,    // full-page post-image, system operation (03 section 2.6)
};
```

ARIES レコード集合の種別です。値がそのままオンディスク符号化になります。`kUpdate`(1)はバイトスパンによる 1 ページの変更、`kCLR`(5)は undo の補償レコード、`kPageImage`(6)は完全ページの事前イメージ/初回公開、`kPageRewrite`(10)はシステム操作による完全ページの事後イメージ、`kBeginCheckpoint`(7) / `kEndCheckpoint`(8)はチェックポイント境界、`kFsmSnapshot`(9)は空き容量マップのスナップショットの 1 チャンクです。

### `LogRecord`(`src/wal/log_record.hpp:LogRecord`)

```cpp
struct LogRecord {
    LogRecordType type = LogRecordType::kUpdate;
    TxId tx_id = 0;    // 0 for checkpoint and system records
    Lsn prev_lsn = 0;  // 0 = first record of the transaction

    // Update and CLR bodies: the page changed and the byte spans
    // changed within it, in ascending offset order, never
    // overlapping. An Update carries at least one span; a CLR may
    // carry none (the dummy CLR that closes a nested top action,
    // 03 section 2.6).
    PageId page_id = 0;
    std::vector<LogSpan> spans;
    // CLR only: the LSN undo must process next for this
    // transaction (the undone record's prev LSN); 0 = nothing
    // left to undo.
    Lsn undo_next_lsn = 0;

    // PageImage and PageRewrite bodies: the complete page,
    // exactly as it would be written to the DB file (page_id
    // above names it). PageImage is the pre-modification (or
    // as-published) image; PageRewrite is vacuum's post-image.
    PageImage page_image{};

    // EndCheckpoint body (03 section 4.2).
    Lsn begin_checkpoint_lsn = 0;  // LSN of the BeginCheckpoint
    Lsn redo_start_lsn = 0;        // min recLSN over the DPT
    PageId root_page_id = 0;       // tree root at snapshot time
    std::uint64_t page_count = 0;  // page-ID high-water mark
    std::vector<AttEntry> att;
    std::vector<DptEntry> dpt;

    // FsmSnapshot body (03 section 2.6): one chunk of the
    // snapshot. The chunks of one snapshot are consecutive in
    // the log; chunk_index counts from 0, chunk_count is the
    // total, and the last chunk has final_chunk set. The entries
    // cover the contiguous PageID range starting at
    // fsm_first_page_id.
    std::uint32_t chunk_index = 0;
    std::uint32_t chunk_count = 0;
    bool final_chunk = false;
    PageId fsm_first_page_id = 0;
    std::vector<FsmSnapshotEntry> fsm_entries;
};
```

1 件の WAL レコードのメモリ内表現です。レコードは自己記述的なバイト列で、総長・種別・トランザクション ID・prev LSN(同一トランザクションの前レコード、初回は 0)・種別ごとの本体・末尾の CRC-32C からなります。レコード自身の LSN はレコード内に格納されず、論理ログストリーム中のバイトオフセットそのものです。すべての整数はリトルエンディアンで、ホストのレイアウトに依存しません。本体は種別ごとに使い分けられ、`spans` は Update / CLR、`page_image` は PageImage / PageRewrite、`att` / `dpt` は EndCheckpoint、`fsm_entries` は FsmSnapshot のフィールドです。

### `LogSpan`(`src/wal/log_record.hpp:LogSpan`)

```cpp
struct LogSpan {
    std::uint16_t offset = 0;  // byte offset within the 4 KiB page
    std::vector<std::byte> before;
    std::vector<std::byte> after;
    bool operator==(const LogSpan&) const = default;
};
```

ページ内で変更された連続バイト範囲 1 つです。`before` が変更前、`after` が変更後の内容で、両者の長さは異なってよい(挿入は範囲を広げ、削除は狭めます)。redo は after イメージをスパン順に書き、undo は before イメージを逆順に書きます。1 レコード内のスパンはオフセット昇順で互いに重なりません。

### `AttEntry` / `DptEntry`(`src/wal/log_record.hpp:AttEntry`、`src/wal/log_record.hpp:DptEntry`)

```cpp
struct AttEntry {
    TxId tx_id = 0;
    AttStatus status = AttStatus::kRunning;
    Lsn first_lsn = 0;
    Lsn last_lsn = 0;
    bool operator==(const AttEntry&) const = default;
};
```

```cpp
struct DptEntry {
    PageId page_id = 0;
    Lsn rec_lsn = 0;
    bool operator==(const DptEntry&) const = default;
};
```

`AttEntry` は EndCheckpoint レコード内のアクティブトランザクションテーブル(ATT)の 1 エントリで、状態(`AttStatus::kRunning` / `kCommitting` / `kAborting`、値がオンディスク符号化)と、undo が辿りうる LSN 区間(`first_lsn` は切り捨て境界の算出に必要、`last_lsn` は undo の開始点)を持ちます。`DptEntry` はダーティページテーブル(DPT)の 1 エントリで、`rec_lsn` は「そのページへの影響がディスク上にないかもしれない最古のレコード」を指します。

### `FsmSnapshotEntry`(`src/wal/log_record.hpp:FsmSnapshotEntry`)

```cpp
struct FsmSnapshotEntry {
    std::uint16_t free_bytes = 0;
    std::uint16_t garbage_bytes = 0;
    std::uint8_t kind = 0;
    std::uint8_t state = 0;
    bool operator==(const FsmSnapshotEntry&) const = default;
};
```

FsmSnapshot チャンク内の空き容量マップエントリ 1 件で、直列化形式は 1 ページあたり 6 バイト(`kFsmSnapshotEntrySize`)です。`kind` / `state` の値の意味は FSM 側が所有し、このコーデックはバイトとして運ぶだけです。

## 内部構造

### トランザクション用語(`src/core/tx_state.hpp`)

| 用語 | 意味 | 出典 |
|---|---|---|
| S(T) / スナップショット | `Db::begin` 時点のコミット列。そのトランザクションの読み取りはすべてこれに対してバージョン列を解決する | `src/core/tx_state.hpp:TxState` の `snapshot` |
| バージョン列(version chain) | 1 つのキーに対するバージョンセルの連なり。先頭が最新で、古いバージョンはリーフ内セグメントとスピルバッチに続く | `src/storage/page.hpp:TreePage::LeafCell` の `version_chain_head` |
| creator / deleter | バージョンセルを作ったトランザクション ID と、削除マークを付けたトランザクション ID。deleter が 0 でないセルは削除済みとして扱う対象 | `src/storage/page.hpp:TreePage::LeafCell` |
| 書き込み集合(write set) | ページを変更した操作のロールバック記録。エントリの `kind` がバージョン単位の逆操作を固定する | `src/core/tx_state.hpp:TxState::WriteEntry` |
| 段階書き込み集合(staged write set) | 操作の「置き場」の記録。キーとペイロードが適用まで滞在する場所で、メモリ常駐・スピル・チェーン常駐の 3 つの家がある | `src/core/tx_state.hpp:TxState::StagedWrite` |
| 伝染規則(contagion rule) | あるキーに未適用エントリが 1 つでもあると、そのキーへの後続エントリはすべてコミット時適用に繰り延べられる規則 | `src/core/tx_state.hpp:TxState::StagedWrite` の `deferred` |
| オーバーレイ索引 | キーハッシュから段階エントリ番号列への索引。自トランザクションの読み取りは、キーの最新エントリだけを参照して解決する | `src/core/tx_state.hpp:TxState` の `staged_index` |
| 終端遷移(terminal transition) | コミットまたはアボートへの一回限りの遷移。`abort_claimed` を最初に主張した呼び出し元だけが手続きを実行し、後続の呼び出し元は `terminal_done` を待って戻る | `src/core/tx_state.hpp:TxState` |
| 遅延解放(deferred free) | アボートで作られたチェーンは即座に解放せず、そのアボート時点で活動中だった全トランザクションが終了してから解放する規則。ラッチなしでチェーンアドレスを保持する読み手がいるため | `src/core/tx_state.hpp:TxState` の `created_chains` |
| prev LSN 連鎖 | トランザクションが追記する各レコードが、直前の自レコードの LSN を指す連鎖。`TxState.last_lsn` がその頭 | `src/core/tx_state.hpp:TxState` の `last_lsn`、`src/wal/log_record.hpp:LogRecord` の `prev_lsn` |
| ストリームスロット | トランザクションあたり同時オープンはあらゆる種類・キーを通じて最大 1 本という制約の実装。put ストリームのキーとスキャンストリームの範囲を保持する | `src/core/tx_state.hpp:TxState::StreamSlot` |

### ページと形式の用語(`src/storage/page.hpp`)

| 用語 | 意味 | 出典 |
|---|---|---|
| ページ | 固定長 `kPageSize` = 4096 バイトの格納単位。ページ 0 と 1 はメタページの複製で、ツリーページは 2 以降 | `src/storage/page.hpp:TreePage` |
| PageImage | 1 ページ分のバイト列そのものを表す型(`std::array<std::byte, kPageSize>`) | `src/storage/page.hpp:PageImage` |
| スロット | セルへの 2 バイト(`kSlotSize`)オフセットの配列エントリ。セルはスロット順 = キー順に並ぶ | `src/storage/page.hpp:TreePage` |
| ホール(hole) | セル削除で生じる、圧縮(compaction)まで再利用されない空き領域。`free_space()` には含まれない | `src/storage/page.hpp:TreePage::free_space` |
| リーフセル | キー/値のバージョンを保持するセル。固定部 56 バイト + 格納バイト | `src/storage/page.hpp:TreePage::LeafCell` |
| 内部セル | セパレータと子 PageId のセル。固定部は `kInternalCellOverhead` = 24 バイト。スロット 0 は総長 0 の疑似セルで最左の子だけを持つ | `src/storage/page.hpp:TreePage::InternalCell` |
| ハイキー(high key) | ページが担当するキー範囲の上限。総長 0 は「ハイキーなし」= そのレベルの最右ノードを表す。格納接頭辞はヘッダー内オフセット 64 に置かれる | `src/storage/page.hpp:TreePage::high_key_descriptor` |
| 右リンク(right link) | 同レベルの右隣ページへのリンク。`kNoPage` = 0 が「なし」 | `src/storage/page.hpp:TreePage::right_link` |
| インライン化 | キーは `kKeyInlineMax` = 1024 バイト以下ならセル内に全体を格納し、超えれば先頭 `kKeyPrefixBytes` = 64 バイトだけを残して残りをキーチェーンへ送る。値は `kValueInlineMax` = 1024 バイト以下でのみセル内に格納され、しかもそのキーの最新バージョンに限る | `src/storage/page.hpp` の定数群 |
| オーバーフローページ | ページ種別 3、ヘッダー 64 バイト + ペイロード `kOverflowPayloadSize` = 4032 バイト。作成時に最終内容で書かれ、以後変更されない(write-once) | `src/storage/page.hpp:OverflowPage` |
| チェーン種別(chain kind) | オーバーフローチェーンの系譜。値 = 1(`kChainKindValue`)、キー = 2(`kChainKindKey`)、バージョンバッチ = 3(`kChainKindVersion`) | `src/storage/page.hpp` の定数群 |
| スピルバッチ | バージョン列の古いバージョンを 1 つのバイト列(新しい順)としてオーバーフローチェーンへ退避したもの。バッチ先頭ページのヘッダー オフセット 32 に前バッチ頭を持つ | `src/storage/page.hpp` の `kChainKindVersion` のコメント |
| バージョンスピル予算 | リーフ内セグメントの配置方針。高水位 `kVersionSpillHighBytes` = 1536 バイトを超える操作は最古バージョン群を 1 バッチへ退避し、低水位 `kVersionSpillLowBytes` = 768 バイト以下まで下げる。形式ではなく方針なので、異なる予算で書かれたデータベースも正しく読める | `src/storage/page.hpp` の定数群 |
| ページ LSN | ページイメージ内オフセット 8 のフィールド(両形式共通)。そのページに影響した最新レコードの LSN | `src/storage/page.hpp:TreePage::page_lsn` |
| シール(seal) | チェックサムフィールドを 0 としてページ全体のチェックサムを計算し、書き込むこと。書き戻し時にバッファプールが行う | `src/storage/page.hpp:TreePage::seal_checksum` |
| ストリーム済みフラグ(streamed) | オーバーフローページのフラグ ビット 1。そのページの総長フィールドが文字列全体ではなく「このページまでの累積長」を保持することを示す | `src/storage/page.hpp:OverflowPage::streamed` |

### WAL 用語(`src/wal/log_record.hpp`)

| 用語 | 意味 | 出典 |
|---|---|---|
| LSN | ログシーケンス番号。論理ログストリーム中のバイトオフセットであり、レコード内には格納されない | `src/wal/log_record.hpp` のファイル冒頭コメント |
| prev LSN | 同一トランザクションの前レコードの LSN(初回レコードでは 0) | `src/wal/log_record.hpp:LogRecord` の `prev_lsn` |
| スパン(span) | Update / CLR レコードが運ぶ、ページ内の連続変更範囲(before/after イメージの組) | `src/wal/log_record.hpp:LogSpan` |
| CLR | 補償ログレコード(種別 5)。undo が前方変更を取り消した事実を記録し、`undo_next_lsn` が次に処理すべき LSN を指す。スパンを 1 つも持たない CLR はダミー CLR で、ネストしたトップアクションを閉じる | `src/wal/log_record.hpp:LogRecord` の `undo_next_lsn` |
| PageImage レコード | 完全ページの事前イメージ(または公開時のイメージ)を運ぶレコード(種別 6) | `src/wal/log_record.hpp:LogRecordType` |
| PageRewrite レコード | システム操作(バキューム)による完全ページの事後イメージを運ぶレコード(種別 10) | `src/wal/log_record.hpp:LogRecordType` |
| ATT | アクティブトランザクションテーブル。EndCheckpoint レコードが運ぶ、チェックポイント時点の活動中トランザクションのスナップショット | `src/wal/log_record.hpp:AttEntry` |
| DPT | ダーティページテーブル。EndCheckpoint レコードが運ぶ、ページごとの recLSN のスナップショット | `src/wal/log_record.hpp:DptEntry` |
| recLSN | そのページへの影響がディスク上にないかもしれない最古レコードの LSN。EndCheckpoint の `redo_start_lsn` は DPT 全体の recLSN の最小値 | `src/wal/log_record.hpp:LogRecord` の `redo_start_lsn` |
| FsmSnapshot | 空き容量マップ全体のスナップショット。PageID 範囲でチャンク分割され、1 つのスナップショットのチャンクはログ内で連続する。最後のチャンクに `final_chunk` が立つ | `src/wal/log_record.hpp:LogRecord` の FsmSnapshot 本体フィールド |
| torn tail(破れた末尾) | デコード時の構造的欠陥(短いスパン、不可能な長さ、CRC 不一致、未知の種別など)はすべて `Error::Corrupt` となり、リカバリのスキャナはこれをログ末尾の破損として扱う | `src/wal/log_record.hpp:decode_log_record` |

## エッジケースと不変条件

- 終端遷移の二重実行防止:`abort_transaction` は同じ `TxState` に対して 2 スレッドから同時に入りうる(中断されたロック待ちから巻き戻る所有者スレッドと、`DbInner` のシャットダウン/クローズ時のアボートパス)。手続きは書き込み集合などの共有状態を変更するため、`abort_claimed` を主張した最初の呼び出し元だけが実行し、後続は `terminal_done` を待って戻ります。
- チェーン解放の順序:操作が切り離したチェーンは、コミット(公開後)またはアボートの undo 完了後まで解放されません。それまではロールバックがそのチェーンを指す表現を復元する可能性があるためです。アボートで作られたチェーンはさらに遅延解放の対象になります。
- 変換エントリの順序:`kConvertValue` エントリは、同じ Put の `kInsertVersion` エントリより前に積まれます。逆順 undo により新しいバージョンが先に取り除かれ、変換の巻き戻しが後に来る順序が保証されます。
- Delete はマークのみ:削除は deleter フィールドへの設定だけで、セルのバイトは動きません。undo もマーク解除のみです(`src/storage/page.hpp:TreePage::set_leaf_deleter`)。同様にバージョンチェーン頭の書き換えもインプレースで、他のバイトを乱しません(`src/storage/page.hpp:TreePage::set_leaf_version_chain_head`)。
- オーバーフローページの write-once 性:公開後の変更は禁止です。例外は 2 つだけで、バージョンチェーン先頭ページの前バッチ頭(ログ記録される PageRewrite として書き換える)と、ストリーム中チェーンの次ポインタ(公開直前に 1 回だけ書く)です。
- レコードサイズの規律:固定部は `kLogRecordHeaderSize` = 21 バイト、最小レコード長は `kLogRecordMinSize` = 25 バイトで、Commit / Abort / End / BeginCheckpoint はちょうどこの長さです。Update / CLR は生産側の規律として `kMaxUpdateRecordSize` = 9 KiB 以下に収めますが、コーデック自体は上限を課しません(EndCheckpoint と FsmSnapshot は正当にこれより大きくなります)。ただし全レコードは 1 つの WAL セグメントに収まらなければなりません。
- ページに収まる値の上限:リーフが保持できる最大の値は `kAbsoluteMaxValueSize` = 4096 − 64 − 2 − 56 − 1 = 3973 バイトです(ハイキーのない最右リーフに 1 バイトキーが 1 件だけある場合)。
- `update_record_count` の数え方:書き込み集合のエントリ数ではなく、実際に追記した Update レコード数です。1 操作が複数レコードを追記しうる(分割は複数ページに触れる)ため、捕捉側(`tx.cpp` の CaptureSink)で数えます。ロックマネージャの犠牲者選択基準 1 がこの値を別スレッドから読むため atomic です。

Sources:

- `src/core/tx_state.hpp`
- `src/storage/page.hpp`
- `src/wal/log_record.hpp`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
