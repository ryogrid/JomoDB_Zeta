# 並行性モデルと不変条件

<details>
<summary>関連ソースファイル</summary>

- [`src/core/db_inner.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/db_inner.hpp)
- [`src/core/tx_state.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/tx_state.hpp)
- [`src/scheduler/scheduler.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/scheduler/scheduler.hpp)
- [`src/storage/buffer_pool.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/storage/buffer_pool.hpp)
- [`src/tx/lock_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/tx/lock_manager.hpp)

</details>

このページは、JomoDB-Z の並行性がどの部品にどの粒度で分割されているかを横断的に説明します。中心は `src/core/db_inner.hpp:DbInner` で、MVCC のステータステーブルとスナップショット採番、ライブトランザクション登録簿、操作エポックとページ隔離、遅延チェーン解放、ルートラッチ、チェックポイント直列化を一手に保持します。その周囲に、キー単位の厳密 2 相ロックとデッドロック検出を行う `src/tx/lock_manager.hpp:LockManager`、フレームごとの共有/排他ラッチを持つ `src/storage/buffer_pool.hpp:BufferPool`、単一バックグラウンドスレッドで保守タスクを直列実行する `src/scheduler/scheduler.hpp:Scheduler`、そしてトランザクションごとの状態と終端遷移の単一実行保証を持つ `src/core/tx_state.hpp:TxState` が配置されます。全体像は [2 コア:公開APIとトランザクション実行](2-Core.md)、[5 トランザクション基盤](5-Transaction-Infrastructure.md)、[8 スケジューラと保守](8-Scheduler-and-Maintenance.md) とあわせて読んでください。

## 責務

- **スナップショットとコミット順序の直列化**: `DbInner::begin_snapshot`、`DbInner::publish_committed`、`DbInner::status_of` はすべて `status_mutex_` の下で動き、スナップショット採番とコミット公開の前後関係を一意に決めます(`src/core/db_inner.hpp:DbInner`)。
- **キー単位の厳密 2PL**: `LockManager::acquire` はキーごとに FIFO で待機するロックを提供し、保持したロックは終端遷移時の `LockManager::release_all` まで解放されません(`src/tx/lock_manager.hpp:LockManager`)。
- **デッドロックの検出と犠牲者選択**: 待機直前の対象限定チェックと、`Scheduler` から定期的に呼ばれる `LockManager::detect_deadlocks` の全走査スイープの 2 経路で循環を解消します。
- **ページラッチとピン**: `BufferPool::fetch` が返す `PageGuard` がフレームごとの `std::shared_mutex` ラッチとピンを RAII で保持し、プール全体の書誌情報はプールミューテックスで守ります(`src/storage/buffer_pool.hpp:PageGuard`)。
- **終端遷移の単一実行**: `TxState::abort_claimed` と `TxState::terminal_done` により、アボート手続きは所有者スレッドとシャットダウン側のどちらから入っても 1 回だけ実行されます(`src/core/tx_state.hpp:TxState`)。
- **ページ ID 再利用の安全化**: 操作エポック(`DbInner::OpTicket`)と隔離(quarantine)により、切り離されたリーフの PageId は、その ID を保持しうる操作がすべて終わるまで再割当てされません。
- **保守作業の直列実行**: `Scheduler` はチェックポイント・vacuum・デッドロックスイープを 1 本のスレッドで 1 つずつ実行し、フォアグラウンドとはロック機構経由でのみ競合させます。
- **シャットダウンの秩序**: `DbInner::shutdown` は closing 状態を先に立てて新規トランザクションを締め出し、ロック待機を割り込み、全アクティブトランザクションをアボートしてから最終チェックポイントを取ります。

## 処理フロー

次の図は、書き込みトランザクションがスナップショットを得てキーロックを取り、ページをラッチして更新し、コミットを公開するまでと、並行して走るスケジューラのスイープを示します。

```mermaid
sequenceDiagram
    participant TX as "トランザクション実行 tx.cpp"
    participant DI as "DbInner 状態テーブル"
    participant LM as "LockManager"
    participant BP as "BufferPool"
    participant SC as "Scheduler スレッド"
    TX->>DI: "begin_snapshot(tx) で S(T) を固定"
    TX->>DI: "try_register_tx(state) で登録簿へ登録"
    TX->>LM: "acquire(tx, key, kExclusive)"
    alt "即時付与できない場合"
        LM->>LM: "対象限定デッドロックチェック run_detection(tx)"
        LM-->>TX: "FIFO キューで待機し、付与か犠牲者かタイムアウトを返す"
    else "付与された場合"
        LM-->>TX: "kGranted"
    end
    TX->>BP: "fetch(page_id, kWrite) で PageGuard を取得"
    BP-->>TX: "フレームラッチとピンを保持するガード"
    TX->>DI: "append_log_record(record) で ATT と原子的に対で追加"
    TX->>DI: "Commit レコードの WAL フラッシュ後に publish_committed(tx)"
    DI-->>TX: "新しいコミットシーケンス csn を返す"
    TX->>LM: "release_all(tx, lock_keys) で全ロック解放"
    SC->>LM: "detect_deadlocks() を定期実行"
    SC->>DI: "run_checkpoint() などのタスクを直列実行"
```

ポイントは順序です。キーロックはツリーへ降りる前に取得され、ページラッチを保持したままキーロックを待つことはありません(`src/tx/lock_manager.hpp` の冒頭コメントがこの除外を明記します)。コミットの公開は Commit レコードの WAL フラッシュの後にのみ行われ、公開の瞬間から、その csn 以上のスナップショットが当該トランザクションのバージョンを可視として解決します。

## 主要ファイル

| ファイル | 役割 |
|---|---|
| `src/core/db_inner.hpp:DbInner` | ステータステーブル、登録簿、操作エポック、隔離、遅延チェーン解放、ルートラッチ、チェックポイントミューテックスなど共有状態の所有者 |
| `src/core/db_inner.hpp:TxStatus` | 可視性判定が参照する 1 トランザクション分の答え(active / committed@csn / aborted / unknown) |
| `src/core/tx_state.hpp:TxState` | トランザクションごとの状態。スナップショット、書き込み集合、ロックキー一覧、終端遷移クレーム |
| `src/core/tx_state.hpp:abort_transaction` | アボート手続きの宣言。逆順 undo、CLR ログ記録、結果公開、ロック解放を行う |
| `src/tx/lock_manager.hpp:LockManager` | 64 ストライプのキーロック表、FIFO 待機キュー、待機グラフによるデッドロック検出 |
| `src/storage/buffer_pool.hpp:BufferPool` | フレーム書誌情報とフレームごとのラッチの分離、Clock 追い出し、DPT スナップショット、epoch FPI 記録 |
| `src/storage/buffer_pool.hpp:PageGuard` | ラッチとピンの RAII ハンドル。破棄時にアンラッチ→アンピンの順で解放 |
| `src/scheduler/scheduler.hpp:Scheduler` | 単一バックグラウンドスレッド、タスク登録、バックオフ、WAL 毒性時の停止 |
| `src/scheduler/scheduler.hpp:TaskSpec` | タスク登録 1 件分の仕様(名前、間隔、優先度、ワークロード述語、実行関数) |

## 公開 API / エントリポイント

他のコードから呼ばれる主要な入口です(いずれも `jomodb` 名前空間)。

- `DbInner::begin_snapshot(TxId tx)` — トランザクションを active として登録し、現在のコミットシーケンスをそのスナップショット S(T) として返します。
- `DbInner::publish_committed(TxId tx)` / `DbInner::publish_aborted(TxId tx)` / `DbInner::retire_tx_status(TxId tx)` — コミット公開、アボート公開、結果なしエントリの除去。
- `DbInner::status_of(TxId tx)` — バージョンストアの可視性ウォークがセルごとに呼ぶ短いクリティカルセクション。
- `DbInner::begin_op_ticket()` — ツリーの公開操作が入場時に取る操作チケット。戻り値の `DbInner::OpTicket` の破棄が退出です。
- `DbInner::append_log_record(LogRecord& record)` — ログ追加と ATT 更新を同一ミューテックス下で行う追加口。
- `DbInner::shutdown()` — D17 以降唯一の公開終了操作。冪等で、失敗時はファイルを開いたまま再試行できます。
- `LockManager::acquire(TxId tx, std::string_view key, LockMode mode)` — 待機ありのロック取得。結果は `LockResult` で返ります。
- `LockManager::release_all(TxId tx, const std::vector<std::string>& keys)`、`LockManager::detect_deadlocks()`、`LockManager::interrupt_all_waits()`、`LockManager::wait_for_waits_to_drain()`。
- `BufferPool::fetch(PageId page_id, LatchMode mode)` — ツリーが使う単一の入口。ほかに `new_page`、`load_image`、`flush_all`、`snapshot_dirty_pages`、`flush_pages` があります。
- `Scheduler::register_task(TaskSpec spec)`、`Scheduler::start()`、`Scheduler::stop()`、`Scheduler::run_task_now(std::string_view name)`、`Scheduler::notify()`。

## 主要データ構造

### TxStatus(ステータステーブルの答え)

出典: `src/core/db_inner.hpp:TxStatus`

```cpp
struct TxStatus {
    enum class Kind { kActive, kCommitted, kAborted, kUnknown };
    Kind kind = Kind::kUnknown;
    std::uint64_t commit_sequence = 0;  // valid when kCommitted
};
```

- `kind` が `kUnknown`(エントリなし)は「シーケンス 0 でコミット済み」と読まれます。これは vacuum ホライズンの規則によって健全です。結果が破棄されるのはホライズン未満だけであり、結果を一度も公開しなかったトランザクション(読み取り専用、復旧されたページの作成者)には、解決結果が変わりうるバージョンが存在しないためです。
- `commit_sequence` は `kCommitted` のときだけ有効で、スナップショット S(T) との比較で可視性を決めます。

### TaskSpec(スケジューラのタスク登録)

出典: `src/scheduler/scheduler.hpp:TaskSpec`

```cpp
struct TaskSpec {
    // Unique name: "checkpoint", "vacuum", "deadlock".
    // run_task_now addresses tasks by it.
    std::string name;
    // The configured time interval. 0 disables the time
    // trigger (the task can still run from its workload
    // trigger or run_task_now).
    std::chrono::milliseconds interval{0};
    // Due-order among tasks that are due at one evaluation:
    // lower runs first. The built-ins use vacuum 0, checkpoint
    // 1, deadlock 2 (vacuum before checkpoint, section 6.1).
    int priority = 0;
    // True when the task appends to the WAL (checkpoint,
    // vacuum): such tasks are suspended once the WAL is
    // poisoned (section 6.3). The deadlock sweep is not
    // WAL-dependent.
    bool wal_dependent = false;
```

(末尾の `workload_due` と `run` の 2 つの `std::function` フィールドは省略せずに言えば、ワークロード述語とタスク本体です。同名で再登録すると仕様は差し替わりますが、最終完了時刻やバックオフ梯子などの実行状態は保持されます。)

- 組み込みタスクの優先度は vacuum 0、チェックポイント 1、デッドロック 2 で、vacuum の圧縮済みページをチェックポイントが永続化する順序が固定されます。
- `interval` が 0 のタスクは時刻トリガを持たず、ワークロード述語か `run_task_now` でのみ動きます。

### FrameMeta(バッファプールのフレーム書誌情報)

出典: `src/storage/buffer_pool.hpp:BufferPool::FrameMeta`

```cpp
    struct FrameMeta {
        std::optional<PageId> page_id;  // nullopt when the frame is empty
        std::uint32_t pin_count = 0;
        bool dirty = false;
        // The page's recLSN for the dirty page table (03 section
        // 4.1): the LSN of the first WAL record for this page
        // since it was last known clean. Set by note_page_record
        // on the clean-to-dirty transition; kNoRecLsn while the
        // page is clean or still awaiting its first record.
        Lsn rec_lsn = kNoRecLsn;
        bool ref_bit = false;    // Clock reference bit
        bool loading = false;    // a disk load into this frame is in progress
        bool evicting = false;   // the old page is being written back for reuse
    };
```

- 書誌情報はプールミューテックスの下にあり、ページ画像そのものはフレームごとのラッチの背後にあります。この分離により、プールミューテックスを解放した後でもフレームのラッチを取得できます。
- `rec_lsn` は「クリーンだった時点以降の最初のレコード」の LSN で、クリーン→ダーティ遷移時にのみ設定されます。ダーティのままの後続レコードでは動きません。これがチェックポイントの DPT スナップショットと解析側の recLSN を一致させます。
- センチネル `kNoRecLsn`(= `~Lsn{0}`)は「DPT 情報なし」を表し、そのようなフレームは DPT スナップショットから除外されます。

### LockEntry と Stripe(ロック表の単位)

出典: `src/tx/lock_manager.hpp:LockManager::LockEntry` および `LockManager::Stripe`

```cpp
    struct LockEntry {
        std::vector<std::pair<TxId, LockMode>> holders;
        // FIFO wait queue; upgrades sit at the head (02 1.3).
        // shared_ptr because three parties touch a waiter — the
        // waiting thread, the grant pass, and the detector — and
        // its lifetime must not depend on which acts last (02 1).
        std::deque<std::shared_ptr<Waiter>> waiters;
    };
    struct Stripe {
        std::mutex mutex;
        std::unordered_map<std::string, LockEntry> entries;
    };
```

- ロック表は `kLockStripes` = 64 本のストライプに分割され、ストライプごとに 1 つのミューテックスを持ちます。異なるキーへのロックは、同じストライプに落ちない限りロックマネージャ内部で直列化されません。
- 粒度はキー 1 件のみで、ページ・範囲・テーブルといった粗いモードは存在しません。
- 待機者は `std::shared_ptr` で共有されます。待機スレッド、付与パス、検出器の 3 者が触れるため、寿命が「最後に動いた者」に依存しないようにするためです。

### StreamSlot(トランザクションの単一ストリーム枠)

出典: `src/core/tx_state.hpp:TxState::StreamSlot`

```cpp
    struct StreamSlot {
        enum class Kind { kNone, kPut, kGet, kScan };
        Kind kind = Kind::kNone;
        std::string key;         // kPut: the stream's key
        std::string scan_start;  // kScan: the bounds as given
        std::string scan_end;    // (empty = unbounded, as in scan_range)
        void* owner = nullptr;   // the stream state object
    };
```

- 1 トランザクションに同時に開けるストリームは種類を問わず 1 つだけです。スロットは put ストリームのキー(put/delete_ の同一キー除外用)と scan ストリームの範囲(scan 範囲内書き込みの拒否用)を、ストリームオブジェクトを介さずにトランザクション層が検査できる形で保持します。

### DeferredChainFree(遅延チェーン解放の記録)

出典: `src/core/db_inner.hpp:DbInner::DeferredChainFree`

```cpp
    struct DeferredChainFree {
        PageId head = 0;
        TxId bound = 0;  // every then-existing tx has id < bound
    };
```

- アボート時に解放を記録した時点のトランザクション ID 境界 `bound` を保持し、`bound` 未満のアクティブトランザクションがステータステーブルから消えたときに初めてチェーンを解放します。ラッチなしでチェーンアドレスを保持しているかもしれない読み手が、その時点で存在しなくなるためです。

## 内部構造

**ミューテックスの使い分け。** `DbInner` は共有状態ごとに別のロックを持ちます。`status_mutex_`(ステータステーブルとコミットシーケンス)、`att_mutex_`(ログ追加と ATT)、`registry_mutex_`(ライブトランザクション登録簿)、`allocator_mutex_`(メタページとルート永続化)、`root_latch_`(`std::shared_mutex`、ルート PageId のコピー/交換専用でページ内容は守らない)、`checkpoint_mutex_`(チェックポイント同士の直列化)、`close_mutex_`(終了手続き)、`op_ticket_mutex_` と `quarantine_mutex_`、`deferred_chain_mutex_` です。各クリティカルセクションは短く、ページ作業をロック保持中に行わないことが各所のコメントで繰り返し述べられています。

**スケジューラのロック順序。** `Scheduler` ではタスク本体は `run_mutex_` で直列化され、`mutex_` の下では決して実行されません。本体は任意のコンポーネントロックを取れる必要があり、`run_task_now` の待機者が進捗を観測できるようにするためです。ロック順序は `run_mutex_` → `mutex_` の一方向のみで、逆は禁止されています。

**ロックマネージャの 1 ストライプ原則。** `release_all` も待機グラフ構築(`build_graph`)も、ストライプミューテックスは常に 1 つずつだけ取り、2 つを同時に保持しません。これにより、ロックマネージャ内部のロック順序によるデッドロック自体が排除されます。ドレインカウンタの `drain_mutex_` はロック順序の葉であり、ストライプミューテックス保持中に待たれることはありません。

**epoch FPI とシード規則。** `BufferPool::note_page_fpi` は現チェックポイントエポック内の PageImage 位置をページ単位で記録します。マップはフレームではなくページをキーとするため、書き戻しやフレーム追い出しをまたいでエントリが残ります。`snapshot_dirty_pages` はエントリのあるページをフレームの recLSN ではなくエントリ位置でシードします。フレームの recLSN が通常レコード(span)を指す場合に redo ゲートがエポックの PageImage へ到達できず、torn page を修復できなくなる事態を防ぐためです。エントリはチェックポイント完了時(`prune_epoch_fpi`)、その時点でクリーンなページについてだけ失効します。

**操作エポックの仕組み。** ツリーの公開操作は入場時に単調カウンタからチケットを取り、退場時に返します。vacuum がリーフを切り離すと、その時点のカウンタ値をページの `release_after` として記録し、ページは FSM の Quarantined 状態に入ります。`release_after` 以下のチケットがすべて返却された(= `oldest_active_op_ticket() > release_after`)時点でページは Free へ移ります。再起動後は旧操作が PageId を保持しえないため、スナップショット由来の隔離エントリは `release_after = 0` で種付けされます。

```mermaid
flowchart TD
    A["ツリー操作が begin_op_ticket でチケット取得"] --> B["操作中はチケットを保持"]
    C["vacuum が空リーフを切り離す"] --> D["release_after に現在のカウンタ値を記録し Quarantined へ"]
    B --> E["操作終了でチケット返却"]
    D --> F{"oldest_active_op_ticket が release_after を超えたか"}
    E --> F
    F -->|"はい"| G["release_quarantined_pages が Free へ移す"]
    F -->|"いいえ"| H["隔離のまま再利用不可"]
```

## エッジケースと不変条件

- **終端遷移の競合**: 所有者スレッドのロック待機中断とシャットダウンのアボートパスが同じ `TxState` に対して同時に `abort_transaction` へ入ることがあります。先着が `abort_claimed` を取り、後着は `terminal_done` を待って戻ります。手続きが二重に走ることはありません。
- **アボート結果の公開順序**: `publish_aborted` は undo が完全に走った後にだけ呼ばれます。例外はコミット第 1 相の I/O 失敗で、undo なしで aborted を公開します。その場合、バージョンと deleter マークは aborted エントリの保護下にチェーン内に残るため、その結果の破棄には追加条件が付きます(下記)。
- **ステータス結果の破棄条件**: committed の結果は csn ≤ ホライズンで無条件に破棄できます(unknown = シーケンス 0 でコミット済み、と読んでも全ライブスナップショットに対して正確なため)。aborted の結果は、(1) vacuum ラウンドが完全な収集パスを走らせたこと、(2) その ID がラウンド開始時点のアボート済み集合に含まれていたこと、の両方が必要です。さらに spill バッチ解放に絡む ID は `defer_aborted_outcome_drop` の解放点が操作エポックを通過するまで破棄されません。active なエントリは決して破棄されません。
- **デッドロック犠牲者の帰結**: 検出器は他トランザクションを直接アボートしません。犠牲者の待機者にフラグを立てて起こすだけで、アボート手続きは犠牲者自身のスレッドが通常経路で実行し、公開 API では `Error::TxAborted` として報告されます。犠牲者選択の順序は、Update レコード数が最少、次に保持ロック数が最少、最後に最も若い(最大の ID)です。
- **スナップショット循環の再検証**: スイープの待機グラフはストライプごとの瞬間の合成であり、各辺が同時には存在しなかった可能性があります。そのため検出した循環は、犠牲者にフラグを立てる前に実テーブルに対して全辺を再検証します(`reverify_cycle`)。
- **ロック待機の上限**: 1 回の `acquire` ごとに新しい待機予算が与えられます(設定 `tx.lock_wait_timeout_ms`、既定 5000、0 は無期限。ただしデッドロック検出は有効)。共有→排他へのアップグレードは待機キューの先頭に並びます。付与パスは先頭が付与可能な間だけ進み、ブロックされた先頭を追い越しません(飢餓防止)。
- **シャットダウン時の待機割り込み**: `interrupt_all_waits` が全待機者を起こし、後続の `acquire` は即座に `kInterrupted` で失敗します。`wait_for_waits_to_drain` が全待機の退出を待つため、シャットダウンのアボートパスはロックマネージャ内に残っているトランザクションを見ません。起こされた側は自スレッドのアボート経路で巻き戻ります。
- **登録と closing の競合**: `try_register_tx` は登録簿ミューテックスの下で closing/closed 状態を再確認します。アボートパスの背後に登録が滑り込むことはなく、競合に負けた begin は `Error::DbClosed` で失敗します。
- **ページラッチとキーロックの分離**: ページラッチはロックマネージャの一部ではなく、ここで待たれることはありません。不変条件は「ページラッチを保持したままキーロックを待たない」ことで、トランザクション層が降下前にキーロックを取ることでこれを維持します。
- **WAL 毒性時のスケジューラ**: WAL の粘着 I/O エラーがラッチされると、WAL 依存タスク(チェックポイント、vacuum)は停止が 1 回だけ ERROR ログされ、シャットダウンまでスキップされます。WAL に依存しないデッドロックスイープは動き続けます。タスクの失敗はスレッドもデータベースも殺さず、実効間隔を倍化(上限は設定間隔の 8 倍かつ `scheduler.backoff_max_seconds`)して再試行間隔を空けます。
- **逃した実行の合体**: 間隔を超過したタスクは、遅れを取り戻すために連続実行されることはありません。間隔は前回実行の終了時点から測られます。
- **遅延チェーン解放のクラッシュ時振る舞い**: 遅延解放リストも隔離の解放点もメモリ上だけにあります。クラッシュで失われてもチェーンは使用中のまま残り、オープン時の FSM 再構築が到達可能性で回収します。漏れにはなりますが破損にはなりません。
- **チェックポイントの直列化**: 生成時・復旧終了時・シャットダウン時・実行時・スケジューラ経由を問わず、このインスタンスのチェックポイントは `checkpoint_mutex_` で互いに直列化されます。プロトコルの各ステップは 1 回ずつ走ることを前提にしています。
- **再起動直後のステータステーブル**: オープン時はテーブルが空でシーケンスは 0 です。そのため復旧が残したすべてのバージョンは「シーケンス 0 でコミット済み」と読まれます。

Sources:
- src/core/db_inner.hpp
- src/core/tx_state.hpp
- src/scheduler/scheduler.hpp
- src/storage/buffer_pool.hpp
- src/tx/lock_manager.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
