# コア:公開APIとトランザクション実行

<details>
<summary>関連ソースファイル</summary>

- [`src/core/db_inner.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/db_inner.hpp)
- [`src/core/jomodb.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/jomodb.cpp)
- [`src/core/tx_state.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/tx_state.hpp)

</details>

コアは、ホストプログラムが触れる公開APIと、その背後で全コンポーネントを束ねる内部状態、そしてトランザクション1件ごとの実行状態を置くサブシステムです。入口は `Db::open` / `Db::open_with_options`(`src/core/jomodb.cpp:Db::open_with_options`)で、DBファイルとWALセグメントの有無を判定し、設定ファイルを読み込んでから `DbInner::create` または `DbInner::open_existing`(`src/core/db_inner.hpp:DbInner`)へ委譲します。以後のすべての操作は、共有される `DbInner` を中心に、トランザクションごとの `TxState`(`src/core/tx_state.hpp:TxState`)を介して進みます。

データはここからストレージ層・ツリー層・WALへ流れ、制御はその逆向きに、終了処理(`DbInner::shutdown`)やアボート手続き(`abort_transaction`)として戻ってきます。このページは全体像だけを示し、詳細は子ページに委ねます。

## コンポーネント

- 公開APIの表側 — `Db` ハンドルの生成・コピー・終了と、ファイル存在判定や設定読み込みの入口処理。[2.1 公開API:DbとTxの表側](2-Core/2.1-Public-API.md)
- データベース中核状態 — ディスクマネージャ、ログマネージャ、バッファプール、ロックマネージャを所有し、状態表・スナップショット・ページ割り当て・チェックポイント窓口を一手に持つ `DbInner`。[2.2 DbInner:データベース中核状態](2-Core/2.2-DbInner.md)
- トランザクションの実行 — `TxState` に保持される書き込み集合、ステージング、ロック保持キー、ストリーム枠を使い、コミットとアボートを実行する層。[2.3 トランザクションの実行](2-Core/2.3-Transaction-Execution.md)

## サブシステム図

```mermaid
flowchart TD
    HOST["ホストプログラム"] -->|"Db::open / shutdown"| API["公開API src/core/jomodb.cpp"]
    API -->|"create / open_existing"| INNER["DbInner src/core/db_inner.hpp"]
    INNER --> DISK["DiskManager disk"]
    INNER --> LOG["LogManager log"]
    INNER --> POOL["BufferPool pool"]
    INNER --> LOCKS["LockManager locks"]
    INNER --> FSM["FreeSpaceMap fsm"]
    INNER --> STATUS["MVCC状態表 status_table_"]
    TX["TxState src/core/tx_state.hpp"] -->|"DbInner* db"| INNER
    TX --> WSET["write_set / staged_writes"]
    INNER -->|"begin_snapshot / publish_committed"| TX
    INNER --> CKPT["チェックポイント take_checkpoint / run_checkpoint"]
    INNER --> SCHED["Scheduler scheduler_"]
```

## データフロー

主要な経路は次のとおりです。

1. **オープン** — `src/core/jomodb.cpp:Db::open_with_options` がDBファイルとWALセグメント(`<path>.wal.NNNNNNNNNN`)の有無をそろえて確認し、片方だけ存在すれば `Error::Corrupt` を返します。次に `internal::load_config_for_database` で設定を読み、`Options::frame_count` を上書きしてから、`src/core/db_inner.hpp:DbInner::create` / `DbInner::open_existing` に渡します。
2. **トランザクション開始** — `src/core/db_inner.hpp:DbInner::begin_snapshot` が現在のコミットシーケンスをそのトランザクションのスナップショット S(T) として登録し、`DbInner::try_register_tx` が生きているトランザクションのレジストリへ `TxState*` を登録します。`src/core/tx_state.hpp:TxState` の `snapshot` フィールドにその値が固定されます。
3. **ログ追記とATT** — `src/core/db_inner.hpp:DbInner::append_log_record` はレコードの符号化・追記と、インメモリのアクティブトランザクションテーブル(ATT)の更新を同じミューテックスの下で行います。`DbInner::att_snapshot` はそのコピーをチェックポイント側へ渡します。
4. **コミットの公開** — `src/core/db_inner.hpp:DbInner::publish_committed` はCommitレコードのWALフラッシュ後に呼ばれ、次のコミットシーケンスを割り当てて `committed@csn` を記録します。この瞬間から、そのシーケンス以上のスナップショットは当該トランザクションの版を可視として解決します。
5. **アボート** — `src/core/tx_state.hpp:abort_transaction` がAbortレコードを追記し、書き込み集合を逆順にUNDO(CLR記録を伴う)して、Endレコードを追記した後に初めて `DbInner::publish_aborted` で中止の結果を公開し、ロックを全解放します。
6. **終了** — `src/core/jomodb.cpp:Db::shutdown` は `DbInner::shutdown` へ委譲します。`DbInner` はまず closing 状態に入って新規トランザクションを拒み、活動中の全トランザクションをアボートし、残っていないことを確認してからシャットダウンチェックポイントを取り、ファイルを閉じます。

```mermaid
sequenceDiagram
    participant H as "ホスト"
    participant API as "Db jomodb.cpp"
    participant INN as "DbInner"
    participant ST as "TxState"
    H ->> API: "open_with_options(path, options)"
    API ->> INN: "create / open_existing"
    INN -->> API: "shared_ptr DbInner"
    H ->> INN: "begin_snapshot(tx)"
    INN ->> ST: "snapshot S(T) を固定"
    H ->> INN: "publish_committed(tx)"
    INN -->> H: "新しいコミットシーケンス"
    H ->> API: "shutdown()"
    API ->> INN: "shutdown()"
```

## 共有データ型

### TxStatus

トランザクションIDに対する状態表の答えです。可視性判定は版セルごとにこの型を引いて解決します。出典: `src/core/db_inner.hpp:TxStatus`

```cpp
struct TxStatus {
    enum class Kind { kActive, kCommitted, kAborted, kUnknown };
    Kind kind = Kind::kUnknown;
    std::uint64_t commit_sequence = 0;  // valid when kCommitted
};
```

- `kind` — `kActive`(実行中)、`kCommitted`(コミット済み)、`kAborted`(中止済み)、`kUnknown`(エントリなし)の4値です。
- `commit_sequence` — `kCommitted` のときだけ有効で、そのトランザクションが公開されたコミットシーケンスを保持します。
- 不変条件 — エントリがない `kUnknown` は「シーケンス0でコミット済み」と読みます。これは、結果が破棄されるのはバキュームホライズンより下だけであり、結果を一度も公開しなかったトランザクション(読み取り専用、復旧されたページの作成者)には、解決結果が変わりうる版が存在しないため健全です。

### TxState::WriteEntry

適用済み操作のロールバック記録です。出典: `src/core/tx_state.hpp:TxState::WriteEntry`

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

- `kind` — UNDOの仕方を決めます。`kInsertVersion` は挿入した版セルの除去、`kOverwriteOwn` は自トランザクションの版の `before` への書き戻し、`kDeleteMark` は削除マークの解除、`kConvertValue` は他トランザクションの版のインライン表現への変換戻しです。
- `before` — バイト列そのものではなく値の表現(格納バイト列とチェーンヘッド)です。UNDO時に上書きや変換で外れたチェーンがまだ存在しなければならないため、外れたチェーンの解放はコミット時、またはアボートのUNDO完了後に限られます。
- `first_lsn` / `last_lsn` — 操作前後のWALチェーン位置で、CLRの `undoNextLSN` は `first_lsn` を指します。エントリは逆順に処理されるため、UNDO実行時点ではチェーンヘッドがその操作が残したセルとちょうど一致します。
- `split` — 前進操作がページ分割を行ったかどうかで、アボート手続きはこれを見てダミーCLRで分割(ネストしたトップアクション)を閉じます。

### TxState::StreamSlot

トランザクションに同時に1つだけ開けるストリームの枠です。出典: `src/core/tx_state.hpp:TxState::StreamSlot`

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

- `key` はputストリームのキーで、同じキーへの put/delete_ の排除に使います。`scan_start` / `scan_end` はスキャン範囲で、範囲内への書き込み拒否に使います。
- `owner` はストリームの状態オブジェクトへのポインタで、終端遷移時にストリーム本体の協力なしに破棄・クローズするためにあります。

## 主要な設計判断

- **`Db` はコピー可能なハンドル、`Tx` はムーブ専用** — `src/core/jomodb.cpp` の先頭で `static_assert` により機械的に検査されており、この性質を壊すリファクタはビルドに失敗します。`Db` の実体は `std::shared_ptr<DbInner>` で、コピーは同じ `DbInner` を指します。
- **スナップショットと公開は1つのミューテックスで順序付けられる** — スナップショット割り当て、コミット公開、状態読み取りはすべて `DbInner` の `status_mutex_` を取り、スナップショットが「見るべきでない公開」を見てしまう競合を防ぎます。コミットシーケンス0は凍結センチネル(committed-at-0)専用に予約され、最初の公開は1です。
- **アボートの結果公開はUNDOの後** — 状態表へ中止を記録するのはUNDOが完全に走った後です。例外はコミット第1フェーズのI/O失敗で、UNDOなしに公開するため、その版と削除マークは状態表エントリの保護下に残り、結果破棄側に特別な条件が付きます。
- **終了は `shutdown()` だけ** — 内部の `close()` はデストラクタのベストエフォートな代替とオープン経路の後始末専用で、公開APIではありません。`shutdown()` は冪等で、失敗時はファイルを開いたまま再試行できます。
- **ページの種類と状態はFSMのエントリそのもの** — `DbInner::PageKind` / `PageState` という語彙はフリー空間マップのエントリに裏付けられ、別個の台帳を持ちません。ツリーページのエントリは公開されたイメージから再計算されます(`DbInner::note_tree_page`)。
- **チェーン解放は遅延される** — アボートで切り離されたオーバーフローチェーンは即時解放されません。アボート時点で活動中だった全トランザクションが終わるまで `DbInner::defer_chain_free` が保持します。ラッチなしでチェーンアドレスを保持する読み手が残っている可能性があるためです。クラッシュ時はリストごと忘れられ、オープン時のFSM再構築が到達可能性で回収します(リークにはなっても破損にはなりません)。

隣接するサブシステムについては、[3 B-linkツリー](3-B-Link-Tree.md)、[6 WALとチェックポイント](6-WAL-and-Checkpoint.md)、[7 リカバリ](7-Recovery.md)を参照してください。全体の入口は [1 概要](1-Overview.md) です。

Sources:

- src/core/db_inner.hpp
- src/core/jomodb.cpp
- src/core/tx_state.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
