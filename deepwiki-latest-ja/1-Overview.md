# 概要

<details>
<summary>関連ソースファイル</summary>

- [`src/cli/main.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/cli/main.cpp)
- [`src/core/db_inner.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/db_inner.hpp)
- [`src/core/jomodb.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/jomodb.cpp)

</details>

JomoDB_Zeta は、単一プロセスに組み込んで使うオンディスクのキーバリュー
ストアです。公開 API は `Db` と `Tx` の 2 つのハンドルだけで、利用者は
`src/core/jomodb.cpp:Db::open_with_options` でデータベースを開き、
`Db::begin` で得た `Tx` に対して `put` / `get` / `delete_` /
`scan_range` / `stream_put` などを発行します。制御は公開ハンドルから
共有内部状態 `src/core/db_inner.hpp:DbInner` へ入り、そこから B-link
ツリー、バッファプール、WAL、ロックマネージャへ分配されます。データは
DB ファイルと WAL セグメントファイル群に永続化され、再オープン時は
メタページを起点に ARIES リカバリが走ってから制御が戻ります。

コマンドラインからは `src/cli/main.cpp:main` がエントリポイントで、
単一スレッドの REPL が 1 つの `Db` と最大 1 つのアクティブな `Tx` を
保持し、標準入力の行を公開 API 呼び出しへ変換します。ライブラリとしての
利用が本筋であり、REPL はその薄いクライアントです。

## コンポーネント

- [2 コア:公開APIとトランザクション実行](2-Core.md) — `Db` / `Tx`
  ハンドル、`DbInner`、トランザクションの実行とコミット/アボート処理。
- [3 B-linkツリー](3-B-Link-Tree.md) — キーの索引構造である B-link
  ツリーと、オーバーフローチェーン。
- [4 ページとストレージ](4-Storage.md) — ページ形式、バッファプール、
  ディスクマネージャ、フリー・スペース・マップ、メタページ。
- [5 トランザクション基盤](5-Transaction-Infrastructure.md) —
  ロックマネージャ、バージョンストア、メモリ予算とスピル。
- [6 WALとチェックポイント](6-WAL-and-Checkpoint.md) — ARIES ログ
  レコード、ログマネージャ、チェックポイントプロトコル。
- [7 リカバリ](7-Recovery.md) — 起動時の解析・redo・undo と高速再起動。
- [8 スケジューラと保守](8-Scheduler-and-Maintenance.md) — バック
  グラウンドスケジューラ、バキューム、デッドロック掃引。
- [9 共通基盤](9-Common.md) — 設定ファイル、テキストログ、CRC32C。
- [10 対話型CLI(REPL)](10-CLI.md) — `jomodb-cli` のコマンド解釈と
  エラー表示。
- [11 並行性モデルと不変条件](11-Concurrency-Model.md) — MVCC の
  可視性、first-committer-wins、操作エポックなどの横断的な規則。
- [12 用語集](12-Glossary.md) — 本 Wiki で使う用語の定義。

## サブシステム図

```mermaid
flowchart TD
    CLI["src/cli/main.cpp: Repl"] -->|"Db::begin / Tx::put など"| API["src/core/jomodb.cpp: Db"]
    API -->|"open_with_options"| INNER["src/core/db_inner.hpp: DbInner"]
    INNER --> POOL["storage: BufferPool / DiskManager"]
    INNER --> WAL["wal: LogManager / checkpoint"]
    INNER --> LOCK["tx: LockManager"]
    INNER --> FSM["storage: FreeSpaceMap"]
    TX["src/core/tx.cpp: Tx"] -->|"ページ操作"| TREE["tree: B-linkツリー"]
    TX --> VS["tx: VersionStore"]
    TX --> LOCK
    TREE --> POOL
    POOL --> WAL
    INNER -->|"オープン時"| REC["recovery: ARIES リカバリ"]
    REC --> WAL
    INNER --> SCHED["scheduler: Scheduler"]
    SCHED -->|"チェックポイント / バキューム"| WAL
```

## データフロー

主要な経路は次の 3 つです。

1. **オープン** — `src/core/jomodb.cpp:Db::open_with_options` が
   DB ファイルと WAL セグメントの有無を検査し(片方だけ存在すれば
   `Error::Corrupt`)、設定を発見して読み込み、`DbInner::create`
   (新規)または `DbInner::open_existing`(既存)へ委譲します。新規
   データベースは初期チェックポイント付きで生まれ、既存のものは
   メタページ読込・ログ解析・ARIES リカバリを経てから返ります。
2. **トランザクション実行** — `Db::begin` が
   `src/core/db_inner.hpp:DbInner::begin_snapshot` でスナップショット
   を割り当ててトランザクションを登録し、各操作はツリーと
   バージョンストアを通じてページへ到達します。コミットは WAL
   フラッシュの後に `DbInner::publish_committed` でコミット
   シーケンスを公開し、この瞬間からその版が可視になります。
3. **シャットダウン** — `src/core/jomodb.cpp:Db::shutdown` が
   `DbInner::shutdown` へ委譲し、まず closing 状態へ入って新規
   トランザクションを拒否し、残存トランザクションをすべて
   アボートしてからシャットダウンチェックポイントを取り、
   ファイルを閉じます。

```mermaid
sequenceDiagram
    participant U as "利用者 / Repl"
    participant API as "Db (jomodb.cpp)"
    participant IN as "DbInner"
    participant W as "LogManager"
    U->>API: "open_with_options(path, options)"
    API->>IN: "create / open_existing"
    IN->>W: "メタページ読込とリカバリ(既存時)"
    IN-->>API: "DbInner の shared_ptr"
    API-->>U: "Db ハンドル"
    U->>API: "begin"
    API->>IN: "begin_snapshot で S(T) を割当"
    U->>API: "Tx::commit"
    API->>W: "Commit レコードを append し flush"
    API->>IN: "publish_committed で csn を公開"
```

## 共有データ型

サブシステム間の「語彙」は `DbInner` が所有するコンポーネント群と、
トランザクションの状態を表す `TxStatus` です。`DbInner` の公開
メンバとして 4 つの中核コンポーネントが並びます
(`src/core/db_inner.hpp:DbInner`)。

```cpp
    DiskManager disk;
    LogManager log;
    BufferPool pool;
    LockManager locks;
```

トランザクションの結末を問い合わせる答えは
`src/core/db_inner.hpp:TxStatus` です。定義をそのまま引用します。

```cpp
struct TxStatus {
    enum class Kind { kActive, kCommitted, kAborted, kUnknown };
    Kind kind = Kind::kUnknown;
    std::uint64_t commit_sequence = 0;  // valid when kCommitted
};
```

- `kind` — そのトランザクション ID の現在の結末。`kActive`(実行中)、
  `kCommitted`(コミット済み)、`kAborted`(アボート済み)、
  `kUnknown`(エントリなし)の 4 値です。
- `commit_sequence` — `kCommitted` のときだけ有効で、その
  トランザクションが公開されたコミットシーケンスを保持します。
- 不変条件 — エントリが存在しない `kUnknown` は「シーケンス 0 で
  コミット済み」と読みます。これは、結末がバキュームホライズン
  未満でしか破棄されないこと、および読み取り専用トランザクション
  のように結末を一度も公開しない ID には、異なる解決をしうる版が
  存在しないことに支えられています。可視性判定はこの型を介して
  `DbInner::status_of` に問い合わせます。

## 主要な設計判断

- **単一プロセス組み込み専用** — 複数プロセスによる同一データ
  ベースの同時生成・オープンは設計範囲外で、プロセス間ロックは
  取りません(`src/core/jomodb.cpp:Db::open_with_options` の注記)。
- **ハンドルの所有権** — `Db` はコピー可能なハンドルで、コピーは
  同じ `DbInner` を共有します。`Tx` と `PageGuard` は move-only で、
  これらは `src/core/jomodb.cpp` の `static_assert` で機械的に
  検査されます。
- **終了操作は `shutdown()` のみ** — 内部の `close()` は公開 API
  ではなく、デストラクタのベストエフォートなフォールバックと
  オープン失敗時の後片付け専用です。
- **再起動はメタページ起点** — DB ファイル内の 2 コピーのメタ
  ページが再起動証明書(リカバリ開始 LSN、次トランザクション ID、
  チェックポイント簿記)を保持するため、起動時にログ全体を走査
  しません。
- **FSM は派生状態** — フリー・スペース・マップは DB ファイルに
  永続化されず、チェックポイントが WAL へスナップショットし、
  オープン時に到達可能性ウォークで補正します。詳しくは
  [4 ページとストレージ](4-Storage.md) を参照してください。

Sources:

- `src/cli/main.cpp`
- `src/core/db_inner.hpp`
- `src/core/jomodb.cpp`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
