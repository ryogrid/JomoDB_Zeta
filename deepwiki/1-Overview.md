# 概要

<details>
<summary>関連ソースファイル</summary>

- [`CMakeLists.txt`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/CMakeLists.txt)
- [`README.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/README.md)
- [`TODO-ENHANCE.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/TODO-ENHANCE.md)
- [`design-mvcc/00-overview.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/00-overview.md)
- [`jomodb-design/00-overview-and-requirements.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/00-overview-and-requirements.md)
- [`jomodb-design/01-architecture.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/01-architecture.md)
- [`include/jomodb/jomodb.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/include/jomodb/jomodb.hpp)

</details>

JomoDB は C++23 で書かれた組み込み型のオンディスク・キーバリューストアである。ホストプログラムに静的ライブラリとしてリンクされ、利用者が触れる公開ヘッダは `include/jomodb/jomodb.hpp` の 1 つだけであり、依存は C++23 標準ライブラリと POSIX ファイル I/O のみに限られる。データは 4 KiB ページをノードとする並行 B-link ツリーに格納され、Clock 追い出し方式のバッファプールがページをキャッシュする。データベースは単一の名前空間を持ち、キーと値はどちらも任意のバイト列である(UTF-8 等のエンコーディングは課されない)。

すべてのアクセスはトランザクション内で行われる。読み取りは MVCC スナップショットに対してロックなしで実行され、書き込みはデッドロック検出付きで待機する厳密 2 相ロックを取るため、得られる分離レベルはスナップショット分離である(書き込みスキューは仕様として許容される)。耐久性は ARIES 方式の先行書き込みログ(WAL)が担い、ファジーチェックポイントとフルページイメージ(FPI)、メタページによる高速再起動を備える。制御は公開 API(`Db::open`、`Db::begin`、`Tx` の各操作)から入り、データは DB ファイルと WAL セグメントファイル群へ出ていく。加えて、開いている `Db` ごとに 1 本のスケジューラスレッドがチェックポイント、バキューム、デッドロックスイープをバックグラウンドで実行する。

## コンポーネント

この Wiki は以下のセクションで構成される。各セクションがサブシステム 1 つに対応する。

- [2 公開APIと利用方法](2-Public-API.md) — `Db` / `Tx` の公開契約、エラータクソノミ、ストリーミング API、REPL クライアント `jomodb-cli`。
- [3 コアエンジン](3-Core-Engine.md) — 公開 API の受け口である `src/core/`(`DbInner`、トランザクションの内部状態、open/shutdown プロトコル)。
- [4 ストレージ層](4-Storage.md) — `src/storage/` のディスクマネージャ、ページ形式、Clock バッファプール、メタページ、空き領域マップ。
- [5 B-linkツリーとオーバーフロー](5-B-Link-Tree.md) — `src/tree/` の B-link ツリー本体と、リーフセルに入らないキー/値を保持するオーバーフローチェーン。
- [6 トランザクションと並行性制御](6-Concurrency-Control.md) — `src/tx/` の MVCC バージョンストア、待機型ロックマネージャ、デッドロック検出、メモリ上限とスピル。
- [7 WALとリカバリ](7-WAL-and-Recovery.md) — `src/wal/` のログマネージャとチェックポイント、`src/recovery/` の ARIES 分析/redo/undo。
- [8 バックグラウンド処理](8-Background-Processing.md) — `src/scheduler/` のスケジューラフレームワークとバキューム。
- [9 共通基盤と設定](9-Common-Foundations.md) — `src/common/` の設定ファイルパーサ、テキストログ、CRC-32C など、他に依存しない共通基盤。
- [10 設計ドキュメント](10-Design-Documents.md) — 原設計セット `jomodb-design/` と拡張設計セット `design-mvcc/` の対応関係(両者が矛盾する場合は `design-mvcc/` が優先)。
- [11 開発とベンチマーク](11-Development.md) — CMake ビルド、CTest テストスイートとファザ、スループットベンチマークの進め方。
- [12 用語集](12-Glossary.md) — MVCC、2PL、ARIES、FPI、LSN など、本 Wiki 全体で使う用語の定義。

## サブシステム図

依存は下向きのみであり、上位層が下位層を迂回することはない(`design-mvcc/00-overview.md` のコンポーネントマップ)。

```mermaid
flowchart TD
    APP["ホストプログラム / jomodb-cli (src/cli/main.cpp)"]
    API["公開 API Db / Tx (src/core/jomodb.cpp)"]
    INNER["DbInner (src/core/db_inner.cpp)"]
    TX["トランザクション層 (src/tx/)"]
    TREE["B-link ツリー (src/tree/tree.cpp)"]
    SCHED["スケジューラ (src/scheduler/scheduler.cpp)"]
    POOL["バッファプール (src/storage/buffer_pool.cpp)"]
    WAL["WAL / ログマネージャ (src/wal/log_manager.cpp)"]
    CHK["チェックポイント (src/wal/checkpoint.cpp)"]
    REC["リカバリ (src/recovery/recovery.cpp)"]
    DISK["ディスクマネージャ (src/storage/disk_manager.cpp)"]
    CFG["設定 / テキストログ (src/common/)"]
    APP --> API
    API --> INNER
    INNER --> TX
    INNER --> SCHED
    INNER --> REC
    TX -->|"バージョン付きエントリの読み書き"| TREE
    TX -->|"コミット時にレコード追加"| WAL
    TREE --> POOL
    SCHED -->|"チェックポイント / バキューム駆動"| CHK
    CHK --> WAL
    CHK --> POOL
    REC --> WAL
    REC --> POOL
    POOL --> DISK
    WAL --> DISK
    CFG -.->|"開くときに読み込む"| INNER
```

## データフロー

書き込みトランザクションがコミットに至る主要経路は次のとおりである。

1. ホストが `include/jomodb/jomodb.hpp:Db::open` でデータベースを開く。`src/core/db_inner.cpp` の `DbInner` が設定を読み込み(`src/common/config.cpp`)、メタページの再起動 LSN から `src/recovery/recovery.cpp` の ARIES リカバリ(分析 → redo → undo)を実行し、スケジューラスレッドを起動する。
2. `include/jomodb/jomodb.hpp:Db::begin` が、その時点の最新コミット時刻でスタンプされた MVCC スナップショットを持つ `Tx` を返す。
3. `include/jomodb/jomodb.hpp:Tx::get` / `Tx::scan_range` はスナップショットを読むだけで、キーロックを取らず、ロック競合でブロックすることもない。可視性判定は `src/tx/version_store.cpp` が担う。
4. `include/jomodb/jomodb.hpp:Tx::put` / `Tx::delete_` は `src/tx/lock_manager.cpp` で対象キーの排他ロックを取り(競合時は待機し、デッドロック検出の対象になる)、`src/tree/tree.cpp` の B-link ツリーへバージョン付きエントリを書き込む。リーフセルに入らないキー/値は `src/tree/overflow_chain.cpp` のオーバーフローチェーンへ逃がされる。
5. ページの読み書きはすべて `src/storage/buffer_pool.cpp` のバッファプールを経由し、ページをディスクへ書き戻す前に、対応する WAL レコードが先に永続化される(WAL ルール)。
6. `include/jomodb/jomodb.hpp:Tx::commit` は `src/wal/log_manager.cpp` へ Commit レコードを追加し、そのレコードを越えるまで WAL をフラッシュする。このフラッシュが耐久点である。その後ロックをすべて解放する。
7. バックグラウンドでは `src/scheduler/scheduler.cpp` が時間/作業量トリガで `src/wal/checkpoint.cpp` のファジーチェックポイントと `src/scheduler/vacuum.cpp` のバキュームを実行する。チェックポイントは EndCheckpoint レコードとメタページ更新の後に、不要になった WAL セグメントを切り捨てる。

```mermaid
sequenceDiagram
    participant H as "ホスト"
    participant T as "Tx (src/core/tx.cpp)"
    participant L as "ロックマネージャ"
    participant TR as "B-link ツリー"
    participant W as "ログマネージャ"
    H->>T: put(key, value)
    T->>L: キーの排他ロックを要求する(競合時は待機)
    L-->>T: ロック付与
    T->>TR: バージョン付きエントリを書き込む
    H->>T: commit()
    T->>W: Commit レコードを追加し WAL をフラッシュする
    W-->>T: 耐久点に到達
    T->>L: 全ロックを解放する
```

## 共有データ型

コンポーネント間、とりわけ公開 API と利用者の間で受け渡される語彙は、公開ヘッダ `include/jomodb/jomodb.hpp` に集約されている。すべての失敗可能な呼び出しは `std::expected<T, ErrorState>` を返し、エラーは以下のタクソノミで表される。

`include/jomodb/jomodb.hpp:Error`

```cpp
enum class Error {
    NotFound,        // Get/Delete of a non-existent key; transaction continues
    TxAborted,       // Deadlock victim or lock-wait timeout: the transaction was rolled back
    TxNotActive,     // The Tx already finished (committed / rolled back / aborted)
    DbClosed,        // The Db is closed
    InvalidArgument, // Empty key, start/end misuse
    KeyTooLarge,     // Key longer than the storable key limit
    ValueTooLarge,   // Value longer than the applicable limit
    BufferFull,      // No evictable buffer pool frame; the transaction was rolled back
    Io,              // A file operation failed
    Corrupt,         // Checksum failure / inconsistent files
};
```

`include/jomodb/jomodb.hpp:ErrorState`

```cpp
struct ErrorState {
    Error error;
    std::error_code os_error{};  // empty unless error == Error::Io
};
```

`ErrorState` はタクソノミのコードと、`Error::Io` の背後にある OS エラーを対で運ぶ。その他のコードでは `os_error` は空である。不変条件として、`NotFound` と検証エラー(`InvalidArgument`、`KeyTooLarge`、`ValueTooLarge`)はトランザクションを継続させる一方、`TxAborted` と `BufferFull` はそのトランザクションがロールバック済みであることを意味する。

`include/jomodb/jomodb.hpp:Options`

```cpp
struct Options {
    std::size_t frame_count = kDefaultFrameCount;
    // Explicit configuration file path (design-mvcc/00-overview.md
    // section 4.2): when non-empty, this file is the database's
    // configuration; when empty, the file `<db file path>.conf`
    // next to the database is used if it exists, and otherwise
    // the compiled-in defaults apply. A named file that cannot be
    // read or parsed fails the open.
    std::string config_path{};
};
```

`Options` は開くときの指定であり、`frame_count` がバッファプールのフレーム数、`config_path` が設定ファイルの明示パスを保持する。公開ヘッダにはサイズ上限のコンパイル済みデフォルトも置かれている:`kMaxKeySize` と `kMaxValueSize` はどちらも 10 GiB(10,737,418,240 バイト)であり、設定キ
...[truncated 1137 chars]

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
