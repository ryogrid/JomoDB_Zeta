# コアエンジン

<details>
<summary>関連ソースファイル</summary>

- [`src/core/db_inner.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/core/db_inner.hpp)
- [`src/core/jomodb.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/core/jomodb.cpp)
- [`src/core/tx.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/core/tx.cpp)

</details>

コアエンジンは、公開ハンドル `Db` の背後にある共有内部状態 `DbInner` と、その上で動くトランザクション実行 (`Tx`) をまとめたサブシステムです。利用者の呼び出しは `src/core/jomodb.cpp:Db::open_with_options` から入り、ファイルの有無に応じて `src/core/db_inner.hpp:DbInner::create` / `DbInner::open_existing` がストレージ層・WAL・ロックマネージャを組み立てます。以後のすべての操作は `Db::begin` が発行する `Tx` を経由し、読み書きは B-link ツリー (ストレージ層) へ、永続化は `DbInner` が所有するログマネージャへ流れます。

`DbInner` はインスタンスの「語彙」の置き場でもあります。ページ割り当てと空き領域管理 (FSM)、MVCC のステータステーブルとコミットシーケンス、操作エポック (op ticket) とツリーページの quarantine、メタページの発行、チェックポイントの起動、バックグラウンドスケジューラの所有まで、層をまたぐ共有状態はすべてここに集約されています。トランザクション層はこの共有状態を借りて動き、自身は `TxState` にトランザクション固有の作業状態 (ステージ済み書き込み、スピルファイル、ストリームスロットなど) を保持します。

## コンポーネント

- [3.1 DbInner:データベース内部の中核](3-Core-Engine/3.1-Db-Inner.md) — `DbInner` の生成・オープン・シャットダウン、ページ割り当て、ステータステーブル、チェックポイントとメタページ発行など、共有内部状態そのものの詳細。
- [3.2 トランザクション実行とスキャン](3-Core-Engine/3.2-Transaction-Execution.md) — `Tx` の put/get/delete、レンジスキャンとストリーミング API、ステージングとスピル、コミット/アボート手続きの詳細。

## サブシステム図

```mermaid
flowchart TD
    APP["利用者コード"] -->|"Db::open / Db::begin"| DB["Db ハンドル src/core/jomodb.cpp"]
    DB --> INNER["DbInner src/core/db_inner.hpp"]
    DB -->|"Tx を発行"| TX["Tx / TxState src/core/tx.cpp"]
    TX -->|"排他ロック要求"| LOCKS["LockManager DbInner::locks"]
    TX -->|"バージョン読み書き"| TREE["Tree / B-link ツリー (ストレージ層)"]
    TX -->|"レコード追加"| INNER
    INNER -->|"append_log_record"| LOG["LogManager DbInner::log"]
    INNER -->|"ページ入出力"| POOL["BufferPool DbInner::pool"]
    POOL --> DISK["DiskManager DbInner::disk"]
    INNER -->|"周期タスク"| SCHED["Scheduler DbInner::scheduler"]
    INNER -->|"ルート PageId"| ROOT["root_latch_ とメタページ"]
```

## データフロー

代表的な経路は次のとおりです。

1. **オープン**: `src/core/jomodb.cpp:Db::open_with_options` が DB ファイルと WAL セグメントの有無を検査し (片方だけ存在すれば `Error::Corrupt`)、設定ファイルを読み込んで `Options::frame_count` を反映したうえで、`DbInner::create` または `DbInner::open_existing` を呼びます。オープン側はメタページ読み込みと ARIES リカバリを終えてからハンドルを返します。
2. **トランザクション開始**: `src/core/tx.cpp:Db::begin` は `DbInner::allocate_tx_id` で ID を払い出し、メモリバジェットに固定の簿記チャージを取り、`DbInner::try_register_tx` でライブトランザクション登録簿に登録してから `DbInner::begin_snapshot` で現在のコミットシーケンスをスナップショットとして確定します。登録が先、スナップショットが後という順序により、シャットダウンのアボートパスをすり抜けるトランザクションは存在しません。
3. **読み書き**: `Tx::put` / `Tx::get` / `Tx::delete_` / `Tx::scan_range` はまず自トランザクションのステージ済みエントリを参照し (read-your-writes)、ツリーへの実書き込みは `apply_put` / `apply_delete` がページ変更シンク経由で行い、その過程で Update レコードが `DbInner::append_log_record` を通じて WAL に追加されます。大きな値はメモリバジェット超過時にスピルファイルへ退避され、コミットのフェーズ 1 で適用されます。
4. **コミット**: 下のシーケンス図のとおり、Commit レコードの追加と WAL フラッシュが耐久点となり、その直後の `DbInner::publish_committed` が可視化の瞬間です。
5. **終了処理**: `Db::shutdown` は `DbInner::shutdown` に委譲され、closing 状態への遷移 → 全アクティブトランザクションのアボート → シャットダウンチェックポイント → ファイルクローズの順に進みます。

```mermaid
sequenceDiagram
    participant TX as "Tx::commit src/core/tx.cpp"
    participant INNER as "DbInner"
    participant LOG as "LogManager"
    participant TBL as "ステータステーブル"
    TX->>INNER: 遅延エントリを適用する (フェーズ 1)
    TX->>INNER: append_log_record で Commit レコードを追加
    INNER->>LOG: レコードをエンコードして追加
    TX->>LOG: flush_up_to で Commit レコード末尾までフラッシュ
    TX->>INNER: publish_committed を呼ぶ
    INNER->>TBL: 次のコミットシーケンスを割り当て committed として記録
    TX->>INNER: note_committed_deletes で削除数を報告
    TX->>INNER: End レコードを追加しロックを解放
```

## 共有データ型

コンポーネント間で受け渡される中心的な語彙は、トランザクション ID に対する「結末の回答」である `TxStatus` です。可視性判定を行うバージョンストア、バキューム、リカバリがすべてこの型を通じてトランザクションの状態を問い合わせます。定義は `src/core/db_inner.hpp:TxStatus` (58〜62 行目) にあります。

```cpp
struct TxStatus {
    enum class Kind { kActive, kCommitted, kAborted, kUnknown };
    Kind kind = Kind::kUnknown;
    std::uint64_t commit_sequence = 0;  // valid when kCommitted
};
```

- `kind` — `kActive` (実行中)、`kCommitted` (コミット済み)、`kAborted` (アボート済み)、`kUnknown` (エントリなし) の 4 状態です。
- `commit_sequence` — `kCommitted` のときだけ有効で、そのトランザクションのバージョンが見えるようになるコミットシーケンスを保持します。
- 不変条件: エントリが存在しない (`kUnknown`) ことは「シーケンス 0 でコミット済み」と読みます。これは、結末エントリがバキュームホライズン未満でしか破棄されず、結末を発行しなかったトランザクション (読み取り専用、リカバリ済みページの作成者など) についてはどちらの読みでも可視性が変わらないため健全です。問い合わせは `DbInner::status_of` が `status_mutex_` 下の短いクリティカルセクションで行います。

もうひとつの共有語彙はページ種別です。`DbInner::PageKind` (`kTreeLeaf` / `kTreeInternal` / `kOverflow`) と `DbInner::PageState` (`kInTree` / `kInUse` / `kFree`) の組を `DbInner::PageKindEntry` が保持し、その実体は FSM (FreeSpaceMap) のエントリそのものです。ページを公開するすべての層が `DbInner::note_page_kind` / `DbInner::note_tree_page` 経由でこの語彙を更新します。

## 主要な設計判断

- **`Db` はコピー可能なハンドル、`Tx` は move-only**: `src/core/jomodb.cpp` 冒頭の `static_assert` が機械的に保証します。`Db` のコピーは同じ `DbInner` を共有し、`Tx` のコピーはコンパイルエラーになります。
- **終了操作は `shutdown()` のみ**: 内部の `close()` はデストラクタのベストエフォートなフォールバックとオープン失敗時の後片付け専用で、公開 API には現れません。`shutdown()` は冪等で、失敗時はファイルを開いたまま再試行できます。
- **可視化は WAL フラッシュの後**: コミットは Commit レコードをフラッシュしてから `publish_committed` で結末を公開します。追加やフラッシュに失敗した場合は結末を公開せず、成否は次回リカバリ時に WAL が決めます (プロセス内の読み手は作成者を「まだアクティブ = 不可視」として解決し続けます)。
- **ページ ID の再利用にはエポック条件がある**: バキュームが切り離したツリーページは quarantine に入り、その時点で発行済みの全 op ticket が返却されるまで割り当てに戻りません。オーバーフローチェーンのページは操作をまたいで ID を保持されないため、quarantine の対象外です。
- **設定は `DbInner` が一元保持する**: オープン時に確定した有効設定 (`DbInner::config`) をチェックポイントトリガ、テキストロガー、スケジューラが参照します。公開経路では `Options::frame_count` が設定ファイルより優先されます。

Sources:

- src/core/db_inner.hpp
- src/core/jomodb.cpp
- src/core/tx.cpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
