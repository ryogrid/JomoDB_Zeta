# リカバリ

<details>
<summary>関連ソースファイル</summary>

- [`src/recovery/recovery.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/recovery/recovery.hpp)
- [`src/wal/log_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/wal/log_manager.hpp)

</details>

リカバリは、`Db::open` の内部で `Db` が返される前に実行される ARIES 方式の再起動処理です(`src/recovery/recovery.hpp` のファイル冒頭コメント)。入力は、メタページが保持する再起動状態と、保持された WAL(ログセグメント群)を読み取る `src/wal/log_manager.hpp:LogReader` です。処理は解析・REDO・UNDO の3フェーズからなり、最後にリカバリ終了チェックポイントを取って、復旧した状態を新たな再起動点にします。

クラッシュがリカバリの最中に起きても無害です。UNDO が追記する CLR(補償ログレコード)のおかげで、途中まで進んだ UNDO は次回のオープン時の同一のパスで再開できます。なお、クリーンシャットダウンの高速パスが成立する場合はリカバリ自体が丸ごとスキップされ、シーディングに必要な事実だけが報告されます(`src/recovery/recovery.hpp:LogAnalysis`)。

## コンポーネント

- 解析フェーズ:保持されたログを前方に1回走査し、ATT(アクティブトランザクション表)と DPT(ダーティページ表)を再構築して、有効なログ末尾を確定します。詳細は [7.1 解析フェーズ:ATTとDPTの再構築](7-Recovery/7.1-Analysis-Phase.md) を参照してください。
- REDO・UNDO と高速再起動:DPT の最小 recLSN から履歴を繰り返す REDO、敗者トランザクションを巻き戻す UNDO、およびリカバリを省略する高速パスを扱います。詳細は [7.2 REDO・UNDOと高速再起動](7-Recovery/7.2-Redo-Undo-and-Fast-Restart.md) を参照してください。

## サブシステム図

```mermaid
flowchart TD
    OPEN["Db::open"] --> META["メタページ MetaPage"]
    OPEN --> READER["LogReader src/wal/log_manager.hpp"]
    META --> ANALYZE["解析 analyze_log"]
    READER --> ANALYZE
    ANALYZE -->|"LogAnalysis ATT と DPT"| RUN["run_recovery REDO と UNDO"]
    READER --> RUN
    RUN --> TREE["B-linkツリーへ before-image を適用"]
    RUN --> LM["LogManager へ CLR Abort End を追記"]
    RUN --> CKPT["リカバリ終了チェックポイント DbInner::take_checkpoint"]
    ANALYZE -->|"fast_path のとき"| SKIP["リカバリをスキップ"]
```

## データフロー

1. `Db::open` はメタページから再起動状態を読み、`src/wal/log_manager.hpp:LogReader` を開きます。両コピーのメタページがともに無効な場合は、`src/recovery/recovery.hpp:find_last_end_checkpoint` が保持セグメントを走査して最新の EndCheckpoint を探し、そこから再起動状態を再構成します(見つからなければオープンは `Error::Corrupt` で失敗します)。
2. `src/recovery/recovery.hpp:analyze_log` が、メタページが指名する EndCheckpoint(または走査で見つけた最新のもの)から前方走査を行い、`src/recovery/recovery.hpp:LogAnalysis` を返します。メタページと保持ログが矛盾する場合は `Error::Corrupt` です。
3. `LogAnalysis.fast_path` が真であれば、REDO・UNDO は実行されません。
4. 高速パスでない場合、`src/recovery/recovery.hpp:run_recovery` が REDO と UNDO を実行します。REDO は DPT の最小 recLSN から開始し、pageLSN テストを通過した Update / CLR / PageImage を適用します。PageImage が使えない torn page は `Error::Corrupt` となります。
5. UNDO は敗者レコードのキー単位の効果を再構成し、undoNextLSN の降順にチェーンをたどって before-image をツリー経由で適用し、その過程で生じる CLR を `src/wal/log_manager.hpp:LogManager` へ追記します。最後に各敗者へ Abort(無ければ)と End を、Committing 状態だった各トランザクションへ不足分の End を追記します。
6. `src/recovery/recovery.hpp:run_recovery` の締めくくりにリカバリ終了チェックポイント(`DbInner::take_checkpoint`)を取り、復旧状態を新たな再起動点にします。実施内容は `src/recovery/recovery.hpp:RecoveryResult` として呼び出し側へ報告されます。

## 共有データ型

解析フェーズが残す ATT の1エントリです。出典: `src/recovery/recovery.hpp:TxAttState`

```cpp
struct TxAttState {
    AttStatus status = AttStatus::kRunning;
    Lsn first_lsn = 0;      // first record of the transaction
    Lsn last_lsn = 0;       // most recent record of the transaction
    // The next record undo must process: for a Running transaction
    // its last record; for an Aborting one, the undoNextLSN the
    // last CLR (or the Abort record's prevLSN) dictates.
    Lsn undo_next_lsn = 0;
};
```

`first_lsn` と `last_lsn` がトランザクションのレコード範囲を両端から押さえ、`undo_next_lsn` が UNDO の再開位置を決めます。Running の場合は最後のレコード、Aborting の場合は最後の CLR(または Abort レコードの prevLSN)が示す undoNextLSN が入る、というのがこの型の不変条件です。

解析パスの結果全体です。出典: `src/recovery/recovery.hpp:LogAnalysis`

```cpp
struct LogAnalysis {
    // Offset just past the last valid record of the scanned
    // range; new appends resume here, overwriting the torn tail.
    Lsn valid_log_end = 0;
    // Where the analysis scan (last) began: the
    // beginCheckpointLSN of the EndCheckpoint the pass started
    // from — or of the newer one it restarted from, per the
    // restart rule of 04 section 4.2 — or the retained log's
    // first LSN when there was none (04 section 2). The restart
    // tests observe this to pin the fast-restart property: with
    // a checkpoint present it is never the log start of a long
    // log.
    Lsn scan_start_lsn = 0;
    // Redo's starting LSN: the minimum recLSN over the DPT, or
    // the newest EndCheckpoint's own LSN when the DPT is empty.
    Lsn redo_start_lsn = 0;
    // The newest EndCheckpoint adopted during the pass (its own
    // LSN), or 0 when the retained log holds none.
    Lsn last_checkpoint_end_lsn = 0;
    TxId max_tx_id = 0;
    // The clean-shutdown fast path (03 section 6.3, 04 section
    // 8): the meta page's flag was set, the log stream still ends
    // exactly where shutdown left it, and the EndCheckpoint it
    // names has empty ATT and DPT snapshots — recovery is skipped
    // entirely and only the seeding facts are reported.
    bool fast_path = false;
    std::map<TxId, TxAttState> att;
    std::map<PageId, Lsn> dpt;  // page -> recLSN
};
```

重要なフィールドは次のとおりです。`valid_log_end` は有効な最後のレコードの直後を指し、新規追記はここから再開して torn tail を上書きします。`redo_start_lsn` は DPT 全体の recLSN の最小値(DPT が空なら最新の EndCheckpoint 自身の LSN)です。`att` と `dpt` がそれぞれ ATT と DPT の本体で、後段の `run_recovery` はこの構造だけを入力として REDO の開始点と UNDO の対象を決めます。

1回の `run_recovery` の実施報告です。出典: `src/recovery/recovery.hpp:RecoveryResult`

```cpp
struct RecoveryResult {
    // Records redo actually applied: a record counts when the
    // pageLSN test admitted it and its image/spans were
    // installed (records the test skipped — already reflected
    // in the page — do not count).
    std::uint64_t redo_count = 0;
    // Loser transactions whose undo the pass completed (the
    // ATT entries analysis left in Running or Aborting).
    std::uint64_t undo_count = 0;
};
```

`redo_count` は pageLSN テストを通過して実際に適用されたレコード数だけを数え、テストでスキップされたものは含みません。`undo_count` は UNDO を完了した敗者トランザクションの数です。

## 主要な設計判断

- 解析は純粋なパスです。`analyze_log` は `LogReader` 経由で読むだけで何も変更しないため、テストスイートから直接駆動できます(`src/recovery/recovery.hpp` 冒頭コメント)。
- 解析の開始点は、原則としてメタページが指名する EndCheckpoint です。ログ全体を先頭から走査しないことが、高速再起動の前提になっています(`LogAnalysis.scan_start_lsn`)。
- torn tail は無視されます。有効な接頭辞の末尾(`valid_log_end`)以降は壊れた尾部として扱い、新規追記がそこを上書きします。
- torn page の修復手段は PageImage のみです。使える PageImage が無い torn page は黙って通さず `Error::Corrupt` になります。
- REDO の適用可否は pageLSN テストで決まります。すでにページへ反映済みのレコードは再適用されません。
- UNDO の途中結果は CLR としてログに残るため、リカバリ中の再クラッシュは次回オープンの同一パスでそのまま再開できます。
- リカバリの最後には必ずリカバリ終了チェックポイントを取り、復旧した状態を次回の再起動点に固定します(高速パス時を除く)。

関連するセクション: [6 WALとチェックポイント](6-WAL-and-Checkpoint.md)、[5 トランザクション基盤](5-Transaction-Infrastructure.md)

Sources:
- src/recovery/recovery.hpp
- src/wal/log_manager.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
