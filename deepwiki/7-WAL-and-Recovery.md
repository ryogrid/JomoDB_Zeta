# WALとリカバリ

<details>
<summary>関連ソースファイル</summary>

- [`design-mvcc/04-aries-recovery.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/04-aries-recovery.md)
- [`jomodb-design/05-wal-and-recovery.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/05-wal-and-recovery.md)
- [`src/recovery/recovery.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/recovery/recovery.hpp)
- [`src/wal/checkpoint.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/wal/checkpoint.hpp)
- [`src/wal/log_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/wal/log_manager.hpp)
- [`src/wal/log_record.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/wal/log_record.hpp)

</details>

WAL(Write-Ahead Log)とリカバリは、クラッシュ後もコミット済みトランザクションの変更を失わず、未完了の変更を取り消せるようにするためのサブシステムです。ランタイム中、すべてのページ変更はデータファイルへ書かれる前に、まず `src/wal/log_manager.hpp:LogManager` が管理する論理バイトストリームとしての WAL にレコードとして追記されます。LSN はそのストリーム内でのレコード開始オフセットそのものであり、レコードはセグメントファイル `<データベースパス>.wal.NNNNNNNNNN` に分割して格納され、セグメントをまたぐことはありません。

データベースを開くとき(`Db::open`)には `src/recovery/recovery.hpp:run_recovery` が ARIES プロトコル(分析・redo・undo)を実行し、最後にチェックポイントを取り直して新しい再開点を作ります。運用中は `src/wal/checkpoint.hpp:run_checkpoint` がファジーチェックポイントを定期的に取り、メタページへ再開点を公開することで、リカバリが走査しなければならないログ量と、切り捨て可能な WAL の範囲を bounded に保ちます。旧設計(`jomodb-design/05-wal-and-recovery.md` の論理リプレイ方式)はログを切り捨てできず破損ページも修復できなかったため、生理的(physiological)レコードを前提とする ARIES に置き換えられました(`design-mvcc/04-aries-recovery.md` 冒頭)。

## コンポーネント

- [7.1 ログレコード形式](7-WAL-and-Recovery/7.1-Log-Records.md) — `src/wal/log_record.hpp:LogRecord` を中心とする ARIES レコード集合(Update、CLR、PageImage、EndCheckpoint など)の符号化形式。
- [7.2 ログマネージャとWALセグメント](7-WAL-and-Recovery/7.2-Log-Manager.md) — `src/wal/log_manager.hpp:LogManager` の追記・フラッシュ・切り捨てと、読み取り専用の `src/wal/log_manager.hpp:LogReader`。
- [7.3 ファジーチェックポイントとWAL切り捨て](7-WAL-and-Recovery/7.3-Checkpoints.md) — `src/wal/checkpoint.hpp:run_checkpoint` が実行するチェックポイントプロトコル(fuzzy / sharp)と、メタページ公開を経たログ切り捨て。
- [7.4 ARIESリカバリ](7-WAL-and-Recovery/7.4-ARIES-Recovery.md) — `src/recovery/recovery.hpp:analyze_log` と `src/recovery/recovery.hpp:run_recovery` による分析・redo・undo の3フェーズ。

## サブシステム図

```mermaid
flowchart TD
    TX["トランザクション実行 src/core"] -->|"ページ変更を記録"| LM["LogManager src/wal/log_manager.hpp"]
    LM -->|"追記 append"| SEG["WALセグメントファイル群"]
    LM -->|"コミット時に flush_up_to"| SEG
    CP["run_checkpoint src/wal/checkpoint.hpp"] -->|"Begin/EndCheckpoint を追記"| LM
    CP -->|"ATT/DPT スナップショット"| LM
    CP -->|"再開点を公開"| META["メタページ src/storage/meta_page.hpp"]
    CP -->|"truncate_below で切り捨て"| LM
    OPEN["Db::open"] -->|"LogReader で読み取り"| LR["LogReader src/wal/log_manager.hpp"]
    SEG --> LR
    LR --> AN["analyze_log src/recovery/recovery.hpp"]
    META --> AN
    AN --> RR["run_recovery src/recovery/recovery.hpp"]
    RR -->|"redo / undo でページを修復"| DBF["データファイルのページ"]
    RR -->|"CLR / End を追記"| LM
    RR -->|"リカバリ終了チェックポイント"| CP
```

## データフロー

通常運用からクラッシュリカバリまでの主要な経路は次のとおりです。

1. ページ変更が発生すると、変更内容は `src/wal/log_record.hpp:LogRecord` として符号化され、`src/wal/log_manager.hpp:LogManager` の `append` でメモリバッファへコピーされ、その LSN が返ります。この時点ではまだ永続化されていません(steal / no-force 方針)。
2. コミット経路はコミットレコードの終端 LSN を指定して `src/wal/log_manager.hpp:LogManager` の `flush_up_to` を呼び、その範囲までのバイトを現在のセグメントファイルへ書き出して同期します。書き込みや同期が一度でも失敗すると sticky error がラッチされ、以降の追記・フラッシュはすべて即座に失敗します。
3. チェックポイントでは `src/wal/checkpoint.hpp:run_checkpoint` が BeginCheckpoint レコードの追記、ATT/DPT スナップショットの取得、ダーティページのフラッシュ、FsmSnapshot レコードの追記、EndCheckpoint レコードの追記、メタページへの公開、という順序で進み、最後に `src/wal/log_manager.hpp:LogManager` の `truncate_below` で不要になったセグメントを削除します。切り捨て後のログ開始位置は、先に `log_start_for_bound` で予測した値がメタページに公開されてから実際に unlink されます。
4. 再起動時、`Db::open` はメタページが指す最新の EndCheckpoint から `src/wal/log_manager.hpp:LogReader` でログを読み、`src/recovery/recovery.hpp:analyze_log` が前方走査で ATT(アクティブトランザクション表)と DPT(ダーティページ表)を再構築し、有効な接頭辞の終端(破れた末尾 torn tail は無視)を特定します。
5. `src/recovery/recovery.hpp:run_recovery` は DPT の最小 recLSN から redo を行い、pageLSN テストを通過した Update / CLR / PageImage を再適用して履歴を繰り返します。PageImage があれば破損ページも修復できます。
6. 続く undo では、敗者(loser)トランザクションのレコードチェーンを `undoNextLSN` の降順にたどり、再構築した変更前イメージをツリー経由で適用しながら、その過程で生じる CLR を WAL へ追記し、最後に各敗者へ Abort(無ければ)と End を書きます。Committing 状態だったトランザクションにも欠けている End を補います。
7. リカバリの最後にリカバリ終了チェックポイント(`DbInner::take_checkpoint`)が取られ、回復した状態が新しい再開点になります。クリーンシャットダウン後の open では、メタページのフラグと名前付き EndCheckpoint の空のスナップショットが確認できれば、リカバリ全体をスキップする fast path が使われます。

## 共有データ型

サブシステムの中心的な語彙は、すべてのコンポーネントが読み書きする1レコードの表現 `src/wal/log_record.hpp:LogRecord` です。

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

出典: `src/wal/log_record.hpp:LogRecord`

- `type` / `tx_id` / `prev_lsn` は全レコード共通のヘッダで、`prev_lsn` が同一トランザクションのレコードチェーンを形成し、undo はこのチェーンをたどります。LSN 自体はレコード内には格納されず、ストリーム内のオフセットがそのまま LSN です。
- `spans` は Update と CLR の本体で、ページ内の変更範囲を `src/wal/log_record.hpp:LogSpan`(オフセット、変更前イメージ、変更後イメージ)として保持します。redo は after イメージを、undo は before イメージを適用します。
- `undo_next_lsn` は CLR 専用で、undo が次に処理すべき LSN を指します。これによりリカバリ中のクラッシュ後も undo を再開できます。
- `att` / `dpt` は EndCheckpoint の本体で、チェックポイント時点のアクティブトランザクションとダーティページのスナップショットです。分析フェーズはここから開始でき、ログ全体の走査を避けられます。

チェックポイント1回の結果は `src/wal/checkpoint.hpp:CheckpointOutcome` にまとめられます。

```cpp
struct CheckpointOutcome {
    Lsn begin_lsn = 0;        // the BeginCheckpoint record
    Lsn end_lsn = 0;          // the EndCheckpoint record
    Lsn redo_start_lsn = 0;   // the redo point it certifies
    Lsn log_start_lsn = 0;    // the log start after truncation
    Lsn fsm_snapshot_lsn = 0;  // first FsmSnapshot chunk (0: none)
    std::size_t att_entries = 0;  // transactions in the snapshot
    std::size_t dpt_pages = 0;    // dirty pages in the snapshot
    // A fuzzy run abandoned under 00 section 6.4: the
    // scheduler's stop flag was seen before the End record was
    // appended, so the run stopped cleanly — no End record, no
    // meta publish, no truncation; the durable Begin stands
    // alone, which analysis already tolerates. Only begin_lsn
    // is meaningful in an abandoned outcome. Sharp runs never
    // abandon (creation / recovery end / shutdown must
    // complete).
    bool abandoned = false;
};
```

出典: `src/wal/checkpoint.hpp:CheckpointOutcome`

分析フェーズの成果物は `src/recovery/recovery.hpp:LogAnalysis` で、有効ログ終端 `valid_log_end`、redo 開始位置 `redo_start_lsn`、ATT(`std::map<TxId, TxAttState>`)と DPT(ページから recLSN への写像)を保持します。`src/wal/log_manager.hpp:LogManager` のウォーターマークには常に `log_start_lsn() <= flushed_lsn() <= written_lsn() <= next_lsn()` という不変条件が成り立ちます。

## 主要な設計判断

- **レコードは生理的(physiological)である**: レコードは「ページとそのページ内の変更」を指すため、redo はコミット済み・未コミットを問わず履歴をそのまま繰り返せ、ログ切り捨て後でも正しく回復できます。
- **LSN はレコード開始オフセット**: ページヘッダの pageLSN もレコードの LSN そのものを保持し、redo の適用判定(pageLSN テスト)に使われます(旧設計の終端オフセット方式から変更)。
- **undo はキー水準で論理的**: 補償処理はキーを改めて探し直すため、ページ再編成後でも `prevLSN` / `undoNextLSN` チェーンを安全にたどれます。また undo 自身が CLR を書くため、リカバリ中のクラッシュは無害です。
- **チェックポイントはファジー**: 通常のチェックポイントはトランザクションを止めません。スナップショットは Begin レコード時点の状態を表し、分析フェーズがそれ以降を再検討します。生成時・リカバリ終了時・シャットダウン時には全フラッシュ済みの sharp チェックポイントが使われます。
- **切り捨てはメタページ公開の後**: セグメントは、切り捨て後のログ開始位置がメタページに永続化されてから初めて unlink されます。永続化されていないメタ状態を根拠にセグメントが消えることはありません。
- **WAL の失敗は sticky**: 書き込み・同期の失敗は回復不能としてラッチされ、バイトストリームに穴が空いた後のレコードを信用しない設計になっています。再開は `Db::open` のリカバリだけです。
- **高速再起動**: クリーンシャットダウンでは fast path によりリカバリを丸ごとスキップでき、両方のメタコピーが無効な場合は保持されたログから最新の EndCheckpoint を探すラダー(`src/recovery/recovery.hpp:find_last_end_checkpoint`)にフォールバックします。

関連するセクション: [6 トランザクションと並行性制御](6-Concurrency-Control.md) は WAL へ記録される変更の発生源、[8 バックグラウンド処理](8-Background-Processing.md) はチェックポイントのスケジューリングを扱います。

Sources:

- design-mvcc/04-aries-recovery.md
- jomodb-design/05-wal-and-recovery.md
- src/recovery/recovery.hpp
- src/wal/checkpoint.hpp
- src/wal/log_manager.hpp
- src/wal/log_record.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
