# WALとチェックポイント

<details>
<summary>関連ソースファイル</summary>

- [`src/wal/log_record.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/wal/log_record.hpp)
- [`src/wal/log_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/wal/log_manager.hpp)

</details>

WAL(Write-Ahead Log)は、データベースへのすべての変更を DB ファイルへの書き戻しに先立って記録するサブシステムです。入力はトランザクション実行層が組み立てる `LogRecord` と、チェックポイントが発行するスナップショットレコードであり、出力は `<データベースパス>.wal.NNNNNNNNNN` というセグメントファイルの列です。レコードの LSN は論理ログストリーム中の開始バイトオフセットであり、レコード自体には保存されません(`src/wal/log_record.hpp:LogRecord`、`src/wal/log_manager.hpp:LogManager`)。

耐久性のモデルは steal / no-force です。`append` はレコードをメモリ内バッファへコピーして LSN を返すだけで、その時点では耐久化されません。耐久性を与えるのは `flush_up_to` のみで、コミット経路がコミットレコードの終端 LSN を指定して呼びます。読み取り側では `LogReader` がセグメントファイルを列挙し、[7 リカバリ](7-Recovery.md) が最後の EndCheckpoint の redo 開始 LSN から走査を始めます。

## コンポーネント

- ログレコード形式とコーデック — ARIES レコード集合の型定義と `encode_log_record` / `decode_log_record` によるバイト列化・復号。詳細は [6.1 ログレコード形式とコーデック](6-WAL-and-Checkpoint/6.1-Log-Records.md)
- ログマネージャ — セグメントファイルへの追記、フラッシュ、ロールオーバー、切り捨てを担う `LogManager` と、読み取り専用の `LogReader`。詳細は [6.2 ログマネージャ:追記・フラッシュ・切り捨て](6-WAL-and-Checkpoint/6.2-Log-Manager.md)
- チェックポイントプロトコル — BeginCheckpoint / FsmSnapshot / EndCheckpoint レコードの発行と、完了時の切り捨て境界の決定。詳細は [6.3 チェックポイントプロトコル](6-WAL-and-Checkpoint/6.3-Checkpoint.md)

## サブシステム図

```mermaid
flowchart TD
    TX["トランザクション実行層"] -->|"LogRecord を組み立てる"| ENC["encode_log_record src/wal/log_record.hpp"]
    ENC -->|"符号化済みバイト列"| APP["LogManager append src/wal/log_manager.hpp"]
    APP -->|"メモリ内バッファ 256 KiB"| FLU["LogManager flush_up_to"]
    FLU -->|"書き込みと同期"| SEG["セグメントファイル .wal.NNNNNNNNNN"]
    CKPT["チェックポイントプロトコル"] -->|"FsmSnapshot と EndCheckpoint を追記"| APP
    CKPT -->|"切り捨て境界"| TRUNC["LogManager truncate_below"]
    TRUNC -->|"封印済みセグメントを削除"| SEG
    SEG -->|"LogReader open と Scanner"| DEC["decode_log_record src/wal/log_record.hpp"]
    DEC -->|"復号済みレコード"| REC["リカバリ"]
```

## データフロー

1. 変更を加える側が `LogRecord` を組み立て、`src/wal/log_record.hpp:encode_log_record` が全長と末尾の CRC-32C を埋めてバイト列化します。
2. `src/wal/log_manager.hpp:LogManager::append` がレコードをバッファへコピーし、その開始オフセットである LSN を返します。現在のセグメントの残量に収まらないレコードは、セグメント末尾までのゼロパディングの後ろに置かれ、次セグメントの先頭バイトから始まります。
3. コミット経路が `src/wal/log_manager.hpp:LogManager::flush_up_to` をコミットレコードの終端 LSN で呼び、バッファ済みの接頭辞を書き出して現在のセグメントファイルを同期します。封印済みセグメントはロールオーバー時に同期済みのため、同期対象は現在のセグメントだけです。
4. セグメントが満杯になると `src/wal/log_manager.hpp:LogManager::pad_and_roll_locked` と `src/wal/log_manager.hpp:LogManager::roll_segment_locked` が現在のセグメントを同期して閉じ、次セグメントを作成します(ディレクトリ同期を含む)。
5. チェックポイントは FsmSnapshot チャンクと、ATT/DPT スナップショットを含む EndCheckpoint レコードを追記し、完了時に `src/wal/log_manager.hpp:LogManager::truncate_below` で境界以下の封印済みセグメントを削除します。削除に先立ち、`src/wal/log_manager.hpp:LogManager::log_start_for_bound` が予測する新しいログ開始 LSN がメタページへ公開されます。
6. リカバリは `src/wal/log_manager.hpp:LogReader::open` でセグメント集合をスナップショットし、`src/wal/log_manager.hpp:LogReader::scanner_from` から `src/wal/log_record.hpp:decode_log_record` でレコードを順に復号します。個別レコードへのランダムアクセスには `src/wal/log_manager.hpp:read_record_at` を使います。

```mermaid
sequenceDiagram
    participant TX as "コミット経路"
    participant LM as "LogManager"
    participant SEG as "セグメントファイル"
    TX->>LM: append で更新レコードを追記し LSN を受け取る
    TX->>LM: append でコミットレコードを追記する
    TX->>LM: flush_up_to をコミットレコードの終端 LSN で呼ぶ
    LM->>SEG: バッファ済みの接頭辞を書き出す
    LM->>SEG: 現在のセグメントを同期する
    LM-->>TX: 耐久化完了を返す
```

## 共有データ型

レコード種別は `src/wal/log_record.hpp:LogRecordType` で定義される 10 種です。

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

すべてのレコードは単一の構造体 `src/wal/log_record.hpp:LogRecord` で表され、種別ごとに使うボディフィールドが変わります。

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

不変条件は次のとおりです。`prev_lsn` は同一トランザクションの前レコードへの鎖で、初回レコードでは 0 です。Update と CLR の `spans` はオフセット昇順で重ならず、Update は最低 1 つのスパンを運びます。`tx_id` はチェックポイントレコードとシステムレコードでは 0 です。固定部は全長 4 バイト、種別 1 バイト、トランザクション ID 8 バイト、prev LSN 8 バイト、末尾 CRC 4 バイトで、最小レコード長は `kLogRecordMinSize` = 25 バイトです。

ログマネージャの水位は `src/wal/log_manager.hpp:LogManager::Watermarks` に集約され、常に `log_start <= flushed <= written <= next` を満たします。

```cpp
    struct Watermarks {
        Lsn next;
        Lsn written;
        Lsn flushed;
        Lsn log_start;
    };
```

## 主要な設計判断

- **レコードはセグメントをまたがない。** 収まらない場合はゼロパディングでセグメントを閉じ、1 セグメントより大きいレコードは追記時に `Error::InvalidArgument` で拒否します。既定のセグメントサイズは `kDefaultWalSegmentSize` = 16 MiB です。
- **最初の失敗でログは毒される。** 書き込みまたは同期が一度失敗すると sticky error がラッチされ、以降の追記とフラッシュはすべて即座に失敗します。バイトストリームに穴が空いた以上、後続レコードは信用できないためです。復旧は `Db::open` のリカバリだけです。
- **切り捨てはチェックポイント完了時にだけ起きます。** `truncate_below` が削除するのは、終端オフセットが min(境界, `flushed_lsn`) 以下の封印済みセグメントだけで、現在のセグメントと未フラッシュのバイトは決して消しません。メタページへの新しいログ開始 LSN の公開が、セグメント削除より必ず先行します。
- **構造的欠陥は torn tail として扱われます。** 短すぎるスパン、不可能な全長、CRC 不一致、未知の種別などはすべて `Error::Corrupt` となり、リカバリのスキャナはそこを有効ストリームの終端とみなします。未書き込みのパディング領域はゼロとして読まれ、CRC 保護によりレコードと誤認されることはありません。

Sources:

- `src/wal/log_record.hpp`
- `src/wal/log_manager.hpp`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
