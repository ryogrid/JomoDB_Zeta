# 共通基盤と設定

<details>
<summary>関連ソースファイル</summary>

- [`jomodb.conf`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb.conf)
- [`src/common/config.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/common/config.hpp)
- [`src/common/crc32c.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/common/crc32c.hpp)
- [`src/common/text_log.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/common/text_log.hpp)

</details>

共通基盤は、エンジンの各層が共有する小さな部品の集まりです。中心は `src/common/` にある 3 つで、データベースを開くときに読み込まれる設定(`src/common/config.hpp:Config`)、人間向けの運用ログを書くテキストログ(`src/common/text_log.hpp:TextLog`)、ページや WAL レコードのチェックサムに使う CRC-32C(`src/common/crc32c.hpp:Crc32c`)です。いずれも他の共通部品への依存を持たず、ストレージ層・WAL・コアエンジンから一方的に使われる末端の部品として設計されています。

流れとしては、設定が「入り口」です。オープン時に設定ファイルが発見・解釈され、確定した `Config` がバッファプール、チェックポイント、vacuum、デッドロック検出、メモリ上限といった各サブシステムのパラメータになります。テキストログはその逆で「出口」であり、オープン、リカバリ、チェックポイントなどのイベントが文字列として流れ出ますが、内容が読み戻されることは決してありません。CRC32C はそのどちらでもなく、ページイメージと WAL レコードの書き込み・検証のたびに呼ばれる純粋な計算です。

## コンポーネント

- [9.1 設定ファイル(jomodb.conf)](9-Common-Foundations/9.1-Configuration.md) — `key = value` 形式の設定ファイルの文法、発見順序(明示パス → DB ファイル横の `<db>.conf` → コンパイル時デフォルト)、未知キーや重複を起動エラーにする厳格な解釈を扱います。
- [9.2 テキストログとCRC32C](9-Common-Foundations/9.2-Text-Log-and-CRC.md) — 人間向け運用ログ `TextLog` の行形式・レベル・ローテーションと、テーブル駆動の CRC-32C 実装を扱います。

## サブシステム図

```mermaid
flowchart TD
    CONF["jomodb.conf / DB横の .conf ファイル"]
    LOAD["src/common/config.cpp: load_config_for_database"]
    CFG["src/common/config.hpp: Config"]
    OPEN["src/core/jomodb.cpp: Db::open"]
    INNER["src/core/db_inner.hpp: DbInner"]
    SUBSYS["バッファプール / チェックポイント / vacuum / デッドロック検出"]
    LOG["src/common/text_log.hpp: TextLog"]
    LOGFILE["テキストログファイル(ローテーション世代付き)"]
    CRC["src/common/crc32c.hpp: Crc32c / crc32c"]
    PAGE["src/storage/page.cpp / meta_page.cpp: ページチェックサム"]
    WALREC["src/wal/log_record.cpp: レコードCRC"]

    CONF -->|"オープン時に読む"| LOAD
    OPEN --> LOAD
    LOAD -->|"確定した設定"| CFG
    CFG --> INNER
    INNER -->|"パラメータとして配布"| SUBSYS
    INNER -->|"TextLogSettings へコピーして構築"| LOG
    SUBSYS -->|"イベント行を渡す"| LOG
    LOG -->|"追記(失敗してもDBは止めない)"| LOGFILE
    PAGE -->|"3スパンで増分計算"| CRC
    WALREC -->|"レコード全体のCRC"| CRC
```

## データフロー

1. **設定の発見と解釈**: `Db::open` が `src/core/jomodb.cpp:103` で `src/common/config.hpp:load_config_for_database` を呼びます。明示パスがあればそれを、なければ DB ファイル横の `<db file path>.conf` を読み、どちらも無ければコンパイル時デフォルトを使います。解釈は純粋関数 `src/common/config.hpp:parse_config_text` が担い、未知キー・重複キー・形式違いはファイル名と行番号を含むエラーでオープン自体を失敗させます。
2. **設定の配布**: 確定した `src/common/config.hpp:LoadedConfig` の `config` が `DbInner` に渡され、フレーム数、チェックポイント間隔、vacuum の閾値、ロック待ちタイムアウト、トランザクションのメモリ上限などとして各サブシステムに効きます。公開 API の `Options::frame_count` だけは設定ファイルより優先されます(`src/common/config.hpp:Config` の `frame_count` のコメント参照)。
3. **テキストログの構築**: `DbInner` は `log.*` キーを依存のない `src/common/text_log.hpp:TextLogSettings` にコピーし(`src/core/db_inner.cpp:text_log_settings`)、`TextLog` を構築します。`log.file` が空ならロガーは完全な no-op です。
4. **イベントの記録**: リカバリ、チェックポイント、vacuum、デッドロックなどのコンポーネントが `src/common/text_log.hpp:TextLog::info` などを呼ぶと、タイムスタンプ・レベル・コンポーネントタグ付きの 1 行がファイルへ追記され、サイズ上限を超える前にローテーションします。書き込みに失敗しても呼び出し側にエラーは返りません。
5. **チェックサムの計算**: ページ書き込み時は `src/storage/page.cpp` が `src/common/crc32c.hpp:Crc32c` にページを 3 スパン(チェックサム欄はゼロ 4 バイトとして)で与えてページ内に格納し、メタページは `src/storage/meta_page.cpp:crc32c`、WAL レコードは `src/wal/log_record.cpp:crc32c` で全体の CRC を付けます。読み取り側は同じ計算で検証します。

## 共有データ型

サブシステムの語彙は、設定を運ぶ `Config` と、テキストログ専用の設定 `TextLogSettings` です。どちらも「デフォルト値で初期化された素の struct」であり、デフォルト構築したものがそのままコンパイル時デフォルトを表します。

`src/common/config.hpp:Config`(定義をそのまま引用):

```cpp
struct Config {
    // Buffer pool frames (4 MiB at the default). Mirrors
    // `Options::frame_count`; on the public open path `Options`
    // takes precedence over this value (section 4.3).
    std::uint64_t frame_count = 1024;

    // Maximum size of a key, in bytes. The public header's
    // `kMaxKeySize` is the compiled-in default this value
    // overrides at open (section 1). A key too large for a leaf
    // cell is held in overflow storage (06-overflow-storage.md).
    std::uint64_t storage_max_key_bytes = 10'737'418'240;  // 10 GB
    // Maximum size of a value, in bytes. The public header's
    // `kMaxValueSize` is the compiled-in default this value
    // overrides at open (section 1). A value too large for a leaf
    // cell is held in overflow storage (06-overflow-storage.md).
    std::uint64_t storage_max_value_bytes = 10'737'418'240;  // 10 GB

    // Scheduler time trigger for checkpoints, in seconds.
    // 0 disables the time trigger.
    std::uint64_t checkpoint_interval_seconds = 300;
    // Scheduler workload trigger for checkpoints: run one once
    // this many WAL bytes have been appended since the last
    // completed checkpoint. 0 disables the workload trigger.
    std::uint64_t checkpoint_wal_threshold_bytes = 67'108'864;  // 64 MiB

    // Size of one WAL segment file (03 section 5.2). Creation-time
    // only: an existing database keeps the segment size recorded
    // in its meta page, and this value is then ignored.
    std::uint64_t wal_segment_size_bytes = 16'777'216;  // 16 MiB

    // Scheduler time trigger for vacuum, in seconds. 0 disables
    // the time trigger.
    std::uint64_t vacuum_interval_seconds = 600;
    // Scheduler workload trigger for vacuum: run it when the
    // estimated dead-version share of versioned entries reaches
    // this percent. 0 disables the workload trigger.
    std::uint64_t vacuum_dead_percent_threshold = 20;
    // Scheduler workload trigger for vacuum: run it once this
    // many committed deletes have accumulated since the last
    // vacuum round (05 section 6). 0 disables this trigger.
    std::uint64_t vacuum_delete_threshold = 10'000;
    // Vacuum work quantum: maximum number of pages one vacuum
    // round rewrites (05 section 6).
    std::uint64_t vacuum_max_pages = 64;
    // Vacuum work quantum: maximum duration of one vacuum round,
    // in milliseconds (05 section 6).
    std::uint64_t vacuum_max_ms = 25;

    // Cap for the scheduler's idle/failure backoff (section 6.3).
    std::uint64_t scheduler_backoff_max_seconds = 3600;

    // Period of the deadlock-sweep task (02-deadlock-detection.md).
    std::uint64_t deadlock_detection_interval_ms = 100;
    // Maximum time a lock request waits before its transaction is
    // aborted with a timeout. 0 means wait indefinitely (deadlock
    // detection still applies).
    std::uint64_t tx_lock_wait_timeout_ms = 5000;

    // Soft limit on the total memory charged to all live
    // transactions' staged writes and working state
    // (07-memory-limit-and-spill.md). Oversized staged payloads
    // spill to a per-transaction spill file instead of failing.
    // 0 disables the limit.
    std::uint64_t memory_transaction_limit_bytes = 268'435'456;  // 256 MiB

    // Path of the text log (section 5). Empty — the default —
    // disables the text log entirely. Relative paths are relative
    // to the working directory.
    std::string log_file;
    // Minimum level written to the text log: one of `error`,
    // `warn`, `info`, `debug`. Validated at parse time; any other
    // value is a startup error, like any other wrong-shaped value.
    std::string log_level = "info";
    // Rotate the text log before it grows past this size.
    std::uint64_t log_max_file_bytes = 16'777'216;  // 16 MiB
    // Number of rotated generations kept (`log.file.1` …
    // `log.file.4` plus the live file at the default).
    // Note: `TextLogSettings::max_files` is an `int`, so the
    // DbInner wiring that copies this value across must clamp it
    // to the `int` range rather than narrow it silently.
    std::uint64_t log_max_files = 5;
    // Also mirror every written text-log line to stderr
    // (development convenience).
    bool log_stderr = false;
};
```

不変条件は「メンバ名 = 設定キーのドットをアンダースコアに置き換えたもの」「単位はキー名(`_seconds`、`_ms`、`_bytes`)に埋め込む」という対応で、デフォルト値の唯一の真実はこの struct であり、同梱の `jomodb.conf` はそれをなぞった参照コピーにすぎません。`0` は多くのトリガ系キーで「そのトリガを無効化」を意味します。

`src/common/text_log.hpp:TextLogSettings`(定義をそのまま引用):

```cpp
struct TextLogSettings {
    // log.file: path of the text log. Empty (the default) disables
    // the text log entirely. Relative paths are relative to the
    // working directory.
    std::string file;
    // log.level: minimum level written.
    TextLogLevel min_level = TextLogLevel::kInfo;
    // log.max_file_bytes: rotate the text log before it grows past
    // this size.
    std::uint64_t max_file_bytes = 16 * 1024 * 1024;
    // log.max_files: total number of files kept, counting the live
    // file: the live file plus generations file.1 .. file.(n-1).
    int max_files = 5;
    // log.stderr: also mirror every written line to stderr
    // (a development convenience).
    bool mirror_stderr = false;
};
```

この型が `Config` と別に存在するのは意図的です。`DbInner` が `log.*` の値だけをコピーして渡すことで、`TextLog` は設定ローダへの依存を持たずに済みます。なお `Config::log_max_files` は `std::uint64_t`、`TextLogSettings::max_files` は `int` と型が違うため、コピー側で範囲にクランプする必要があります。

## 主要な設計判断

- **設定の厳格さは仕様**: 未知キー、重複キー、形式の違う値はすべて、ファイル名と行番号を名指しする起動エラーになります。タイポした設定が黙って無視され「効いているつもり」になる状態を許しません(`src/common/config.hpp` 冒頭コメント)。
- **テキストログは WAL ではない**: 耐久性にもリカバリにも関与せず、読み戻されることはありません。デフォルトは無効で、その場合ライブラリは一切出力しません。
- **ログの失敗は DB を止めない**: `TextLog` のメソッドはどれもエラーを返しません。ファイルを開けない・書けない場合は一度だけ stderr に報告し、stderr 出力へ縮退するか行を捨てます(`src/common/text_log.hpp` の Failure rule)。
- **キーと値の中身はログに書かない**: API 経由で書かれたキー/値は内容を記録せず、DEBUG でも長さだけです。この規則を強制するのは呼び出し側の責任で、`TextLog` 自身はキー/値を目にする作りになっていません。
- **CRC32C は手書きのテーブル駆動**: 標準ライブラリに CRC が無いため、反射多項式 `0x82F63B78` のテーブルを `constexpr` 関数で生成します(`src/common/crc32c.hpp:build_crc32c_table`)。テストベクタは `"123456789"` → `0xE3069283` です。
- **コメント除去は一様**: `#` は行のどこにあってもコメント開始であり、文字列値の中でも有効です。したがって文字列値に `#` を含めることはできません(`src/common/config.hpp` 冒頭コメント)。

Sources:

- `jomodb.conf`
- `src/common/config.hpp`
- `src/common/crc32c.hpp`
- `src/common/text_log.hpp`
- `src/core/db_inner.cpp`
- `src/core/jomodb.cpp`
- `src/storage/meta_page.cpp`
- `src/storage/page.cpp`
- `src/wal/log_record.cpp`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
