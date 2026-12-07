# 共通基盤

<details>
<summary>関連ソースファイル</summary>

- [`src/common/config.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/common/config.hpp)
- [`src/common/text_log.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/common/text_log.hpp)
- [`src/core/jomodb.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/jomodb.cpp)

</details>

共通基盤は、`src/common/` に置かれた横断的な部品の集まりです。データベース本体の処理(ツリー、WAL、リカバリ)には属さず、それら全員が使う「語彙」と道具を提供します。中心は 2 つで、オープン時に設定ファイルを読み込んで検証する設定ローダ(`src/common/config.hpp` の `Config` と `load_config_for_database`)と、人間が読むための運用ログを書くテキストロガー(`src/common/text_log.hpp` の `TextLog`)です。加えて、ページやメタページのチェックサムに使う CRC32C(`src/common/crc32c.hpp` の `crc32c`)があります。

データの流れは一方向です。設定はオープン時にファイルから入り、`Config` として各コンポーネントへ配られ、実行中に再読み込みされることはありません。テキストログは逆向きで、各コンポーネントが発生したイベントを `TextLog` 経由でファイルへ書き出すだけで、読み戻されることは一切ありません。どちらもデータベースの耐久性には関与しません。

## コンポーネント

- [9.1 設定ファイルと検証](9-Common/9.1-Configuration.md) — `key = value` 形式の設定ファイルの文法、発見順序(明示パス → `<DBファイル>.conf` → 組み込みデフォルト)、未知キーや形式違いを起動エラーにする厳格な検証。`src/common/config.hpp:parse_config_text`、`src/common/config.hpp:load_config_for_database`。
- [9.2 CRC32Cチェックサム](9-Common/9.2-CRC32C.md) — テーブル駆動の CRC32C 実装 `src/common/crc32c.hpp:crc32c`。ページイメージやメタページの破損検出に使われます。
- [9.3 テキストログ](9-Common/9.3-Text-Log.md) — レベル付き・コンポーネントタグ付きの 1 行 1 イベント形式、サイズベースのローテーション、失敗してもデータベースを止めない劣化動作。`src/common/text_log.hpp:TextLog`。

## サブシステム図

```mermaid
flowchart TD
    HOST["ホストプログラム"]
    OPEN["src/core/jomodb.cpp Db::open"]
    CONFFILE["設定ファイル(.conf)"]
    LOAD["src/common/config.cpp load_config_for_database"]
    CFG["Config / LoadedConfig"]
    DBI["DbInner(各コンポーネント)"]
    TL["src/common/text_log.cpp TextLog"]
    LOGFILE["テキストログファイル"]
    CRC["src/common/crc32c.hpp crc32c"]
    PAGES["ページ / メタページ"]

    HOST -->|"Db::open を呼ぶ"| OPEN
    OPEN -->|"発見と読み込みを依頼"| LOAD
    CONFFILE -->|"key = value テキスト"| LOAD
    LOAD -->|"検証済みの設定"| CFG
    CFG -->|"オープン時に配布"| DBI
    CFG -->|"log.* キーを TextLogSettings へコピー"| TL
    DBI -->|"イベント(レベル, タグ, メッセージ)"| TL
    TL -->|"1 行 1 イベントで追記"| LOGFILE
    PAGES -->|"チェックサム計算と検証"| CRC
```

## データフロー

オープンから運用ログ出力までの主要な経路です。

1. ホストが `Db::open` を呼ぶと、データファイルを開く前に設定の発見が行われます。`src/core/jomodb.cpp` は `Options::config_path` が与えられていればそれを明示パスとして `src/common/config.hpp:load_config_for_database` に渡します。
2. `load_config_for_database` は発見順序どおりに解決します。(1) 明示パス、(2) DB ファイルの隣にある `<DBファイルパス>.conf`、(3) 組み込みデフォルトのみ、の順です。明示されたファイルが読めない場合は黙って無視せずエラーになります。
3. ファイルがあれば `src/common/config.hpp:parse_config_text` がテキストを検証します。未知のキー、重複したキー、形式の違う値はすべて起動エラーで、`ConfigError` のメッセージがファイル名と行番号を示します(例: `jomodb.db.conf:14: unknown key 'chekpoint.interval_seconds'`)。パースに失敗するとオープン自体が失敗し、半端なデータベースは作られません。
4. 公開経路では `Options::frame_count` がファイルの `frame_count` キーより優先され、読み込まれた `Config` に上書きされます。以後 `DbInner` が読むのはこの `Config` だけです。
5. `LoadedConfig`(設定本体と、読み元ファイルのパス)が `DbInner::open_existing` または `DbInner::create` に渡され、バッファプール、チェックポイント、真空引き、デッドロック検出などの各コンポーネントが自分のキーを参照します。読み元パスはテキストログに記録されます。
6. `DbInner` は `Config` の `log.*` キーを `src/common/text_log.hpp:TextLogSettings` にコピーして `TextLog` を構築します。`log.file` が空(デフォルト)ならロガーは無効で、ライブラリは一切出力しません。
7. 実行中、各コンポーネントは `src/common/text_log.hpp:TextLog::info` などのレベル別メソッドでイベントを渡します。`TextLog` は最小レベルでフィルタし、タイムスタンプ・レベル・コンポーネントタグ・メッセージを 1 行に整形して追記し、サイズ上限を超える前に `TextLog::rotate_locked` で世代を回します。

## 共有データ型

### `Config`(`src/common/config.hpp:Config`)

オープン時に確定し、全コンポーネントが参照する設定の全体です。デフォルト値付きのプレーンな struct で、デフォルト構築すると組み込みデフォルト(設計ドキュメント 00-overview の 4.4 節)になり、パースはその上からファイルに書かれたキーだけを上書きします。メンバー名はキー名のドットをアンダースコアに置換したものです。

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

重要なグループは次のとおりです。`frame_count` はバッファプールのフレーム数ですが、公開経路では `Options::frame_count` が優先されます。`storage_max_key_bytes` と `storage_max_value_bytes`(各 10 GB)がキーと値の上限で、公開ヘッダの `kMaxKeySize` / `kMaxValueSize` をオープン時に上書きします。`checkpoint_*`、`vacuum_*`、`scheduler_backoff_max_seconds` はスケジューラのトリガと作業量の上限、`deadlock_detection_interval_ms` と `tx_lock_wait_timeout_ms` はロック待ちの振る舞い、`memory_transaction_limit_bytes` は全トランザクションのメモリソフトリミットです。末尾の `log_*` がテキストログの設定です。不変条件として、`wal_segment_size_bytes` は作成時にのみ効き、既存データベースではメタページに記録された値が使われてこの値は無視されます。

### `LoadedConfig`(`src/common/config.hpp:LoadedConfig`)

発見の結果です。`config` が実効設定、`source` が実際に読んだファイルのパス(デフォルトのみで開いた場合は空)で、オープン時にテキストログへ読み元を記録するために使われます。

```cpp
struct LoadedConfig {
    Config config;
    std::string source;
};
```

### `TextLogLevel` と `TextLogSettings`(`src/common/text_log.hpp`)

`TextLogLevel` は順序付きの重大度で、行のレベルが設定された最小レベル以下なら書かれます(`kError` は常に出力され、`kDebug` は最も詳細な設定でのみ出力されます)。設定文字列との変換は `src/common/text_log.hpp:parse_text_log_level` が担い、範囲外の文字列は設定パース時に起動エラーになります。

```cpp
enum class TextLogLevel {
    kError = 0,
    kWarn = 1,
    kInfo = 2,
    kDebug = 3,
};
```

`TextLogSettings` は `Config` の `log.*` キーを写した、テキストロガー専用の設定です。意図的に `Config` 型そのものにはせず、`DbInner` が値をコピーして渡すことで、このコンポーネントを設定ローダへの依存から切り離しています。`max_files` はライブファイルを含む総数で、`file.1` から `file.(n-1)` までの世代を保持します。`Config::log_max_files` が `uint64_t` なのに対しこちらは `int` なので、コピー側で範囲内に丸める必要があります。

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

## 主要な設計判断

- **厳格さは仕様です。** 未知のキー、重複、形式違いはすべて起動エラーで、メッセージがファイルと行を示します。タイプミスしたキーを黙って無視すると、効いていない設定が効いたと運用者が思い込むためです(`src/common/config.hpp` 冒頭コメント)。
- **デフォルトの唯一の真実は `Config` 構造体です。** 同梱の `jomodb.conf` はデフォルトを再掲したものにすぎません。
- **テキストログは WAL ではありません。** 耐久性にもリカバリにも関与せず、読み戻されることもありません。データベースのオープン/終了、リカバリ要約、チェックポイントや真空引きの要約、デッドロックの犠牲者などを人が読むためのものです。
- **ログの失敗はデータベースを止めません。** `TextLog` のどのメソッドもエラーを返しません。ファイルを開けない・書けない・ローテーションに失敗した場合は一度だけ stderr に報告し、stderr 出力への劣化または行の破棄で続けます。
- **キーと値の内容はログに書きません。** DEBUG でも長さで述べるまでが規則です。ただし `TextLog` 自体は呼び出し側が組んだメッセージをそのまま書くため、この規則を守る責任は呼び出し側にあります。
- **設定はオープン時に一度だけ確定します。** 実行中の再読み込みはなく、`frame_count` のように公開 API の `Options` が優先する項目もあります。

Sources:

- src/common/config.hpp
- src/common/text_log.hpp
- src/core/jomodb.cpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
