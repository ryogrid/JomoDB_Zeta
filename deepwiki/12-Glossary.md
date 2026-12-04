# 用語集

<details>
<summary>関連ソースファイル</summary>

- [`README.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/README.md)
- [`design-mvcc/00-overview.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/00-overview.md)
- [`include/jomodb/jomodb.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/include/jomodb/jomodb.hpp)
- [`jomodb-design/00-overview-and-requirements.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/00-overview-and-requirements.md)

</details>

このページは、JomoDB の設計ドキュメントと公開ヘッダに現れる専門用語のうち、他の Wiki ページを読む前提になるものを一箇所に集めたリファレンスである。用語の意味は2つの設計セット — 原設計の `jomodb-design/` と拡張設計の `design-mvcc/` — のどちらに基づくかで変わる場合があり、その場合は現行の意味(`design-mvcc/` が優先される)を主に記し、旧設計での意味との差異を明記する。システム全体の位置づけは [1 概要](1-Overview.md)、公開 API の詳細は [2 公開APIと利用方法](2-Public-API.md) を参照。

## 責務

- ページ、フレーム、ラッチ、ロックなど、ストレージ層と並行性制御の基礎語彙を正確に区別して定義する。
- MVCC、スナップショット、バージョン、バキュームなど、拡張設計(`design-mvcc/`)で導入・変更された概念の現行の意味を示す。
- LSN、WAL ルール、チェックポイント、FPI、CLR など、ARIES リカバリに関わる用語の相互関係を示す。
- 公開ヘッダ `include/jomodb/jomodb.hpp:Error` が定めるエラー分類と、サイズ上限などの定数の意味を参照できるようにする。
- 旧設計から意味が変わった用語(キー、LSN、ロックの待ち方など)について、どちらの意味が現行かを明示する。

## 処理フロー

用語同士の関係は、1つのトランザクションが辿る実行経路に沿って読むと把握しやすい。以下の図は `Db::begin` から `Tx::commit` までの流れに、各段階で関係する用語を対応づけたものである。

```mermaid
flowchart TD
    A["Db::begin スナップショットを刻印"] --> B["Tx::get スナップショット読み取り"]
    A --> C["Tx::put 排他ロックを取得"]
    C --> D{"ロック競合あり"}
    D -->|"待機する"| E["待ち行列とデッドロック検出"]
    E -->|"犠牲者またはタイムアウト"| F["Error::TxAborted ロールバック"]
    D -->|"競合なし"| G["バージョンを作成し WAL へ記録"]
    B --> H["Tx::commit"]
    G --> H
    H --> I["Commit レコード追記と WAL フラッシュ"]
    I --> J["ロックをすべて解放"]
    J --> K["チェックポイントとバキュームは背景処理"]
```

読み取りはロックを取らないため `Tx::get` は待ち行列を経由しない(`include/jomodb/jomodb.hpp:Tx::get`)。書き込みは `Tx::put` がキーの排他ロックを取り、競合時はデッドロック検出の対象になる(`include/jomodb/jomodb.hpp:Tx::put`)。耐久性の確定点はデータページの書き戻しではなく、Commit レコードを越えるまでの WAL フラッシュである(`include/jomodb/jomodb.hpp:Tx::commit`)。

## 主要ファイル

| ファイル | 役割 |
|---|---|
| `README.md` | 現行実装の概要。用語の使われ方の最新状態(API 概要、設定、ファイル構成)を提示する |
| `design-mvcc/00-overview.md` | 拡張設計の入口。コンポーネントマップ、設定キー一覧、スケジューラの用語を定義する |
| `include/jomodb/jomodb.hpp` | 公開 API の唯一のヘッダ。`include/jomodb/jomodb.hpp:Error`、`include/jomodb/jomodb.hpp:Options`、`include/jomodb/jomodb.hpp:Tx` などの用語の規範的定義 |
| `jomodb-design/00-overview-and-requirements.md` | 原設計の要件と用語集(第4節)。ページ、フレーム、ラッチ、LSN などの基礎語彙の出所。ただし一部は拡張設計で上書きされている |

## 公開 API / エントリポイント

用語として参照される主な公開シグネチャ(`include/jomodb/jomodb.hpp` より)。

- `Db::open(std::string_view filepath)` / `Db::open_with_options(std::string_view filepath, const Options& options)` — データベースファイルが無ければ作成し、有れば開いてリカバリを実行する。
- `Db::begin() const` — 現在の MVCC スナップショットを刻印した新しいトランザクションを開始する。
- `Tx::put(std::string_view key, std::span<const std::byte> val)` / `Tx::get(std::string_view key)` / `Tx::delete_(std::string_view key)` / `Tx::scan_range(std::string_view start, std::string_view end)` — 基本操作。`delete_` の末尾のアンダースコアは `delete` が C++ キーワードであるため(決定 D14)。
- `Tx::stream_put` / `Tx::stream_get` / `Tx::stream_scan_range` — 大きな値をチャンク単位で扱うストリーミング形式(`design-mvcc/08-streaming-api.md`)。
- `Tx::commit()` / `Tx::rollback()` — コミットは Commit レコードの追記と WAL フラッシュが耐久点、ロールバックは Abort レコードの追記と書き込み集合のアンドゥを行う。
- `Db::shutdown() const` — 唯一の公開終了操作。新しいトランザクションを拒否し、背景スケジューラを止め、活動中トランザクションを中断し、最終チェックポイントを取ってファイルを閉じる。

## 主要データ構造

用語集の観点から中心になるのは、公開ヘッダが定めるエラー分類とそのペイロード、およびオープン時オプションである。

エラー分類は単一の列挙型で、旧来のリターンコード1つひとつに対応する(`include/jomodb/jomodb.hpp:Error`)。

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

各列挙子の意味はコメントのとおりで、特に区別すべき点は次のとおり。`NotFound` と検証系エラー(`InvalidArgument`、`KeyTooLarge`、`ValueTooLarge`)ではトランザクションは継続する。一方 `TxAborted`(デッドロックの犠牲者、またはロック待ちタイムアウト)と `BufferFull`(退避可能なフレームが無い)は、トランザクションがすでにロールバックされたことを表す。

すべての失敗可能な呼び出しは `ErrorState` をエラー側に持つ `std::expected<T, ErrorState>` を返す(`include/jomodb/jomodb.hpp:ErrorState`)。

```cpp
struct ErrorState {
    Error error;
    std::error_code os_error{};  // empty unless error == Error::Io
};
```

`error` が分類コード、`os_error` は `Error::Io` の背後にある OS エラーを保持し、それ以外のコードでは空である。この2フィールドの組が「分類は一様に、OS 固有の詳細も失わない」という不変条件を担う。

オープン時オプション(`include/jomodb/jomodb.hpp:Options`)はデフォルトメンバ初期化子を持つ素の構造体で、`Db::open` はデフォルト値を使う。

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

`frame_count` はバッファプールのフレーム数で、公開オープン経路では設定ファイルの同名キーより優先される。`config_path` が空なら DB ファイル隣の `<db file path>.conf` が、無ければコンパイル時デフォルトが使われる。

スキャン結果の1要素(`include/jomodb/jomodb.hpp:Entry`)は所有権を持つキー/値のコピーである。

```cpp
struct Entry {
    std::string key;
    std::vector<std::byte> value;
};
```

## 内部構造

用語を領域ごとに整理する。

### ページとストレージ

| 用語 | 意味 |
|---|---|
| ページ (Page) | DB ファイルの固定 4 KiB ブロック。I/O、バッファプール管理、B-link ツリーノードの単位 |
| PageID | ページの識別子(`std::uint64_t`)。DB ファイル内のインデックスで、ページ `n` はバイト範囲 `[n * 4096, (n + 1) * 4096)` を占める |
| フレーム (Frame) | バッファプールのスロット。キャッシュしたページ1つ、ピン数、ダーティフラグ、ページラッチを保持する |
| Clock (クロック退避) | バッファプールの犠牲者選択アルゴリズム。`frame_count`(デフォルト `include/jomodb/jomodb.hpp:kDefaultFrameCount` = 1024 フレーム)がプールサイズを決める |
| ラッチ (Latch) | ページ単位の短期読み書きロック。1つのツリー操作ステップの間だけ保持され、トランザクション全体では保持されない。フレームのラッチは `std::shared_mutex` |
| メタページ (Meta page) | DB ファイル内の固定ページ。再起動証明 — リカバリ開始 LSN、次回トランザクション ID、チェックポイント簿記、チェックサム — を保持する。A/B 2面を交互に書き、各世代が CRC で保護される |
| FSM (Free Space Map) | ページごとの再利用可能容量を追跡するインメモリの派生状態。チェックポイント時に FsmSnapshot レコードとして WAL にスナップショットされ、オープン時に到達可能性ウォークで再導出される |
| オーバーフロー (Overflow) | リーフセルに収まらないキー/値を保持するページ連鎖。セルが連鎖を参照する。大きなキーは格納済みプレフィックスと連鎖で索引付けされる |

### トランザクションと並行性制御

| 用語 | 意味 |
|---|---|
| ロック (Lock) | ロックマネージャが与える、キー単位・トランザクション期間の共有/排他ロック。ラッチとは別機構で、ラッチが物理的なページ構造を守るのに対し、ロックはトランザクションの分離性を提供する |
| 厳密2相ロック (Strict 2PL) | 書き込み側の規律。すべてのロックをトランザクション終了まで保持する。現行設計では待ちありに変更された(旧設計は SS2PL-NoWait) |
| MVCC | 多版並行性制御。各キーがバージョンの連鎖を持ち、読み取りはスナップショット時点で見える版を読む |
| スナップショット (Snapshot) | トランザクション開始時点の最後のコミットタイムスタンプで固定された読み取り視点。読み取りは再現可能で、ダーティリードは起きない |
| スナップショット分離 (Snapshot Isolation) | 現行設計が提供する分離レベル。並行トランザクション同士のライトスキュー(write skew)は起こり得て、設計として受け入れ・文書化されている |
| バージョン (Version) | キーの1つの版。作成トランザクションと結びつき、リーフ内のバージョンセル列として、古い版はオーバーフローバッチへこぼれて保持される |
| 待ち行列とデッドロック検出 | 競合するロック要求は条件変数で待機する。デッドロック検出器は待ち行列が含意する wait-for グラフの閉路を断ち、犠牲者(aborted victim)を選んで中断する。ロック待ちタイムアウト(`tx.lock_wait_timeout_ms`、デフォルト 5000 ミリ秒)でも中断される |
| バキューム (Vacuum) | どの活動中スナップショットからも見えない死んだバージョンを回収し、空いたページを FSM に戻す処理。背景スケジューラが実行する |
| メモリ上限とスピル (Spill) | 段階的書き込み(staged writes)は全活動中トランザクション合計のソフト上限(デフォルト 256 MiB、`memory.transaction_limit_bytes`)に課金される。収まらないペイロードはトランザクションごとのスピルファイル `filepath.spill.<txid>` に段階付けされ、メモリ不足だけではトランザクションは失敗しない。スピル対象は 1 MiB 以上のペイロードのみ |

### WAL とリカバリ

| 用語 | 意味 |
|---|---|
| WAL | 先行書き込みログ。更新レコードは、対応するデータページが DB ファイルへ到達する前にログへ書かれる |
| LSN | ログシーケンス番号。現行設計では WAL セグメントファイル列が連結する論理ストリーム内のバイトオフセット(旧設計では単一 WAL ファイル内のバイトオフセットだった) |
| WAL ルール | ダーティページは、そのページの LSN まで WAL がフラッシュされた後にのみ DB ファイルへ書ける |
| Steal / No-force | バッファプールは未コミットトランザクションが汚したページを書き出してよく(steal)、コミットはデータページを DB ファイルへ強制しない(no-force)。このためリカバリにはアンドゥとリドゥの両方が要る |
| ARIES | リカバリ方式。分析(ATT/DPT の構築)、リドゥ、アンドゥの3相からなる |
| ATT / DPT | アクティブトランザクションテーブル / ダーティページテーブル。分析相がチェックポイント記録から構築する表 |
| FPI (Full Page Image) | チェックポイント以降に初めて変更されたページについて WAL に書かれるページ全体のイメージ |
| CLR (Compensation Log Record) | アンドゥの過程で書かれる補償ログレコード。アンドゥ自体が再起動後に再アンドゥされないための記録 |
| チェックポイント (Checkpoint) | ファジー方式 — 前景処理を止めずに実行され、ATT と DPT を記録する。完了後に不要になったログ接頭辞は切り捨て(truncation)される |
| 高速再起動 (Fast restart) | メタページが再起動点を保持するため、クリーンに終了した DB はチェックポイント記録1件の検証で再開でき、クラッシュ後も保持されたログ末尾だけを読む。ログ全体を offset 0 から走査することはない |
| テキストログ (Text log) | 人間可読の運用ログ。WAL とは別物で、耐久性にもリカバリにも関与せず、読み戻されることもない。デフォルト無効で `log.*` 設定キーで有効化する |

### API と設定

| 用語 | 意味 |
|---|---|
| `Db` ハンドル | 共有内部状態(`DbInner`)への小さなコピー可能なハンドル。全メンバ関数が const かつスレッドセーフで、スレッド間で共有できる |
| `Tx` | トランザクションの単位。move-only でスレッドセーフではない。異なる `Tx` オブジェクトが並列実行の単位。活動中のまま破棄するとロールバックされる |
| `DbInner` | `Db` ハンドルの背後の共有内部状態。すべてのコンポーネント、オープン/シャットダウンプロトコル、スケジューラスレッドを所有する |
| スケジューラ (Scheduler) | `Db` ごとに1つの背景スレッド。チェックポイント、バキューム、デッドロックスイープの各タスクを設定された時間・作業量トリガーで直列に実行する |
| 設定ファイル | オープン時に読まれる平坦な `key = value` ファイル。明示パス、DB ファイル隣の `<db file path>.conf`、コンパイル時デフォルトの順に探索される。未知または不正なキーはファイル名と行番号を挙げる起動時エラーになる |
| ストリーム (Stream) | `PutStream` / `GetStream` / `ScanStream`。全体を保持できない値を呼び出し側サイズのチャンクで扱う形式。1トランザクションにつき同時に開けるストリームは最大1つ |

## エッジケースと不変条件

- **キーと値の上限**: キーと値は任意のバイト列で、それぞれ設定駆動の上限(デフォルト各 10 GiB)まで。コンパイル時デフォルトは `include/jomodb/jomodb.hpp:kMaxKeySize` と `include/jomodb/jomodb.hpp:kMaxValueSize`(いずれも 10,737,418,240 バイト)で、設定キー `storage.max_key_bytes` / `storage.max_value_bytes` がオープン時に上書きする。空の値は合法で、存在しないキーとは区別される。空のキーは拒否される(`Error::InvalidArgument`)。
- **旧設計との意味の相違**: 旧設計ではキーは UTF-8 文字列とされた(R12)が、現行設計ではキーへのエンコーディング要件は無く、バイト順の辞書式比較が順序規則である。また旧設計の R8/R9(ログは切り捨てない、チェックポイントなし)と SS2PL-NoWait は拡張設計で明示的に置き換えられた。2つの設計セットが矛盾する場合、`design-mvcc/` が勝つ。
- **ライトスキューの許容**: スナップショット分離は直列化可能性ではない。互いの書き込みで変わっていたはずのスナップショットを読み合った2つのトランザクションが、両方ともコミットし得る。これは欠陥ではなく `design-mvcc/01-mvcc-2pl.md` に文書化された意味論である。
- **バージョン数の無上限**: 1つのキーが保持できるバージョン数にページ形状由来の上限はない。リーフ内のバージョン区画が配置予算を越えると最古の版がオーバーフローバッチへこぼれるため、ホットなキーも無期限に更新できる。したがって `Error::BufferFull` はバッファプール自体の枯渇だけを意味する。
- **破損ページの扱い**: 電源断で torn になったページは、保持された WAL に対応する FPI が残っている場合にのみオープン時に修復される。無ければデータを捏造せず、破損エラーでオープンは失敗する。
- **1プロセス原則**: 1つの `Db` は1プロセス専用。DB ファイルは他プロセスに対してロックされず、同じデータベースを2プロセスから開くことは設計の範囲外である。
- **WAL の毒性 (poison)**: WAL 書き込みが一度失敗すると、その `Db` は再オープンまで `begin()` から `Error::Io` を返し続ける。スケジューラも WAL 依存タスクの試行を止める。

より詳しい文脈は [3 コアエンジン](3-Core-Engine.md)、[6 トランザクションと並行性制御](6-Concurrency-Control.md)、[7 WALとリカバリ](7-WAL-and-Recovery.md)、[8 バックグラウンド処理](8-Background-Processing.md)、[9 共通基盤と設定](9-Common-Foundations.md) の各ページを参照。

Sources:
- README.md
- design-mvcc/00-overview.md
- include/jomodb/jomodb.hpp
- jomodb-design/00-overview-and-requirements.md

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
