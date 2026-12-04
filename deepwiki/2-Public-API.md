# 公開APIと利用方法

<details>
<summary>関連ソースファイル</summary>

- [`README.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/README.md)
- [`include/jomodb/jomodb.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/include/jomodb/jomodb.hpp)
- [`jomodb-design/07-public-api.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/07-public-api.md)

</details>

JomoDB の公開APIは、利用側が必要とする唯一のヘッダ `include/jomodb/jomodb.hpp` が公開する組み込みライブラリの表面である。データは `jomodb::Db` ハンドルを開くことで入り、`Db::begin` が発行する `jomodb::Tx` トランザクションを通じてのみ読み書きされる。すべての読み書きはトランザクション内で行われ、読み取りは MVCC スナップショットに対して、書き込みは待機付きの厳密な 2 相ロックのもとで実行される。失敗しうる呼び出しはすべて `std::expected<T, ErrorState>` を返し、期待される失敗を例外チャネルから排除する。契約の原典は `jomodb-design/07-public-api.md` で、拡張設計 `design-mvcc/` が食い違う箇所ではそちらが優先する(例: キーと値は任意のバイト列であり、サイズ上限は設定駆動で既定は各 10 GiB)。

利用の入口は 3 つある。通常のキー/値操作を行う `Db`/`Tx`、全体を扱うには大きすぎる値をチャンク単位で運ぶストリーミング API、そしてライブラリ利用の実例を示すサンプルアプリと対話型 REPL クライアントである。終了操作は `Db::shutdown` のみが公開されており、公開された `close` は存在しない。

## コンポーネント

- [2.1 Dbとトランザクションの基本API](2-Public-API/2.1-Db-and-Transaction-API.md) — `Db::open` / `Db::open_with_options` / `Db::shutdown` と、`Tx::put` / `Tx::get` / `Tx::delete_` / `Tx::scan_range` / `Tx::commit` / `Tx::rollback` の基本操作、エラー分類とスレッド安全性の契約。
- [2.2 ストリーミングAPI](2-Public-API/2.2-Streaming-API.md) — `Tx::stream_put` / `Tx::stream_get` / `Tx::stream_scan_range` が返す `PutStream` / `GetStream` / `ScanStream` による、チャンク単位の値の書き込み・読み取り・範囲走査。
- [2.3 サンプルアプリとREPLクライアント](2-Public-API/2.3-Sample-App-and-REPL.md) — ライブラリ利用例の `app-sample/` と、コマンドセッションで操作する `jomodb-cli` REPL(`begin`、`put`、`get`、`del`、`scan`、`commit`、`rollback`、`help`、`quit`)。

## サブシステム図

```mermaid
flowchart TD
    APP["利用側プログラム"]
    REPL["jomodb-cli REPL src/cli"]
    SAMPLE["app-sample サンプルプログラム"]
    HDR["公開ヘッダ include/jomodb/jomodb.hpp"]
    DB["jomodb::Db ハンドル"]
    TX["jomodb::Tx トランザクション"]
    STREAM["PutStream / GetStream / ScanStream"]
    ENGINE["コアエンジン src/core と src/tx"]
    STORAGE["ストレージ層と B-link ツリー"]
    WAL["WAL とリカバリ src/wal と src/recovery"]

    APP -->|"Db::open と Db::begin"| HDR
    SAMPLE -->|"リンクして利用"| HDR
    REPL -->|"コマンドを Tx 操作へ変換"| TX
    HDR --> DB
    DB -->|"begin で Tx を発行"| TX
    TX -->|"stream_put / stream_get / stream_scan_range"| STREAM
    TX -->|"put / get / scan_range / commit"| ENGINE
    STREAM -->|"チャンク単位の読み書き"| ENGINE
    ENGINE --> STORAGE
    ENGINE -->|"Commit / Abort レコード"| WAL
```

## データフロー

典型的な利用経路は次のとおりである。

1. 利用側は `include/jomodb/jomodb.hpp:Db::open` でデータベースを開く。ファイルが無ければ作成し、あればリカバリを実行してから開く。バッファプールサイズや設定ファイルパスを指定する場合は `include/jomodb/jomodb.hpp:Db::open_with_options` と `include/jomodb/jomodb.hpp:Options` を使う。
2. `include/jomodb/jomodb.hpp:Db::begin` が現在の MVCC スナップショットを刻印した `Tx` を発行する。`Db` はコピー可能なハンドルで、スレッド間で共有できる。
3. 読み取りは `include/jomodb/jomodb.hpp:Tx::get` と `include/jomodb/jomodb.hpp:Tx::scan_range` がスナップショットに対して行い、キーロックを取らず、ロック競合でブロックすることもない。`scan_range` は `start <= key < end` のエントリを昇順に返し、空の `end` は上限なしを意味する。
4. 書き込みは `include/jomodb/jomodb.hpp:Tx::put` と `include/jomodb/jomodb.hpp:Tx::delete_` がキーの排他ロックを取り、他トランザクションが保持していれば待機する。デッドロックの犠牲者になるか待機がタイムアウトすると、トランザクションはロールバックされ `Error::TxAborted` が返る。
5. 大きな値は `include/jomodb/jomodb.hpp:Tx::stream_put` が開く `PutStream` にチャンクを供給し、`PutStream::finish` で `put` と同じ意味論でステージングする。読み側は `include/jomodb/jomodb.hpp:Tx::stream_get` と `include/jomodb/jomodb.hpp:Tx::stream_scan_range` が順次読みを提供する。1 つのトランザクションで同時に開けるストリームは 1 つだけである。
6. `include/jomodb/jomodb.hpp:Tx::commit` は Commit レコードを追加し、その先まで WAL をフラッシュした時点(耐久性の確定点)でロックを解放する。`include/jomodb/jomodb.hpp:Tx::rollback` は Abort レコードを追加し、書き込み集合を取り消してロックを解放する。生存中の `Tx` を破棄してもロールバックされる。
7. 終了は `include/jomodb/jomodb.hpp:Db::shutdown` が担う。新規トランザクションを拒否し、バックグラウンドスケジューラを止め、活動中のトランザクションをすべて中断し、最終チェックポイントを取ってファイルを閉じる。成功時は冪等で、失敗時はファイルを開いたまま再試行できる。

```mermaid
sequenceDiagram
    participant App as "利用側プログラム"
    participant Db as "jomodb::Db"
    participant Tx as "jomodb::Tx"
    participant Core as "コアエンジンと WAL"
    App ->> Db: "open(filepath)"
    App ->> Db: "begin()"
    Db -->> App: "Tx ハンドル"
    App ->> Tx: "put(key, value)"
    Tx ->> Core: "排他ロックを取得し書き込みをステージング"
    App ->> Tx: "get(key)"
    Tx ->> Core: "スナップショット読み取り"
    Core -->> Tx: "値のコピー"
    App ->> Tx: "commit()"
    Tx ->> Core: "Commit レコード追加と WAL フラッシュ"
    Core -->> App: "耐久性が確定しロック解放"
    App ->> Db: "shutdown()"
```

## 共有データ型

API の「語彙」は、失敗を表す `Error` と `ErrorState`、開く際の `Options`、範囲走査の結果要素 `Entry` の 4 つが中心である。いずれも `include/jomodb/jomodb.hpp` で定義される。

エラー分類は単一の `enum class` で、各列挙子が旧来のリターンコードのちょうど 1 つに対応する(`include/jomodb/jomodb.hpp:Error`)。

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

`ErrorState` は分類コードと、`Error::Io` の背後にある OS エラーを対で保持する。これにより OS エラーを 1 つの列挙子に潰しても診断情報が失われない(`include/jomodb/jomodb.hpp:ErrorState`)。

```cpp
struct ErrorState {
    Error error;
    std::error_code os_error{};  // empty unless error == Error::Io
};
```

`Options` はデフォルトメンバ初期化子を持つ平坦な struct で、`Db::open` はその既定値を使う。`frame_count` がバッファプールサイズ、`config_path` が明示的な設定ファイルパスである。空の `config_path` は「データベースファイルの隣の `.conf` があればそれを使い、無ければコンパイル時既定値」という解決規則を意味する(`include/jomodb/jomodb.hpp:Options`)。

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

`Entry` は `Tx::scan_range` の結果 1 件で、キーと値の所有コピーを保持する。返却オブジェクトがページメモリを別名参照することはなく、呼び出し側は後続の操作をまたいで結果を保持できる(`include/jomodb/jomodb.hpp:Entry`)。

```cpp
struct Entry {
    std::string key;
    std::vector<std::byte> value;
};
```

## 主要な設計判断

- **戻り値は `std::expected<T, ErrorState>` に統一**(決定 D11)。成功と `Error::NotFound`、および引数検証エラー(`InvalidArgument`、`KeyTooLarge`、`ValueTooLarge`)だけがトランザクションを活動状態のまま残し、それ以外のエラーを `Tx` メソッドから受けたら呼び出し側は新しいトランザクションを開始しなければならない。
- **`Db` はスレッドセーフ、`Tx` はスレッドセーフではない**。`Db` のメンバ関数はすべて `const` で内部状態を共有するコピー可能ハンドルであり、並行性の単位は互いに独立した `Tx` オブジェクトである。`Tx` はムーブのみ可能で、コピーは削除されている。
- **終了操作は `Db::shutdown` のみ**(決定 D17)。公開された `close` は無い。最後のハンドルが `shutdown` なしに破棄された場合は、内部のクローズ手順がベストエフォートで実行され、エラーは破棄される。
- **読み取りはロックを取らない**。`get` と `scan_range` は `begin` 時点のスナップショットを読むため再現可能で、汚れたデータを決して読まない。一方、書き込みは厳密 2PL で、分離レベルはスナップショット分離であり、書き込みスキューは仕様として許容される。
- **空の値は合法で、欠落したキーとは別物である**。存在するキーに空の値を読むと長さ 0 のベクタが成功として返り、存在しないキーは `Error::NotFound` になる。
- **サイズ上限は設定駆動**。`kMaxKeySize` と `kMaxValueSize`(各 10 GiB)はコンパイル時の既定値であり、実効上限は開く際に設定ファイル(`storage.max_key_bytes` / `storage.max_value_bytes`)で上書きされる。

Sources:

- `README.md`
- `include/jomodb/jomodb.hpp`
- `jomodb-design/07-public-api.md`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
