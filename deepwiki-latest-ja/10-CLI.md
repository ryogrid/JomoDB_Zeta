# 対話型CLI(REPL)

<details>
<summary>関連ソースファイル</summary>

- [`src/cli/main.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/cli/main.cpp)
- [`src/core/jomodb.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/core/jomodb.cpp)
- [`include/jomodb/jomodb.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/include/jomodb/jomodb.hpp)

</details>

`jomodb-cli` は、組み込みライブラリ JomoDB を端末やスクリプトから操作するための単一スレッドの read-eval-print ループ(REPL)クライアントである。データベースを 1 つだけ開き、アクティブなトランザクションを最大 1 つだけ保持しながら、`begin` / `put` / `get` / `del` / `scan` / `commit` / `rollback` といった行単位のコマンドを公開 API(`Db` / `Tx`)の呼び出しに変換し、結果やエラーを決まった書式で標準出力に印字する。行編集ライブラリは使わず `std::getline` のみで入力を読むため、パイプ経由のスクリプト入力でも対話時と同じ処理がそのまま動き、エンドツーエンドテストはこのクライアントをパイプで駆動する。ライブラリ側の公開ハンドル `Db` の実装(`src/core/jomodb.cpp`)は、オープン時のファイル対の整合性チェックと設定ファイルの探索を担い、REPL はその上に乗る薄い層である。全体像は [1 概要](1-Overview.md)、公開 API とトランザクション実行の詳細は [2 コア:公開APIとトランザクション実行](2-Core.md) を参照。

## 責務

- プロセス起動時の引数解釈:`jomodb-cli [--config <file>] <dbfile>` の形だけを受け付け、それ以外は使い方を標準エラーに印字して終了コード 1 で終わる(`src/cli/main.cpp:main`)。
- `Db::open_with_options` によるデータベースのオープンと、開けたかどうか・新規作成か復旧かのバナー印字。オープン失敗時は `[エラー名] 説明文` の形で標準エラーに印字して終了コード 1 で終わる(`src/cli/main.cpp:main`)。
- 行入力ループの管理:端末のときだけプロンプト `jomodb> ` を出し、各反復で標準出力をフラッシュしてから `std::getline` で 1 行読む(`src/cli/main.cpp:Repl::run`)。
- コマンドの振り分け(`begin` / `commit` / `rollback` / `put` / `get` / `del` / `scan` / `help` / `quit` / `exit`)と、先頭トークンを切り離す簡易パーサ(`src/cli/main.cpp:Repl::dispatch`、`src/cli/main.cpp:take_token`)。
- トランザクション状態の保持:アクティブな `Tx` を `std::optional<Tx>` に最大 1 つ持ち、二重 `begin` やトランザクション無しでの `put` などをライブラリに渡す前に弾く(`src/cli/main.cpp:Repl::do_begin` ほか)。
- エラーの整形と後始末:ライブラリの `Error` を `[名前] 説明文` 形式に変換し、トランザクションを終了させるエラーでは `Tx` ハンドルを破棄する(`src/cli/main.cpp:print_error`、`src/cli/main.cpp:Repl::report_tx_error`)。
- 終了処理:`quit` / `exit` / EOF のいずれでも、アクティブなトランザクションを明示的にロールバックしてから `Db::shutdown` を呼び、WAL にチェックポイント記録を残して正常終了させる(`src/cli/main.cpp:Repl::shutdown`)。

## 処理フロー

```mermaid
sequenceDiagram
    participant U as "利用者またはスクリプト"
    participant M as "main()"
    participant R as "Repl"
    participant D as "Db"
    participant T as "Tx"
    U->>M: "jomodb-cli [--config file] dbfile"
    M->>D: "open_with_options(path, options)"
    Note over D: "DBファイルとWALセグメントの対を確認し、設定を読み込む"
    D-->>M: "Db ハンドルまたはエラー"
    M->>R: "Repl(Db) を構築し run() を呼ぶ"
    loop "1行ごとに繰り返す"
        R->>U: "端末のときだけプロンプトを表示し、getline で1行読む"
        U-->>R: "コマンド行"
        R->>R: "dispatch が先頭トークンで振り分ける"
        alt "begin の場合"
            R->>D: "begin()"
            D-->>R: "Tx ハンドル"
            R->>R: "tx_ に格納し ok を印字"
        else "put / get / del / scan の場合"
            R->>T: "put(key, value) など"
            T-->>R: "結果または Error"
            R->>U: "値、(not found)、または [エラー名] 説明文 を印字"
            Note over R: "トランザクションを終わらせるエラーなら tx_ を破棄"
        else "commit / rollback の場合"
            R->>T: "commit() または rollback()"
            R->>R: "成否によらず tx_ を破棄"
        end
    end
    U-->>R: "quit、exit、または EOF"
    R->>T: "アクティブなら rollback()"
    R->>D: "shutdown()"
    R->>U: "bye を印字し終了コード 0"
```

補足すると、流れは大きく 3 段階である。第一に `main` が引数を検証し、`std::filesystem::exists` で DB ファイルの有無を先に調べてから `Db::open_with_options` を呼ぶ — オープン自体が「ファイルが無ければ新規作成」なので、バナーの `(created)` / `(recovered)` の判定はオープン前の存在確認でしか決められない(`src/cli/main.cpp:main`)。第二に `Repl::run` のループが 1 行ずつ `Repl::dispatch` に渡し、`dispatch` は先頭トークンだけを見て各 `do_*` メソッドへ振り分ける。第三に、ループを抜ける経路(コマンド `quit` / `exit` による `dispatch` の `false` 返却、または EOF による `getline` 失敗)はすべて `Repl::shutdown` を通り、最後に `bye` を印字して終了コード 0 を返す。

## 主要ファイル

| ファイル | 役割 |
|---|---|
| `src/cli/main.cpp` | REPL 本体。引数解釈とオープンを行う `src/cli/main.cpp:main`、ループと振り分けを持つ `src/cli/main.cpp:Repl`、トークン切り離し `src/cli/main.cpp:take_token`、エラー文言表 `src/cli/main.cpp:error_message`、トランザクション終了判定 `src/cli/main.cpp:finishes_transaction` |
| `src/core/jomodb.cpp` | 公開ハンドル `Db` の実装。`src/core/jomodb.cpp:Db::open_with_options` がファイル対チェック・設定探索・`DbInner::create` / `DbInner::open_existing` への振り分けを行い、`src/core/jomodb.cpp:Db::shutdown` と列挙子の文字列表現 `src/core/jomodb.cpp:to_string` もここにある |
| `include/jomodb/jomodb.hpp` | 公開 API の宣言。REPL が使う `include/jomodb/jomodb.hpp:Db`、`include/jomodb/jomodb.hpp:Tx`、`include/jomodb/jomodb.hpp:Options`、`include/jomodb/jomodb.hpp:Entry` の定義場所 |

## 公開 API / エントリポイント

REPL 自体はライブラリではなく実行ファイルであり、外部からのエントリポイントはプロセスの `main` とコマンドライン仕様である。

```text
jomodb-cli [--config <file>] <dbfile>
```

終了コードは、正常終了(quit / exit / EOF)が 0、引数の形が違う場合とデータベースを開けない場合が 1 である。

REPL が消費するライブラリ側 API は次のとおり(いずれも `std::expected<..., ErrorState>` を返す)。

| API | REPL での用途 |
|---|---|
| `Db::open_with_options(std::string_view, const Options&)` | `main` が `Options::config_path` に `--config` の値を入れて呼ぶ。`Db::open` はデフォルト `Options` でこれを呼ぶ薄いラッパ |
| `Db::begin() const` | `begin` コマンド。返った `Tx` を `tx_` に格納する |
| `Tx::put(std::string_view, std::span<const std::byte>)` | `put` コマンド。キーの後の残り全部を値として渡す |
| `Tx::get(std::string_view)` | `get` コマンド。値はバイト列で返るので文字列に直して印字する |
| `Tx::delete_(std::string_view)` | `del` コマンド |
| `Tx::scan_range(std::string_view, std::string_view)` | `scan` コマンド。空文字列の境界が開区間側(無制限)を表す |
| `Tx::commit()` / `Tx::rollback()` | `commit` / `rollback` コマンドと終了時の後始末 |
| `Db::shutdown() const` | 終了処理。チェックポイント記録を残してファイルを閉じる |

## 主要データ構造

REPL の中心的な型は `Repl` クラスである。状態は `Db` ハンドルと、アクティブなトランザクションを表す `std::optional<Tx>` の 2 つだけであり、「データベースは最大 1 つ、トランザクションは最大 1 つ」という制約はこの形そのもので表現される。

出典:`src/cli/main.cpp:Repl`(コンストラクタとメンバ変数)

```cpp
class Repl {
  public:
    explicit Repl(Db db) : db_(std::move(db)) {}
```

```cpp
    Db db_;
    std::optional<Tx> tx_;
};
```

- `db_` — `main` からムーブで受け取った `Db` ハンドル。`Db` はコピー可能なハンドルで実体は `std::shared_ptr<DbInner>` であり、`Repl` の生存期間中ずっとデータベースを開いたままにする。
- `tx_` — アクティブなトランザクション。`std::nullopt` が「トランザクション無し」を表し、`begin` 成功で `emplace`、`commit` / `rollback` / 終了させるエラーのいずれかで `reset` される。不変条件として、`tx_` が値を持つ間は対応する `Tx` がライブラリ側でもアクティブであり、`tx_` が空なら `put` 系コマンドはライブラリに届く前にエラーになる。

オープン時に REPL が組み立てる `Options` は公開ヘッダの平坦な構造体である。

出典:`include/jomodb/jomodb.hpp:Options`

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

REPL は `config_path` だけを設定し、`frame_count` には触れない。なお `Db::open_with_options` の側では、公開経路では `Options::frame_count` が設定ファイル側の値より優先されるよう、読み込んだ設定へ上書きしてから `DbInner` に渡す。

`scan` の結果要素は `Entry` で、キーと値の所有コピーである。

出典:`include/jomodb/jomodb.hpp:Entry`

```cpp
struct Entry {
    std::string key;
    std::vector<std::byte> value;
};
```

## 内部構造

### 行のパース

パースは `take_token` の繰り返しだけで行われ、クォートやエスケープは存在しない。`take_token` は空白(スペースとタブ)を区切りとして先頭トークンを切り離し、残りを「行の残りそのまま」に進める。この性質により `put` ではキー以降の残り全体(途中の空白を含む)がそのまま値になる一方、`get` や `del` ではキー以降の余分なトークンは単に無視される。コマンド名は先頭トークンの完全一致で判定され、大文字小文字の正規化は行われない。

### エラー表示の 2 系統

エラー表示には 2 系統ある。コマンド自体の誤り(未知のコマンド、引数不足、トランザクション状態の不整合)は `error: ...` という平文で印字され、ライブラリには到達しない。ライブラリから返った `Error` は `print_error` が `[名前] 説明文` の形で印字する。名前は `to_string(Error)` の列挙子名そのもの、説明文は `error_message` の対応表で、`TxAborted` の文言「transaction aborted and rolled back」だけが設計で固定され、他はコード側の短い説明である。`BufferFull` の説明文にはトランザクションが破棄された旨まで含まれる。

### プロンプトとフラッシュ

プロンプトは `isatty(STDIN_FILENO)` が真のときだけ出す。パイプ入力ではプロンプトもバナー以外の装飾も出ないため、スクリプトの期待出力とそのまま一致する。また各反復で読み取り前に `std::cout << std::flush` を行うため、対話相手のドライバは応答を受け取ってから次の行を送れる。入力行の末尾に `\r` が残っていれば 1 文字落とす処理があり、CRLF で書かれたスクリプトでもコマンドが認識される。

### ハンドルの性質チェック

`src/core/jomodb.cpp` の冒頭では、公開ハンドルの性質が `static_assert` で機械的に検査されている:`Tx` と `PageGuard` はムーブのみ、`Db` はコピー可能なハンドルであること。これらを壊すリファクタはビルド時点で失敗する。REPL の `std::optional<Tx>` への格納も、`Tx` がムーブ可能であることに依存している。

## エッジケースと不変条件

- **トランザクションを終わらせるエラーの判定**:`Tx` メソッドのエラーのうち、トランザクションを存続させるのは `NotFound` と引数検証系(`InvalidArgument`、`KeyTooLarge`、`ValueTooLarge`)だけであり、それ以外(`TxAborted`、`BufferFull`、`Io`、`Corrupt` など)は破棄済みとして `report_tx_error` が `tx_` を `reset` する。検証系エラーは変更を行う前に検出されるため、トランザクションは無傷のまま続行できる。なお `NotFound` は `get` / `del` ではエラー表示ではなく `(not found)` と印字される特別扱いである。
- **commit / rollback は成否によらずハンドルを捨てる**:`do_commit` と `do_rollback` は結果を受け取る前にではなく受け取った直後に無条件で `tx_.reset()` する。失敗した commit の後に古いハンドルを使い続けることはない。
- **二重 begin とトランザクション無しの操作**:`begin` 中の `begin` は `error: transaction already active`、トランザクション無しの `put` / `get` / `del` / `scan` / `commit` / `rollback` は `error: no active transaction (use 'begin')` となり、いずれもセッションは終了せず次の行を読み続ける。
- **終了時は必ずロールバックしてから shutdown**:`quit` / `exit` / EOF のすべてで、アクティブなトランザクションはコミットされず明示的にロールバックされ、その後 `Db::shutdown` がチェックポイント記録を WAL に残してファイルを閉じる。`shutdown` 系の呼び出しは一切印字しないため、セッションのトランスクリプトは変わらない。
- **scan の境界**:`scan`、`scan <start>`、`scan <start> <end>` の 3 形を受け付け、範囲は `start <= key < end` の半開区間。印字の最後に `(N entries)` と件数を出す。空の境界は API の無制限形式に対応する。
- **オープンの失敗条件**:DB ファイルと WAL の片方だけが存在する状態は `Error::Corrupt` でオープンが失敗する。WAL の存在判定は `<dbfile>.wal` 本体に加え、`<ファイル名>.wal.` の後に 10 桁の数字が続くセグメントファイル名も数える。旧形式の単一 `<path>.wal` だけがある場合も「WAL あり」として扱い、新規作成と誤認して上書きするのではなく、既存オープン経路のメタページ検査で弾く。設定ファイルが存在するのに読めない・パースできない場合もオープンが失敗し、その時点ではまだ何のファイルも作られていないため、半端なデータベースは残らない。
- **オープン後の Db ハンドルが空の場合**:`Db::shutdown` は内部ポインタが空なら `Error::DbClosed` を返す。REPL は戻り値を捨てているため、利用者には見えない。
- **値の印字はバイト列の素通し**:`get` と `scan` の値は `std::byte` 列を `char` 列として再解釈してそのまま印字する。テキストでない値を入れると端末上はそのままバイト列が出力される。

Sources:

- `src/cli/main.cpp`
- `src/core/jomodb.cpp`
- `include/jomodb/jomodb.hpp`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
