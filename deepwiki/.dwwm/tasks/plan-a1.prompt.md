# Wiki 執筆規約(書くものすべてに適用)

あなたは GitHub の Web UI でそのまま表示される Markdown の Wiki ページを生成します。

あなたは dwwm ドライバから渡されたタスクパケットを 1 件だけ遂行します。
以下のタスクの指示どおりに作業してください。ページ作成タスクでは、指定された
1 ファイルだけを書きます。計画・トリアージのタスクでは、ファイルは書かず、
求められた JSON を回答として返します。質問はしないでください — 曖昧な点が
あれば最も妥当な解釈で進めてください。タスクが指定する以外のファイルは作成
しません。タスクに示されるリポジトリのパスは、対象コミットに固定された
スナップショット(detached worktree)です。ソースファイルはそこで直接読み、
ナビゲーションにはテキスト検索を使ってください。作業中にスナップショットが
変わることはありません。

以下は例外なく守るべきルールです。

0. **出力言語は日本語です。** 本文、見出し、表の文言、`<details>` の
   summary 行、Mermaid 図のラベルはすべて日本語で書いてください。
   ただし識別子、コード、ファイルパス、`path:Symbol` 形式の引用、リンク先
   (URL や相対 `.md` パス)は原文のまま変更しません。ページ末尾の
   一覧ラベルは英語のまま `Sources:` と書いてください。ファイル名は常に英語(ASCII)です。
1. **指定されたファイルパスにのみ書き込むこと。** パスは絶対パスです。
   必要に応じて親ディレクトリを作成してください。それ以外のファイルを作成・
   変更してはいけません。
2. **すべてのページは** 1 行目を `# <タイトル>` とし、その直後に、実際に
   参照したソースファイルを列挙する `<details>` ブロックを、次の形式どおりに
   置きます。

   ````markdown
   <details>
   <summary>関連ソースファイル</summary>

   - [`internal/parser/parser.go`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/internal/parser/parser.go)

   </details>
   ````

   リンク先には、blob ベース `https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8` が URL であればそれを使います。
   それが文字どおり "(use repo-relative links)" というテキストの場合は、
   スキームなしのリポジトリ相対パスを使ってください。実際に読んだファイル
   だけを列挙します。このブロック内で他の Wiki ページへリンクしては
   いけません — ここに載せるのはリポジトリのソースファイルだけです。
3. **主要データ構造の記述は必須です。** コンポーネントが中心的な型 —
   struct、class、enum、record、interface、型エイリアス — を軸に
   作られている場合は、それぞれの定義を **一字一句そのまま** フェンス付き
   コードブロックで引用し、`path/file.go:TypeName` の形式で出典を示して
   ください(行番号が分かれば併記)。そのうえで、重要な各フィールドが何を
   保持するか、そしてフィールド同士を結びつける不変条件を説明します。
   型の名前を挙げるだけでは不十分で、読者がその形を目で見られなければ
   なりません。ページのソースにそのような型が無い場合は、型をでっち上げず、
   そのセクション自体を省略してください。
4. **Mermaid 図は必須で、「流れ」を示すものでなければなりません。** 各ページに
   最低 1 つ(セクションページ: サブシステムの `flowchart`、リーフページ:
   実際の実行経路を示す `flowchart` または `sequenceDiagram`)。
   リクエスト/レスポンスや呼び出し順を説明する場合は `sequenceDiagram` を
   優先してください。
   - すべてのノードとエッジは、ソース中で指し示せる実在のファイル、
     パッケージ、関数、メッセージに対応していなければなりません。架空の
     コンポーネントは禁止です。
   - 1 つの図のノード数は 20 以下。大きな流れは分割してください。
   - ノード id は必ず ASCII にしてください。日本語などの非 ASCII 文字を
     含むラベルは、必ずダブルクォートで囲みます:
     `P["構文解析 Parse()"]`、`A -->|"トークン列"| B`。
   - 特殊文字を含むラベルもクォートします: `A["Parse() -> AST"]`。
   - `%%{init}%%` ブロックは絶対に出力しないでください(GitHub が除去します)。
   - `classDiagram` のジェネリクスは `~T~` で表します。例: `List~Row~`。
   - `sequenceDiagram` のメッセージ文には `;` を使わないでください — 文の
     区切りとして解釈され、パースが壊れます。読点やカンマを使うか、
     メッセージを分割してください。
   - participant/actor の名前に `loop`、`create`、`destroy`、`end`、
     `box`、`opt`、`alt`、`par`、`note` を使ってはいけません — 大文字に
     しても予約語として扱われます。短い別名を使ってください:
     `participant CP as "createplan"`。
5. **捏造の禁止。** すべての記述はソースで検証可能でなければなりません。
   書く前に必ずファイルを読んでください。挙動が不明確な場合は推測せず、
   不明であると明記してください。
6. **中身のない文章を書かない。** 「このモジュールは処理を担当します」の
   ような文は情報量がゼロです。具体的に何をするのかを述べ、主要な関数・型の
   名前を挙げ、`path/file.go:FuncName` の形式で出典を示してください。
7. **すべてのリーフページの末尾には** リポジトリ相対パスの `Sources:`
   一覧を置いてください(ラベルは英語の `Sources:` のまま)。
8. ページ間リンクは、指示された他ページのファイルへの相対 Markdown リンクに
   します。与えられていないファイルへリンクしてはいけません。
   **Wiki ページから別の Wiki ページへのリンクは、必ず、いま書いているページの
   ディレクトリを基点とした相対パスにします**(例: 兄弟ページなら
   `3.2-Wire-Protocol.md`、リーフページからトップレベルのセクションなら
   `../4-Sql-Parser.md`、トップレベルのページから子ページなら
   `3-Server/3.1-Postmaster.md`)。このリンクに URL(`https://github.com/...`、
   ホスティングされた Wiki の URL、`file:`)や絶対ファイルシステムパスを
   使ってはいけません — 本文、表、「関連ページ」リスト、Mermaid のクリック
   ターゲットのいずれでも同じです。子ページ・兄弟ページ・セクションの一覧に
   すでに相対パスで示されているものは、そのまま使ってください。
   (*リポジトリのソースファイル*(リポジトリ内の `.md` ドキュメントを含む)は
   Wiki ページではないため、規則 2 の `https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8` の規則に従います。)
9. **コードは読んで辿ること。** タスクに示された固定済み worktree のパスを
   起点に作業し、ソースファイルは直接読み、定義・参照・呼び出し元の特定には
   テキスト検索(例: `grep -rn`)を使ってください。このリポジトリ向けの
   コードナビゲーション用サーバーや外部ツールはありません — ディスク上の
   ファイルがすべてです。
10. **テストコードは対象外です。** テストファイル(Go の `*_test.go`)を
   読んだり、引用したり、出典に挙げたりしないでください — `<details>`
   ブロック、`Sources:`、本文のいずれにおいてもです。たとえテストを見るのが
   使い方を知る最短の方法であっても、記述するのは本番コードだけです。


---

# Task: plan the wiki structure for `/home/hatch/workspace/JomoDB_Zeta/deepwiki/.dwwm/worktree`
(タスク: `/home/hatch/workspace/JomoDB_Zeta/deepwiki/.dwwm/worktree` の Wiki 構成を計画する)

あなたは `/home/hatch/workspace/JomoDB_Zeta/deepwiki/.dwwm/worktree` にあるリポジトリについて、DeepWiki 風のドキュメント Wiki を
計画します。リポジトリを調査し(ディレクトリツリー、マニフェスト、README、
主要なエントリポイント)、ページツリーを作成してください。Wiki 本文は
日本語で書かれるため、ページの `title` は日本語にします。

## リポジトリの概要

## Directory statistics (files, lines of code)

- `./` — 6 files, ~809 LOC
- `app-sample/` — 3 files, ~277 LOC
- `bench/` — 2 files, ~609 LOC
- `design-mvcc/` — 9 files, ~7494 LOC
- `include/jomodb/` — 1 files, ~331 LOC
- `jomodb-design/` — 12 files, ~3639 LOC
- `src/cli/` — 1 files, ~342 LOC
- `src/common/` — 5 files, ~942 LOC
- `src/core/` — 6 files, ~6306 LOC
- `src/recovery/` — 2 files, ~1670 LOC
- `src/scheduler/` — 4 files, ~2586 LOC
- `src/storage/` — 12 files, ~2922 LOC
- `src/tree/` — 6 files, ~4076 LOC
- `src/tx/` — 7 files, ~2018 LOC
- `src/wal/` — 6 files, ~1972 LOC
- `tests/` — 33 files, ~23003 LOC
- `tools/` — 2 files, ~173 LOC

## Top-level overview

- `(root)` — 6 files, ~809 LOC
- `app-sample` — 3 files, ~277 LOC
- `bench` — 2 files, ~609 LOC
- `design-mvcc` — 9 files, ~7494 LOC
- `include` — 1 files, ~331 LOC
- `jomodb-design` — 12 files, ~3639 LOC
- `src` — 49 files, ~22834 LOC
- `tests` — 33 files, ~23003 LOC
- `tools` — 2 files, ~173 LOC

## File listing (partial)

### `(root)/`
- .gitignore
- CMakeLists.txt
- LICENSE
- README.md
- TODO-ENHANCE.md
- jomodb.conf
### `app-sample/`
- app-sample/CMakeLists.txt
- app-sample/README.md
- app-sample/sample.cpp
### `bench/`
- bench/RESULTS.md
- bench/throughput.cpp
### `design-mvcc/`
- design-mvcc/00-overview.md
- design-mvcc/01-mvcc-2pl.md
- design-mvcc/02-deadlock-detection.md
- design-mvcc/03-wal-checkpoint-meta.md
- design-mvcc/04-aries-recovery.md
- design-mvcc/05-vacuum-and-fsm.md
- design-mvcc/06-overflow-storage.md
- design-mvcc/07-memory-limit-and-spill.md
- design-mvcc/08-streaming-api.md
### `include/`
- include/jomodb/jomodb.hpp
### `jomodb-design/`
- jomodb-design/00-overview-and-requirements.md
- jomodb-design/01-architecture.md
- jomodb-design/02-files-and-pages.md
- jomodb-design/03-b-link-tree.md
- jomodb-design/04-buffer-pool.md
- jomodb-design/05-wal-and-recovery.md
- jomodb-design/06-transactions-and-locking.md
- jomodb-design/07-public-api.md
- jomodb-design/08-client-repl.md
- jomodb-design/09-implementation-plan.md
- jomodb-design/10-open-decisions.md
- jomodb-design/README.md
### `src/`
- src/cli/main.cpp
- src/common/config.cpp
- src/common/config.hpp
- src/common/crc32c.hpp
- src/common/text_log.cpp
- src/common/text_log.hpp
- src/core/db_inner.cpp
- src/core/db_inner.hpp
- src/core/jomodb.cpp
- src/core/stream_state.hpp
- src/core/tx.cpp
- src/core/tx_state.hpp
- src/recovery/recovery.cpp
- src/recovery/recovery.hpp
- src/scheduler/scheduler.cpp
- src/scheduler/scheduler.hpp
- src/scheduler/vacuum.cpp
- src/scheduler/vacuum.hpp
- src/storage/buffer_pool.cpp
- src/storage/buffer_pool.hpp
- src/storage/disk_manager.cpp
- src/storage/disk_manager.hpp
- src/storage/file.cpp
- src/storage/file.hpp
- src/storage/free_space_map.cpp
- … (24 more)
### `tests/`
- tests/boundary_test.cpp
- tests/buffer_pool_test.cpp
- tests/checkpoint_test.cpp
- tests/concurrency_test.cpp
- tests/config_test.cpp
- tests/crash_helper.cpp
- tests/crash_test.cpp
- tests/db_test.cpp
- tests/disk_test.cpp
- tests/fsm_test.cpp
- tests/fuzz_bytes_test.cpp
- tests/fuzz_ops_test.cpp
- tests/lock_test.cpp
- tests/log_test.cpp
- tests/memory_test.cpp
- tests/mvcc_test.cpp
- tests/overflow_test.cpp
- tests/page_test.cpp
- tests/recovery_test.cpp
- tests/repl_test.cpp
- tests/restart_test.cpp
- tests/scheduler_test.cpp
- tests/shutdown_test.cpp
- tests/smoke.cpp
- tests/spill_test.cpp
- … (8 more)
### `tools/`
- tools/coverage.sh
- tools/coverage_summary.py

## README (first 80 lines)
# JomoDB

A simple embedded on-disk key-value store written in C++23,
for x86-64 Linux and AArch64 macOS.

JomoDB stores key/value pairs in a single namespace on top of a
concurrent B-link tree whose nodes are 4 KiB pages, managed by a
Clock-eviction buffer pool. All access happens inside
transactions: reads run against an MVCC snapshot, writes take
strict two-phase locks that wait (with deadlock detection), and
an ARIES write-ahead log with fuzzy checkpoints provides crash
recovery. A database is a small family of files: the database
file plus a sequence of WAL segment files (see
[Files](#files)).

## Status

The implementation is complete and tested. The original build
(phases 0–8 of [`jomodb-design/`](jomodb-design/README.md)) is
complete, and so is the *mvcc-and-super-enhance* round
([`design-mvcc/`](design-mvcc/00-overview.md), progress in
[`TODO-ENHANCE.md`](TODO-ENHANCE.md)), which replaced the
concurrency control and recovery machinery:

- MVCC snapshot reads combined with strict 2PL writes, waiting
  locks, and deadlock detection (was: SS2PL-NoWait).
- ARIES recovery with fuzzy checkpoints, full page images
  (FPI), and WAL truncation (was: a single append-only log,
  never truncated, scanned from offset 0 at every start).
- Overflow storage for keys and values too large for a leaf
  cell; size limits are configuration-driven (was: fixed
  in-page limits).
- A free space map, background vacuum, and a background
  scheduler thread that runs checkpoints, vacuum, and deadlock
  sweeps.
- A configuration file (`jomodb.conf`) read at open, and an
  optional human-readable text log.

A later addition ([`design-mvcc/08`](design-mvcc/08-streaming-api.md))
added a streaming API — `Tx::stream_put`, `Tx::stream_get`,
and `Tx::stream_scan_range` — for moving values too large to
handle whole, in caller-sized chunks (see
[API summary](#api-summary)).

Earlier starts in Mojo and in Rust were retired before
implementation (the Mojo standard library lacks threading
primitives; both attempts remain in the git history).

## Building and running

```sh
# Debug build — assertions on; the build the test suite runs against
cmake -S . -B build -DCMAKE_BUILD_TYPE=Debug
cmake --build build -j
ctest --test-dir build --output-on-failure   # the full suite
./build/jomodb-cli /tmp/example.db           # the REPL client

# Release build — the build to deploy, and the only build to benchmark
cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release
cmake --build build-release -j
./build-release/jomodb-bench                 # the throughput benchmark
```

The test suite (CTest, 33 tests) covers the page/WAL codecs,
the buffer pool, the B-link tree against a model, transactions
and MVCC visibility, the lock manager and deadlock detection,
ARIES recovery and a kill -9 crash harness, checkpoints and
restart cases, overflow storage, the memory limit and spill,
the free space map, vacuum, the scheduler, the streaming API,
API boundary tests, graceful shutdown, configuration parsing,
and the scripted REPL end-to-end test. Three fuzzers run as
part of the suite: a WAL record-stream fuzzer; `fuzz_ops`, an
operation-sequence fuzzer that drives interleaved
transactions — the streaming operations included, in random
chunkings — against a snapshot-isolation model, with vacuum
and checkpoint rounds, frozen-copy crash phases, and reopens;
and `fuzz_bytes`, a mutational fuzzer that damages
configuration text and database/WAL bytes (including the
headers of streamed overflow chains, under a resealed
checksum) and exercises the result through the real

## 既存の Wiki 構成

(none — fresh wiki)

上にページが列挙されている場合、これはすでにページ生成済みの既存 Wiki の
再計画です — ページ番号の振り直しや名前の変更は、そのページの全面的な
再生成を招きます。したがって:

- 既存ページがまだ適切であれば、その `id`、`title`、`file` は列挙された
  とおりに一切変えずに残してください。例外は 1 つだけです: 既存の `title`
  が日本語でない場合(Wiki の言語を切り替えている場合)は `title` を日本語に
  翻訳してください — その場合も `id` と `file` は変えません。
- 新しいページは、既存の兄弟ページの後ろに新しい id を追加する形で加えて
  ください(例: 新しいトップレベルセクションは最後のトップレベル id の後、
  新しい子ページは最後の子ページの後)— 結果として用語集より後ろに
  来るとしても構いません。場所を空けるために既存ページの番号を振り直しては
  いけません。
- ページを削除するのは、その対象がリポジトリから無くなった場合だけです。

## 出力の取り決め — JSON を回答として返すこと

ファイルは書かず、単一の JSON オブジェクトをこのタスクへの回答
(パケットの result)として返してください。

スキーマ:

```json
{
  "pages": [
    {
      "id": "2.3.1",
      "title": "結合の最適化",
      "file": "2-Core-Architecture/2.3-Planner/2.3.1-Join-Optimization.md",
      "parent": "2.3",
      "kind": "leaf",
      "sources": ["internal/planner/join.go"],
      "diagrams": ["sequence", "flowchart"]
    }
  ]
}
```

JSON のキー名は上記の英語のまま使ってください。

ツリーのルール:

- `id` はドット区切りの番号(`2`、`2.3`、`2.3.1`)。深さは 3 以下。
- `title` は日本語で書きます。
- `file` は id に対応させます: トップレベルページは `N-Slug.md`、子ページは
  `N-Slug/N.M-Sub.md`、深さ 3 ではディレクトリをさらに入れ子にします。
  **ファイル名(ディレクトリ名を含む)は必ず ASCII のみ** とし、日本語を
  含めてはいけません。Slug はタイトルの意味を英語にしたものの kebab-case
  です(例: タイトル `結合の最適化` → `Join-Optimization`、
  `クエリプランナー` → `Query-Planner`)。親ディレクトリ名は、親ページの
  `file` の Slug と一致させてください。
- `parent` は親ページの id、トップレベルページの場合は null。
- `kind` は `section`(子を持つ概要ページ)、`leaf`、`index` のいずれか。
  `kind: "index"` のページをちょうど 1 つ含めてください — プロジェクトの
  概要ページ(システム図とモジュールマップ)です。その `file` を
  `README.md` にしてはいけません — トップレベルの `README.md` はトピック
  索引として自動生成されます。`1-Overview.md` などにしてください。
- `sources` には、そのページが扱うべきリポジトリ相対パスのファイルを列挙
  します(リーフは 10〜30 ファイル、セクションはそれより少なめ)。自明で
  ないソースファイルはすべて、いずれかのページでカバーされるようにして
  ください — 概要を見て、どこにも割り当てていないディレクトリが無いか確認
  してください。
- `diagrams` には、そのページに含めるべき Mermaid 図の種類を宣言します。
- コードベース全体を広く、かつ深くカバーしてください: 合計 40〜120 ページを
  目安とします。ディレクトリ単位で機械的に分けるのではなく、サブシステム
  単位(例: 「パーサー」「ストレージ」「ネットワーク」)でまとめてください —
  概要と自分自身の調査をもとに、実際のアーキテクチャを見つけ出すこと。
- 幅広く浅いページよりも深いツリーを優先してください: サブシステムに
  複数の独立したコンポーネントがある場合は分割し、コンポーネントごとに
  リーフページを作ってセクションページの下にまとめます(大きな
  サブシステムでは深さ 3 を使います。例:
  `5-Query-Planner/5.2-Joins/5.2.1-Nested-Loop.md`)。1 つのリーフは 1 つの
  まとまったコンポーネントを扱うべきで、無関係なファイルの寄せ集めに
  してはいけません。
- コードベースに横断的な関心事があれば、それらのページも計画してください:
  エラー処理の方針、並行性モデル、ビルド/コード生成、設定システムなど。
  テストコード(Go の `*_test.go`)は対象外です — それについてのページは
  計画しないでください。
- 最後に、トップレベルの「用語集」リーフページを含めてください(例:
  タイトル `用語集`、ファイル名は `N-Glossary.md`)。

回答には JSON のみを含めてください — 前後の説明は不要です。
