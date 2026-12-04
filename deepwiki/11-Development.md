# 開発とベンチマーク

<details>
<summary>関連ソースファイル</summary>

- [`CMakeLists.txt`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/CMakeLists.txt)
- [`bench/throughput.cpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/bench/throughput.cpp)
- [`tools/coverage.sh`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/tools/coverage.sh)

</details>

このセクションは、JomoDB 本体ではなく、それを取り巻く開発基盤を扱います。入力はリポジトリのソースツリー全体であり、出力は 3 種類です。第一に `CMakeLists.txt` が定義するビルド成果物(静的ライブラリ `jomodb`、CLI `jomodb-cli`、CTest に登録されるテスト群)、第二に gcov によるファイル別カバレッジ集計、第三にスループットベンチマークの測定結果です。いずれも通常のビルドやテスト実行を一切変更しない「観測側」の仕組みであり、カバレッジ計装はオプションで既定では無効、ベンチマークは CTest のテストとしては登録されません。

開発基盤は大きく 2 つの子ページに分かれます。ビルド構成とカバレッジ計測は [11.1 ビルド構成とカバレッジ](11-Development/11.1-Build-and-Coverage.md) が、スループットベンチマークは [11.2 スループットベンチマーク](11-Development/11.2-Benchmarks.md) がそれぞれ詳しく扱います。

## コンポーネント

- [11.1 ビルド構成とカバレッジ](11-Development/11.1-Build-and-Coverage.md) — `CMakeLists.txt` による C++23 ビルド、ライブラリ/CLI/テストのターゲット構成、CTest 登録、そして `tools/coverage.sh` が専用ビルドディレクトリで行う gcov カバレッジ計測。
- [11.2 スループットベンチマーク](11-Development/11.2-Benchmarks.md) — `bench/throughput.cpp` が測る 3 ワークロード(disjoint-write / disjoint-read / shared-write)のコミット済み ops/sec と、その結果を記録する運用。

## サブシステム図

```mermaid
flowchart TD
    SRC["src/ と include/(ライブラリ本体)"]
    CMAKE["CMakeLists.txt"]
    LIB["ライブラリ jomodb"]
    CLI["jomodb-cli"]
    TESTS["テスト実行ファイル群"]
    CTEST["CTest(テストスイート)"]
    BENCH["jomodb-bench(bench/throughput.cpp)"]
    RESULTS["bench/RESULTS.md(測定結果の記録)"]
    COVSH["tools/coverage.sh"]
    COVBUILD["build-coverage(カバレッジ専用ビルド)"]
    SUMMARY["tools/coverage_summary.py"]
    REPORT["coverage-summary.txt(ファイル別集計)"]

    CMAKE -->|"ターゲット定義"| LIB
    CMAKE -->|"ターゲット定義"| CLI
    CMAKE -->|"add_test で登録"| TESTS
    SRC --> LIB
    LIB --> CLI
    LIB --> TESTS
    TESTS --> CTEST
    LIB --> BENCH
    BENCH -->|"結果を記録"| RESULTS
    COVSH -->|"JOMODB_COVERAGE=ON で構成"| COVBUILD
    COVBUILD --> CTEST
    COVSH -->|"gcov JSON を集計"| SUMMARY
    SUMMARY --> REPORT
```

## データフロー

主要な経路は 3 本あります。

**ビルドとテスト**

1. `CMakeLists.txt` が C++23(`CMAKE_CXX_STANDARD 23`)と `-Wall -Wextra` を全ターゲットに適用し、`src/` 配下の 23 ファイルからライブラリ `jomodb` を構成します(`CMakeLists.txt`)。
2. 同じファイルが `jomodb-cli` とテスト実行ファイル群を定義し、`add_test` で CTest に登録します。テストは単体テスト、クラッシュハーネス、並行性スイート、ファザー、REPL のドライバまでを含みます(`CMakeLists.txt`)。
3. 開発者は `ctest` を実行してスイート全体を回します。ファザー 2 件(`fuzz_ops` / `fuzz_bytes`)には 900 秒、REPL テストには 120 秒のタイムアウトが設定されています(`CMakeLists.txt`)。

**カバレッジ計測**

1. `tools/coverage.sh` が通常ビルドとは別の `build-coverage` ディレクトリに `-DJOMODB_COVERAGE=ON` で構成し直し、ビルド後に `.gcda` カウンタをゼロへ戻します(`tools/coverage.sh`)。
2. そのビルドで `ctest` 全体を実行し、任意で `--extended-fuzz` による長時間ファズキャンペーン(新しいシード範囲)を追加実行します(`tools/coverage.sh`)。
3. `tools/coverage_summary.py` が gcov の JSON 出力を解析し、ファイル別の行/分岐カバレッジを `coverage-summary.txt` に出力します(`tools/coverage.sh`)。

**ベンチマーク測定**

1. `bench/throughput.cpp:main` がスレッド数 1/2/4/8 × 3 ワークロード × 3 反復の測定行列を回します。各反復は `/tmp` 配下の一時データベースを開き、初期データを投入し、計時対象外のウォームアップを挟んでから本計測を行います(`bench/throughput.cpp:main`)。
2. 各フェーズは `bench/throughput.cpp:run_phase` が全スレッドを同時解放して実行し、壁時計時間・CPU 時間・コミット数・アボート数を集計します。
3. `bench/throughput.cpp:report` が各反復の ops/sec と中央値を標準出力へ出し、結果と要因分析は `bench/RESULTS.md` に記録されます(`bench/throughput.cpp:report`)。

## 共有データ型

ベンチマーク内部でフェーズ実行側と集計側をつなぐ語彙が `RunResult` です。`run_phase` が生成し、`bench_disjoint` / `bench_shared` を経て `report` が消費します。

```cpp
struct RunResult {
    double wall_seconds;
    double cpu_seconds;
    long commits;
    long aborts;
};
```

出典: `bench/throughput.cpp:RunResult`

- `wall_seconds` — フェーズ全体の壁時計時間(秒)。ops/sec の分母になります。
- `cpu_seconds` — `getrusage(RUSAGE_SELF)` で測ったユーザ+システム CPU 時間(秒)。壁時計時間との差が待ち時間の目安になります。
- `commits` — フェーズ中にコミットできたトランザクション数。ops/sec の分子です。
- `aborts` — 失敗したトランザクション数。shared-write ではロック競合によるリトライ量を示します。

不変条件として、`run_phase` のテンプレート実装は `commits` / `aborts` を `std::atomic<long>` で集計してからこの構造体へ移すため、複数スレッドからの加算が欠落しません(`bench/throughput.cpp:run_phase`)。

## 主要な設計判断

- **カバレッジは opt-in で通常ビルドと分離**: `JOMODB_COVERAGE` オプションは既定で OFF です。ON にすると全ターゲットへ `--coverage` が付きますが、計測は `tools/coverage.sh` が用意する別ディレクトリ `build-coverage` でだけ行われ、通常のビルド成果物は一切汚れません(`CMakeLists.txt`、`tools/coverage.sh`)。
- **ベンチマークは CTest に登録しない**: `jomodb-bench` は独立したドライバであり、テストではありません。測定値が環境依存で合否判定に向かないためで、結果は `bench/RESULTS.md` に記録して人間が解釈します(`CMakeLists.txt`、`bench/throughput.cpp`)。
- **ベンチマークの測定条件を固定する**: スレッドごとのトランザクション数は固定、ウォームアップは計時対象外、3 反復の中央値を採用します。ワークロードは、競合のない書き込み(disjoint-write)、コミット同期コストを分離する読み取り専用(disjoint-read)、最大競合下の共有書き込み(shared-write)の 3 本で構成されます(`bench/throughput.cpp`)。
- **テストスイート自体が仕様の番人になる**: config テストは同梱の `jomodb.conf` をコンパイル時デフォルトとフィールド単位で比較し、両者の乖離を許しません(`CMakeLists.txt`)。クラッシュテストは別プロセスのヘルパーを SIGKILL で実際に落として再起動後の状態を検証します(`CMakeLists.txt`)。
- **カバレッジの集計は標準ツールだけで行う**: gcovr や lcov は使わず、`tools/coverage_summary.py` が gcov の JSON 出力を直接解析します。必要なのは g++、gcov、python3 のみです(`tools/coverage.sh`)。

## 関連ページ

- [3 コアエンジン](3-Core-Engine.md) — ベンチマークとテストが駆動する本体側の入口。
- [10 設計ドキュメント](10-Design-Documents.md) — CMake のコメントが参照する設計判断(D15 など)の出所。

Sources:

- `CMakeLists.txt`
- `bench/throughput.cpp`
- `tools/coverage.sh`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
