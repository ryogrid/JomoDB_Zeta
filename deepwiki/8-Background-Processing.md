# バックグラウンド処理

<details>
<summary>関連ソースファイル</summary>

- [`src/scheduler/scheduler.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/scheduler/scheduler.hpp)
- [`src/scheduler/vacuum.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/scheduler/vacuum.hpp)
- [`design-mvcc/05-vacuum-and-fsm.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/05-vacuum-and-fsm.md)

</details>

バックグラウンド処理は、フォアグラウンドのトランザクション処理とは別に、データベースの保守を担うサブシステムです。中核は `DbInner` が所有する専用スレッド 1 本で動作するスケジューラ(`src/scheduler/scheduler.hpp:Scheduler`)であり、チェックポイント、バキューム、デッドロック掃引の 3 つの周期タスクを直列に実行します。スケジューラは正常なオープン処理の最後に開始され、シャットダウンの最初に停止します。入力は各タスクの設定済み時間間隔と作業量トリガ(述語)であり、出力はタスク本体が各コンポーネントに対して行う保守作業(ページの書き換え、WAL への記録、ページの解放など)です。

もう一方の柱がバキュームです。バキュームは MVCC が残したゴミ(死んだバージョン、墓標、中断されたバージョン、参照されなくなったオーバーフローチェーン、スピルしたバージョンバッチ)を回収する唯一の消費者であり、空になったリーフのアンリンクと PageID の再利用までを担います(`src/scheduler/vacuum.hpp:run_vacuum_round`)。対象ページの選定には空き容量マップ(FSM)のゴミ量集計を使います(`design-mvcc/05-vacuum-and-fsm.md`)。

## コンポーネント

- [8.1 バックグラウンドスケジューラ](8-Background-Processing/8.1-Scheduler.md) — 周期タスクを 1 本の専用スレッドで直列実行する汎用フレームワーク。時間トリガと作業量トリガ、アイドル/失敗時のバックオフ、WAL 毒性時の停止、テスト用フック `run_task_now` を提供します(`src/scheduler/scheduler.hpp:Scheduler`)。
- [8.2 バキュームとバージョン回収](8-Background-Processing/8.2-Vacuum.md) — ホライズンに基づいて回収可能なバージョンやチェーンを判定し、有界なラウンドでリーフの書き換え、チェーンの解放、空リーフのアンリンクと隔離を行う回収パスです(`src/scheduler/vacuum.hpp:run_vacuum_round`)。

スケジューラ上で動く組み込みタスクはこの 2 つに加え、チェックポイントタスクとデッドロック掃引があります。これらは `DbInner::start_scheduler` がラムダとして登録するもので、スケジューラ自体はチェックポイントや待ちグラフについて何も知りません(`src/scheduler/scheduler.hpp:TaskSpec`)。

## サブシステム図

```mermaid
flowchart TD
    DB["DbInner start_scheduler"] -->|"register_task で登録"| SC["Scheduler src/scheduler/scheduler.hpp"]
    DB -->|"register_vacuum_task で本登録"| VT["バキュームタスク"]
    SC -->|"優先度 0 で実行"| VT
    SC -->|"優先度 1 で実行"| CP["チェックポイントタスク"]
    SC -->|"優先度 2 で実行"| DL["デッドロック掃引"]
    VT -->|"run_vacuum_round"| VC["バキュームラウンド src/scheduler/vacuum.hpp"]
    VC -->|"ゴミ量の集計と候補選定"| FSM["FSM design-mvcc/05-vacuum-and-fsm.md"]
    VC -->|"PageRewrite 記録"| WAL["WAL"]
    VC -->|"リーフ書き換えとアンリンク"| TREE["B-link ツリー"]
    CP -->|"チェックポイント記録"| WAL
    SC -->|"失敗とバックオフを記録"| LOG["テキストログ"]
    FG["フォアグラウンド処理"] -->|"notify で起床"| SC
```

## データフロー

1. **登録**: オープン時、`DbInner::start_scheduler` がチェックポイント(優先度 1)、バキュームのプレースホルダ(優先度 0)、デッドロック掃引(優先度 2)の 3 タスクを `src/scheduler/scheduler.hpp:Scheduler::register_task` で登録し、続いて `src/scheduler/vacuum.hpp:register_vacuum_task` がプレースホルダを同名の本物のバキュームタスクに差し替えます。名前による差し替えでは実行状態(最終完了時刻、バックオフ段階、要求の簿記)が保持されます。
2. **起床と評価**: スケジューラスレッドは、時間トリガの期限到来か、`src/scheduler/scheduler.hpp:Scheduler::notify` による通知(フォアグラウンドの追加パスが作業量カウンタの閾値超過を伝える)で目覚め、期限到来タスクを優先度順に 1 つずつ実行します。バキュームがチェックポイントより先に走るため、チェックポイントはバキュームが圧縮したページを永続化します。
3. **バキュームラウンド**: バキューム本体は `src/scheduler/vacuum.hpp:run_vacuum_round` を呼びます。ラウンド開始時にホライズン(最古のアクティブスナップショット)を 1 回だけ読み、期限切れの隔離ページを解放し、全リーフを評価してゴミ量の多いリーフから、設定されたページ量子と時間量子の範囲で書き換えとアンリンクを行います。
4. **結果とバックオフ**: タスク本体は `src/scheduler/scheduler.hpp:TaskOutcome` を返します。仕事をした場合(`kDidWork`)は実効間隔が設定値にリセットされ、何もなかった場合(`kIdle`)や失敗した場合は実効間隔が倍増します(上限あり)。失敗はログに記録されるだけで、スレッドやデータベースを止めることはありません。
5. **WAL 毒性時の停止**: WAL のスティッキー I/O エラーがラッチされると、スケジューラは WAL 依存タスク(チェックポイントとバキューム)をシャットダウンまでスキップし、WAL に依存しないデッドロック掃引だけを継続します(`src/scheduler/scheduler.hpp:Scheduler::set_wal_poison_check`)。
6. **即時実行**: テストや保守エントリポイントは `src/scheduler/scheduler.hpp:Scheduler::run_task_now` で名前を指定してタスクを即時実行できます。スケジューラスレッドが存在しない設定では、呼び出し側のスレッドで同期実行されます。
7. **停止**: `src/scheduler/scheduler.hpp:Scheduler::stop` は停止フラグを立ててスレッドを起こし、実行中のタスクが(ページ単位で停止フラグを確認しながら)有界に終わるのを待って join します。

即時実行はリクエスト/レスポンス型であり、その流れは次のとおりです。

```mermaid
sequenceDiagram
    participant CL as "呼び出し側"
    participant SC as "Scheduler"
    participant TB as "タスク本体"
    CL->>SC: "run_task_now 名前を指定"
    SC->>TB: "要求後に開始する実行を開始"
    TB-->>SC: "TaskOutcome またはエラーを返す"
    SC-->>CL: "その実行の結果を返す"
```

## 共有データ型

タスク登録の語彙は `TaskSpec` です(`src/scheduler/scheduler.hpp:TaskSpec`)。

```cpp
struct TaskSpec {
    // Unique name: "checkpoint", "vacuum", "deadlock".
    // run_task_now addresses tasks by it.
    std::string name;
    // The configured time interval. 0 disables the time
    // trigger (the task can still run from its workload
    // trigger or run_task_now).
    std::chrono::milliseconds interval{0};
    // Due-order among tasks that are due at one evaluation:
    // lower runs first. The built-ins use vacuum 0, checkpoint
    // 1, deadlock 2 (vacuum before checkpoint, section 6.1).
    int priority = 0;
    // True when the task appends to the WAL (checkpoint,
    // vacuum): such tasks are suspended once the WAL is
    // poisoned (section 6.3). The deadlock sweep is not
    // WAL-dependent.
    bool wal_dependent = false;
    // The workload trigger (section 6.2): true when the task
    // is due regardless of the time trigger. Evaluated on the
    // scheduler thread at every wakeup, so it must be cheap, non
    // blocking, and safe to call at any time; it is read under
    // no scheduler lock the caller could deadlock against (the
    // evaluation holds the scheduler mutex, so the predicate
    // must never call back into the scheduler). Empty = no
    // workload trigger. After an idle or failed run the
    // workload arm is gated for the task's effective interval
    // (see finish_run_locked), so a predicate that stays true
    // cannot spin the loop; a task with interval 0 relies on
    // its predicate going false when the work is done.
    std::function<bool()> workload_due;
    // The task body. Runs serially with every other task body
    // (on the scheduler thread, or on a run_task_now caller's
    // thread when no scheduler thread exists). Must not call
    // Scheduler::stop or Scheduler::run_task_now (it would wait
    // on itself). Long bodies poll stop_requested() between
    // bounded steps so shutdown's join stays short (6.4).
    std::function<std::expected<TaskOutcome, ErrorState>(TaskTrigger)>
        run;
};
```

- `name` は一意な識別子で、`run_task_now` の宛先にもなります。同名で再登録すると仕様だけが差し替わり、実行状態は保持されます。
- `interval` が 0 の場合は時間トリガが無効化され、作業量トリガか即時実行でのみ動きます。
- `priority` は同時到期時の実行順を決めます。組み込みタスクではバキューム 0、チェックポイント 1、デッドロック 2 です。
- `wal_dependent` が真のタスクは、WAL が毒性状態になると停止対象になります。
- `workload_due` は起床のたびにスケジューラスレッドで評価されるため、安価でブロックせず、スケジューラへ再入しないことが求められます。
- `run` がタスク本体であり、起動理由として `TaskTrigger` を受け取り、結果として `TaskOutcome` を返します。

実行結果と起動理由は次の列挙型です(`src/scheduler/scheduler.hpp:TaskOutcome`、`src/scheduler/scheduler.hpp:TaskTrigger`)。

```cpp
enum class TaskOutcome { kDidWork, kIdle };
```

```cpp
enum class TaskTrigger { kInterval, kWorkload, kRequested };
```

バキュームラウンドの成果は `VacuumRoundResult` に集計され、本体の「仕事をしたか」の判定とテストに使われます(`src/scheduler/vacuum.hpp:VacuumRoundResult`)。

```cpp
struct VacuumRoundResult {
    // Versions removed from leaves by rewrite.
    std::uint64_t versions_reclaimed = 0;
    // Leaves rewritten in place, plus leaves unlinked.
    std::uint64_t pages_touched = 0;
    // Overflow chain pages marked Free after their references
    // were dropped by a logged rewrite or unlink.
    std::uint64_t chain_pages_freed = 0;
    // Quarantined tree pages released to Free at round start.
    std::uint64_t quarantined_released = 0;

    bool did_work() const {
        return versions_reclaimed > 0 || pages_touched > 0 ||
               chain_pages_freed > 0 || quarantined_released > 0;
    }
};
```

4 つのカウンタのいずれかが増えていれば `did_work()` が真となり、ラウンドは `kDidWork` として扱われます。すべて 0 のラウンドは `kIdle` であり、次回実行の間隔が広がります。

## 主要な設計判断

- **タスクは「何をするか」だけが違い、「どう予定されるか」は共通**です。スケジューラは汎用フレームワークであり、具体的な保守内容は `DbInner` がラムダで組み立てます(`src/scheduler/scheduler.hpp:TaskSpec`)。
- **実行は直列**です。到
...[truncated 2058 chars]

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
