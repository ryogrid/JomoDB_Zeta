# スケジューラと保守

<details>
<summary>関連ソースファイル</summary>

- [`src/scheduler/scheduler.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/scheduler/scheduler.hpp)
- [`src/scheduler/vacuum.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/scheduler/vacuum.hpp)

</details>

このサブシステムは、データベースの定期保守を担う唯一のバックグラウンドスレッドです。`src/scheduler/scheduler.hpp:Scheduler` は汎用的なスケジューリングの枠組みであり、チェックポイントやデッドロックについては何も知りません。各タスクは「名前・設定された時間間隔・任意のワークロードトリガ述語・実行関数」を持つ登録(`src/scheduler/scheduler.hpp:TaskSpec`)として表現され、`DbInner` がチェックポイント、バキューム、デッドロックスイープの3つの組み込み登録をラムダで組み立てます。タスクはすべて1本の専用スレッド上で直列に実行され、オープン成功の末尾で開始し、シャットダウンの先頭で停止します。

保守の実作業のうち最大のものがバキュームです。`src/scheduler/vacuum.hpp:run_vacuum_round` は、他のコンポーネントが残したものを取り除く唯一の消費者であり、リーフ内の死んだMVCCバージョン、それらが参照していたオーバーフローチェーン、そして空になったリーフ自体を回収します。スケジューラ側は「いつ・どの順序で・どの間隔で」回すかだけを決め、バキューム側は「1ラウンドで何をどれだけ回収するか」を決める、という分担になっています。隣接サブシステムとの関係は、WALへ追記するタスクという点で [6 WALとチェックポイント](6-WAL-and-Checkpoint.md)、ページ回収の前提となるスナップショットの horizon という点で [5 トランザクション基盤](5-Transaction-Infrastructure.md) と結びついています。

## コンポーネント

- **バックグラウンドスケジューラ** — 3つの保守タスクを1本のスレッドで直列に実行する汎用枠組み。期限判定、優先順位、バックオフ、WALポイズン時の停止、シャットダウン手順を一手に担います。[8.1 バックグラウンドスケジューラ](8-Scheduler-and-Maintenance/8.1-Scheduler.md)
- **バキュームと到達可能性GC** — 死んだバージョン、不要になったオーバーフローチェーン、空リーフを回収するラウンド制のパス。スケジューラの "vacuum" タスクとして登録され、ゴミの量に応じたワークロードトリガを持ちます。[8.2 バキュームと到達可能性GC](8-Scheduler-and-Maintenance/8.2-Vacuum.md)

## サブシステム図

```mermaid
flowchart TD
    DI["DbInner src/core/db_inner.hpp"] -->|"TaskSpec を登録 register_task"| SC["Scheduler src/scheduler/scheduler.hpp"]
    DI -->|"プレースホルダを差し替え register_vacuum_task"| VC["バキューム登録 src/scheduler/vacuum.hpp"]
    VC -->|"実ボディと述語を登録"| SC
    SC -->|"優先度 0 で実行"| VR["run_vacuum_round src/scheduler/vacuum.cpp"]
    SC -->|"優先度 1 で実行"| CP["チェックポイントタスク DbInner のラムダ"]
    SC -->|"優先度 2 で実行"| DL["デッドロックスイープ DbInner のラムダ"]
    VR -->|"リーフ書き換えを記録しチェーンを解放"| WAL["WAL / ログマネージャ"]
    CP -->|"追記と切り捨て"| WAL
    DI -->|"ポイズン述語 set_wal_poison_check"| SC
    WAL -.->|"スティッキー I/O エラー"| SC
    SC -->|"失敗とバックオフを記録"| TL["テキストログ TextLog"]
```

## データフロー

1. **登録**: オープン時に `DbInner` がチェックポイント、バキューム(プレースホルダ)、デッドロックの3登録を組み立て、`src/scheduler/scheduler.hpp:Scheduler::register_task` で登録します。続いて `src/scheduler/vacuum.hpp:register_vacuum_task` がプレースホルダを名前で差し替え、実ボディとゴミ量ベースのワークロード述語に置き換えます(実行状態は引き継がれます)。
2. **スレッド起動**: `src/scheduler/scheduler.hpp:Scheduler::start` は、起動可能なタスク(非ゼロの間隔かワークロード述語を持つもの)が1つでもある場合にだけスレッドを生成します。判定は `src/scheduler/scheduler.hpp:Scheduler::can_trigger` です。全タスクが無効な設定ではスレッド自体が存在しません。
3. **期限判定と選択**: ループは起床のたびに `src/scheduler/scheduler.hpp:Scheduler::pick_locked` で、要求された実行を先に、次にトリガ期限到来のタスクを優先度順に選びます。優先度は vacuum 0、checkpoint 1、deadlock 2 で、バキュームがチェックポイントより先に走ります。フォアグラウンド側はしきい値 crossing のタイミングで `src/scheduler/scheduler.hpp:Scheduler::notify` を呼び、ループを起こします。
4. **実行**: `src/scheduler/scheduler.hpp:Scheduler::execute_locked` はスケジューラの mutex を解放した状態でボディを実行します(ボディ同士の直列化は別の `run_mutex_` が担う)。バキュームの場合、ボディは `src/scheduler/vacuum.hpp:run_vacuum_round` を1ラウンドだけ呼びます。
5. **バキュームラウンド**: ラウンド開始時に horizon(最古の生存スナップショット)を一度だけ読み、全リーフを評価してゴミ量で順位付けし、空リーフの回収と、しきい値を超えたリーフの書き換えを行います。ページ数クォンタムと時間クォンタム、あるいは `src/scheduler/scheduler.hpp:Scheduler::stop_requested` の停止フラグでラウンドは打ち切られます。
6. **結果と バックオフ**: ボディの戻り値 `src/scheduler/scheduler.hpp:TaskOutcome` とエラーは `src/scheduler/scheduler.hpp:Scheduler::finish_run_locked` が記録します。何もしなかった実行と失敗した実行は `src/scheduler/scheduler.hpp:Scheduler::apply_backoff_locked` により実効間隔が倍増し、仕事をした実行は設定間隔にリセットされます。
7. **WALポイズン時の停止**: `src/scheduler/scheduler.hpp:Scheduler::set_wal_poison_check` で配線された述語が真になると、`src/scheduler/scheduler.hpp:Scheduler::refresh_wal_block_locked` が遷移を一度だけ ERROR で記録し、以降 WAL依存タスク(checkpoint、vacuum)はスキップされます。WALに依存しないデッドロックスイープは走り続けます。
8. **停止**: `src/scheduler/scheduler.hpp:Scheduler::stop` は停止フラグを立ててスレッドを起こし、実行中のラウンドがページ単位の境界で終わるのを待って join します。新しい実行は始まりません。

## 共有データ型

タスク登録の形 `src/scheduler/scheduler.hpp:TaskSpec` がこのサブシステムの中心的な語彙です。スケジューラと `DbInner`、そしてバキューム登録はすべてこの構造を介してやり取りします。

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

重要なフィールドと不変条件:

- `name` は一意で、`register_task` の差し替えキーであり、`run_task_now` の宛先でもあります。差し替えても前任の実行状態(最終完了時刻、バックオフラダー、要求簿記)は保持されます。
- `interval` が 0 のタスクは時間トリガを持ちませんが、ワークロードトリガと明示要求では走ります。
- `priority` は小さいほど先に走り、組み込みタスクでは vacuum(0)が checkpoint(1)より先行することが固定されています。これは「チェックポイントがバキュームの圧縮済みページを永続化する」ための順序です。
- `wal_dependent` が真のタスクは WAL ポイズン時に停止対象になります。デッドロックスイープだけが偽です。
- `workload_due` はスケジューラの mutex を保持したまま評価されるため、安価で非ブロッキングでなければならず、スケジューラへ再入してはいけません。
- `run` は `TaskTrigger`(なぜ起動したか)を受け取り、`TaskOutcome` かエラーを返します。この2つの列挙型が、ボディとスケジューラの間の結果プロトコルです。

```cpp
enum class TaskOutcome { kDidWork, kIdle };
```

```cpp
enum class TaskTrigger { kInterval, kWorkload, kRequested };
```

バキューム側の結果型 `src/scheduler/vacuum.hpp:VacuumRoundResult` は、ラウンドの成果をスケジューラの idle/work 判定とテストの両方へ渡します。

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

4つのカウンタのいずれかが正であれば `did_work()` が真となり、スケジューラ側では `TaskOutcome::kDidWork` として扱われます。全てゼロなら `kIdle` で、次回間隔の倍増対象になります。

## 主要な設計判断

- **タスクは「何をするか」だけが違い、「どう予定されるか」は共通です。** スケジューラ本体はチェックポイントや待ちグラフについて無知であり、新しい保守作業は `TaskSpec` の登録として追加されます。バキュームのプレースホルダ差し替えがその実例です。
- **間隔は前回実行の「終了」から測ります。** 期限を過ぎた実行は合体(coalesce)され、遅れを取り戻すための連続実行は決して起きません。
- **何もしなかった実行と失敗した実行は、実効間隔を倍増させます。** 上限は設定間隔の8倍かつ `scheduler.backoff_max_seconds` です。述語が真のまま何もできないタスクがループを回し続けることも、失敗し続けるタスクが回り続けることもありません。失敗はログに残るだけで、スレッドもデータベースも殺しません。
- **WALポイズンは例外扱いです。** スティッキーI/Oエラーがラッチされた後は WAL依存タスクは成功し得ないため、停止を一度だけ記録してシャットダウンまでスキップします。デッドロックスイープだけは継続します。
- **`scheduler.enabled` のようなキーはありません。** 起動可能なタスクが1つでもあればスレッドが存在し、全て無効なら存在しません。スレッドが無い構成でも `run_task_now` は呼び出し側スレッドで同期実行として動作します。
- **バキュームの1ラウンドは有界です。** ページ数と時間のクォンタムで区切られ、horizon はラウンド開始時に固定されます。各ページの書き換えは PageRewrite レコードにより原子的で、すでに記録された作業は失敗しても残るため、失敗したラウンドはそのまま再試行できます。
- **隔離(quarantine)を挟んでから再利用します。** アンリンクされたツリーページの PageID は1オペレーションエポック隔離され、次ラウンド開始時に解放されます。

Sources:

- `src/scheduler/scheduler.hpp`
- `src/scheduler/vacuum.hpp`

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
