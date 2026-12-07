# トランザクション基盤

<details>
<summary>関連ソースファイル</summary>

- [`src/tx/lock_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/tx/lock_manager.hpp)
- [`src/tx/version_store.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/tx/version_store.hpp)
- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/storage/page.hpp)

</details>

トランザクション基盤は、同時実行制御のうち「版の可視性」と「書き込みの直列化」を担うサブシステムです。読み取り側は `src/tx/version_store.hpp:VersionStore` が担当し、トランザクション層([2 コア:公開APIとトランザクション実行](2-Core.md))からキーとスナップショットを受け取り、B-linkツリー([3 B-linkツリー](3-B-Link-Tree.md))内の版チェーンをたどって、そのスナップショットで見える版を返します。書き込み側の競合調整は `src/tx/lock_manager.hpp:LockManager` が担当し、キー単位の厳密な2相ロック(2PL)を待機付きで提供します。両者に共通する前提は、生成者・削除者のトランザクションIDを `DbInner` のステータステーブルで解決することと、ページラッチとキーロックを混ぜないことです。

このサブシステムへの入力はトランザクション層からの呼び出し(読み取り解決とロック取得/解放)であり、出力は可視版の値または表現(`ValueData`)、およびロック取得の成否(`LockResult`)です。永続化には直接関与しません — 版そのものの格納はツリーとページ層、耐久性は WAL 側の責務です。

## コンポーネント

- [5.1 バージョンストアと版チェーン](5-Transaction-Infrastructure/5.1-Version-Store.md) — `VersionStore` による可視性ウォーク。リーフ内セグメントからスピルバッチへ論理チェーンをたどり、スナップショットで見える版を判定します。
- [5.2 ロックマネージャ:待機する2PL](5-Transaction-Infrastructure/5.2-Lock-Manager.md) — `LockManager` によるキー単位の待機付き厳密2PL、FIFO待機キュー、デッドロック検出(待機時チェックと定期スイープ)と犠牲者選択。
- [5.3 メモリ予算とスピル](5-Transaction-Infrastructure/5.3-Memory-and-Spill.md) — トランザクションのメモリ予算管理と、予算超過時のペイロードのスピルファイルへの退避。

## サブシステム図

```mermaid
flowchart TD
    TX["トランザクション層 src/core/tx.cpp"] -->|"読み取り解決 get/resolve/scan"| VS["バージョンストア src/tx/version_store.hpp"]
    TX -->|"書き込み前 acquire / 終端時 release_all"| LM["ロックマネージャ src/tx/lock_manager.hpp"]
    DBI["DbInner src/core/db_inner.hpp"] -->|"ステータステーブル status_of"| VS
    DBI -->|"LockManager を保持しフックを設定"| LM
    VS -->|"チェーン訪問・スキャン"| TREE["B-linkツリー src/tree/tree.hpp"]
    TREE -->|"リーフ内セグメントとスピルバッチ"| PAGE["ページ表現 src/storage/page.hpp"]
    SCHED["DbInner のスケジューラタスク src/core/db_inner.cpp"] -->|"detect_deadlocks 定期呼び出し"| LM
    LM -->|"犠牲者・タイムアウトをテキストログへ"| LOG["EventFn イベントシンク"]
```

## データフロー

主要な経路は次のとおりです。

1. **単一キーの読み取り** — `src/core/tx.cpp:Tx::get` が `VersionStore` を構築し、`src/tx/version_store.hpp:VersionStore::get` を自トランザクションID・スナップショット・キーで呼びます。ウォークはツリーのチェーン訪問でリーフ内セグメントを新しい順に調べ、各版の生成者/削除者を `DbInner` のステータステーブル(`src/tx/version_store.cpp` が `inner.status_of(tx)` を参照)で判定します。セグメント内で決着しない場合のみ、`VersionStore::walk_batches` がスピルバッチへ進みます。
2. **ストリーム読み取りの解決** — `src/tx/version_store.hpp:VersionStore::resolve` は `get` と同じウォークを可視版の「表現」(`ValueData`)で止めます。`stream_get` はオープン時に一度だけ解決し、表現をリーフラッチの下からコピーしてからストリームを開きます。
3. **範囲スキャン** — `src/tx/version_store.hpp:VersionStore::scan_range` が `[start, end)` の各キーをスナップショット解決しキー順に返します。ストリーミング版は `VersionStore::scan_first_visible` をカーソルキーから繰り返し呼びます。
4. **書き込みのロック取得** — 書き込みに先立ち `src/core/tx.cpp` が `state.db->locks.acquire(state.id, key, mode)` を呼びます(`src/tx/lock_manager.hpp:LockManager::acquire`)。付与できない要求はキーごとのFIFO待機キューで眠り、ブロック直前にデッドロックの対象チェックが走ります。
5. **ロック解放** — トランザクションの終端遷移でのみ、`src/core/tx.cpp` が `LockManager::release_all` をトランザクションのロックキー一覧で呼びます(厳密2PL)。解放されたエントリでは付与パスが走り、保持者も待機者もいなくなったエントリは表から消去されます。
6. **デッドロックの定期検出** — `src/core/db_inner.cpp` のスケジューラタスクが `LockManager::detect_deadlocks` を周期的に呼び、待機グラフ全体のスイープで循環を解消します。犠牲者に選ばれたトランザクションは自分自身のアボート手続きで終了し、検出器が他トランザクションを直接アボートすることはありません。

```mermaid
sequenceDiagram
    participant T as "トランザクション層 Tx"
    participant V as "VersionStore"
    participant R as "ツリー Tree"
    participant S as "DbInner ステータステーブル"
    T->>V: "get(self, snapshot, key)"
    V->>R: "キーのチェーンをリーフラッチ下で訪問"
    V->>S: "生成者・削除者の状態を照会"
    S-->>V: "コミット済みか、コミット順序番号"
    V-->>T: "可視版の値、または不在"
```

## 共有データ型

### ロックのモードと結果(`src/tx/lock_manager.hpp`)

```cpp
enum class LockMode { kShared, kExclusive };
```

```cpp
enum class LockResult {
    kGranted,         // the lock is held by the requesting transaction
    kDeadlockVictim,  // the deadlock detector chose this transaction
    kTimeout,         // the per-request wait budget expired (02 5.3)
    kInterrupted,     // interrupt_all_waits() (shutdown) or teardown
};
```

出典: `src/tx/lock_manager.hpp:LockMode`、`src/tx/lock_manager.hpp:LockResult`

- `LockMode` は共有/排他の2モードのみで、競合するのは「少なくとも一方が排他」の場合だけです(`LockManager::conflicts`)。ページ・範囲・テーブルといった粗い粒度のロックは存在しません。
- `LockResult` のうち実際にロックを保持するのは `kGranted` だけです。それ以外(犠牲者・タイムアウト・中断)はすべて要求側トランザクションの終了を意味し、公開API上は `Error::TxAborted`(犠牲者・タイムアウト)または `Error::DbClosed`(中断)に写像されます。区別はこの型とテキストログの中にだけ残ります。

### スキャンが返す可視エントリ(`src/tx/version_store.hpp`)

```cpp
    struct VisibleEntry {
        std::string key;
        ValueData value;
    };
```

出典: `src/tx/version_store.hpp:VersionStore::VisibleEntry`

- `key` は実体化されたキー全体(ツリーのスキャンはキーを丸ごと渡す)、`value` は可視版の表現です。`scan_first_visible` が1ステップごとにこの形で返し、ストリーミングスキャンのカーソルはこのキーを保持して次ステップで再降下します。

### 版の値の表現(`src/storage/page.hpp`)

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

出典: `src/storage/page.hpp:ValueData`

- `stored` は版のセルに格納されたバイト列(値全体がセル内にある場合)、`total_length` は値の総長、`chain_head` は値オーバーフローチェーンの先頭ページIDで、値がセル内に収まっている場合は 0 です。
- `VersionStore::get` はこの表現から値を実体化して返し、`resolve` は表現そのものを返して呼び出し側(ストリーム)に実体化を委ねます。チェーンの実体化はリーフラッチの評価点の外で行わなければならないため、この分離が要ります。

## 主要な設計判断

- **読み取りはキーロックを取らず、書き手にブロックされません。** 可視性はスナップショットとステータステーブルだけで判定され、読み取りが待つのはリーフの読み取りラッチの間だけです。書き込み側の直列化はロックマネージャが一手に担います。
- **待機する2PLであり、no-wait 規則は廃止されました。** 付与できない要求はFIFOキューで眠るためデッドロックが起こり得ます。その代償として、ブロック直前の対象チェックとスケジューラによる定期スイープの2経路で検出します。対象チェックは遅延最適化にすぎず、正しさの担い手は定期スイープです。
- **ロックは終端遷移でのみ解放されます(厳密2PL)。** 再取得(同等以上のモード)は即座に成功し、共有から排他へのアップグレードは待機キューの先頭に並びます。
- **キーロック取得はツリー降下の前に行われます。** ページラッチを保持したままキーロックで待つスレッドは存在しない、というのがラッチとロックの分離の要の不変条件です。
- **ロック表は64ストライプに分割** され、ストライプごとに1つのミューテックスを持ちます。キーが重ならないトランザクション同士はロックマネージャ内部で直列化されません。解放時も取るストライプミューテックスは一度に1つだけです。
- **ウォークの結末は3値です。** 可視版が見つかった(`kVisible`)、削除者による拒否で不在が確定した(`kAbsent`)、セグメント内では決着しなかった(`kUndecided`)。スピルバッチへ進むのは `kUndecided` の場合だけで、この区別がスピル境界を越えるウォークを可能にしています。
- **シャットダウン時は全待機を割り込みます。** `LockManager::interrupt_all_waits` で待機者を起こし、`wait_for_waits_to_drain` で全員がロックマネージャを離れるまで待ってから、`DbInner` のシャットダウン用アボートパスが走ります。

Sources:

- src/tx/lock_manager.hpp
- src/tx/version_store.hpp
- src/storage/page.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
