# トランザクションと並行性制御

<details>
<summary>関連ソースファイル</summary>

- [`design-mvcc/01-mvcc-2pl.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/01-mvcc-2pl.md)
- [`design-mvcc/02-deadlock-detection.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/02-deadlock-detection.md)
- [`src/tx/lock_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/tx/lock_manager.hpp)
- [`src/tx/version_store.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/tx/version_store.hpp)
- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/storage/page.hpp)

</details>

このサブシステムは、複数トランザクションが同じキーを同時に読み書きしても壊れないための規律を担います。設計の核は仕事の分担です。書き込み(`Put` / `Delete`)は厳密な2相ロック(strict 2PL)で直列化し、読み取り(`Get` / `ScanRange`)はキーロックを一切取らず、トランザクション開始時点のスナップショットに見えるバージョンを MVCC の可視性規則で選びます(`design-mvcc/01-mvcc-2pl.md` セクション1)。結果として得られる分離レベルは、読み取りについてのスナップショット分離と、書き込みについての strict 2PL の組み合わせであり、書き込みスキュー(write skew)は起こり得ることが設計上明言されています。

制御の入口はトランザクション層です。書き込みはまず `src/tx/lock_manager.hpp:LockManager` にキー単位の排他ロックを要求し、許可されてから B-link ツリーへ降りてバージョンセルを操作します。読み取りは `src/tx/version_store.hpp:VersionStore` がツリー内のバージョン連鎖を辿り、生成者・削除者のトランザクションIDを `DbInner` の状態表(status table)で解決して可視性を判定します。ロック要求が待つようになったことでデッドロックが可能になったため、ロックマネージャ自身が待機グラフ(wait-for graph)の検出機構を持ち、バックグラウンドスケジューラが周期的にスイープを駆動します(`design-mvcc/02-deadlock-detection.md` セクション3)。

## コンポーネント

- [6.1 MVCCとバージョンストア](6-Concurrency-Control/6.1-MVCC-Version-Store.md) — バージョン連鎖の配置(リーフ内セグメントとオーバーフローへのスピル)、スナップショットとコミットシーケンス、状態表と可視性規則を `src/tx/version_store.hpp:VersionStore` がどう実装するか。
- [6.2 ロックマネージャとデッドロック検出](6-Concurrency-Control/6.2-Lock-Manager-Deadlock.md) — `src/tx/lock_manager.hpp:LockManager` のストライプ化されたロック表、FIFO 待機キュー、待機グラフの構築・再検証・犠牲者選択、タイムアウトと割り込み。
- [6.3 メモリ予算とスピルファイル](6-Concurrency-Control/6.3-Memory-Budget-and-Spill.md) — トランザクションのメモリ使用に対する予算管理と、超過分をディスクへ逃がすスピルの仕組み。

## サブシステム図

```mermaid
flowchart TD
    TX["トランザクション層 Tx / DbInner"]
    LM["LockManager src/tx/lock_manager.hpp"]
    VS["VersionStore src/tx/version_store.hpp"]
    ST["状態表 DbInner status table"]
    TREE["B-link ツリー src/tree/tree.hpp"]
    SCHED["バックグラウンドスケジューラ"]
    TX -->|"Put/Delete: 排他ロック要求 acquire"| LM
    LM -->|"LockResult で許可/犠牲者/タイムアウトを返す"| TX
    TX -->|"Get/ScanRange: スナップショット読み取り"| VS
    VS -->|"生成者/削除者の状態を解決"| ST
    VS -->|"連鎖を辿る chain visit(読みラッチ)"| TREE
    TX -->|"ロック保持下でバージョンセルを書く"| TREE
    SCHED -->|"detect_deadlocks() を周期実行"| LM
    TX -->|"コミット時に committed@csn を公開"| ST
```

## データフロー

書き込み経路(`Put` の例):

1. トランザクション層が `src/tx/lock_manager.hpp:LockManager::acquire` にキーの排他ロックを要求します。競合がなければ即座に許可され、競合すればそのキーの FIFO 待機キューに入って待ちます(旧設計の no-wait 規則は廃止されました)。
2. ロックを保持したままツリーへ降り、連鎖の先頭セルの状態に応じた書き手の規則(`design-mvcc/01-mvcc-2pl.md` セクション5.3)で新しいバージョンセルを挿入するか、値をインプレースで書き換えます。セグメントが配置予算を超える場合は、同じ操作の中で古いバージョンがバッチへスピルします。
3. コミット時は WAL の Commit レコードを追記してフラッシュした後に、状態表へ `committed@csn` を公開し、それから `src/tx/lock_manager.hpp:LockManager::release_all` で全ロックを一括解放します。この公開ステップが他トランザクションから見える可視化点です。

読み取り経路(`Get` の例):

1. トランザクション層が `src/tx/version_store.hpp:VersionStore::get` を、自トランザクションIDと開始時に固定されたスナップショットシーケンスで呼びます。キーロックは取りません。
2. バージョンストアはリーフの読みラッチの下で連鎖の最新セグメントを新しい順に辿り、各バージョンについて生成者テストと削除者テスト(`design-mvcc/01-mvcc-2pl.md` セクション5.1)を状態表で評価します。セグメント内で決着しなければ、ラッチを解放した後にスピルバッチへ歩行を続けます。
3. 可視と判定された最初のバージョンの値が答えになります。削除者による棄却(deleter-reject)で歩行が止まった場合、そのキーはそのスナップショットでは存在しないものとして扱われます。読み取りは書き手にブロックされることが決してありません。
4. `ScanRange` も同じ歩行をキー順に繰り返すだけであり、`src/tx/version_store.hpp:VersionStore::scan_range` が `[start, end)` のスナップショット内容を返します。スナップショットより後に挿入・コミットされたキーは現れず、後に削除されたキーもスナップショット時点の値で現れるため、ファントムは生じません。

デッドロック解決の経路:

1. あるロック要求がブロックされそうになると、その場で自トランザクションを通るサイクルだけを探す対象限定チェック(on-wait check)が走ります。これは遅延最適化であり、正式な機構は次の周期スイープです。
2. バックグラウンドスケジューラが `deadlock.detection_interval_ms`(デフォルト100ms)ごとに `src/tx/lock_manager.hpp:LockManager::detect_deadlocks` を呼び、全ストライプを走査して待機グラフを構築し、サイクルを探します。
3. 見つかったサイクルは、犠牲者を立てる前に実テーブルに対して再検証されます。スナップショットはストライプごとの瞬間の合成であり、辺同士が同時には存在しなかった可能性があるためです。再検証を通ったサイクルについてのみ、犠牲者の待機者にフラグが立てられます。
4. 犠牲者に選ばれたトランザクションは自スレッドで目覚め、通常のアボート手続きを自分で実行します。検出器が他トランザクションを直接アボートすることはありません。ブロックされていた操作は公開API上 `Error::TxAborted` を返します。

## 共有データ型

`src/tx/lock_manager.hpp:LockResult` はロック取得の結果であり、`kGranted` のときだけロックが保持されます。それ以外の結果はすべて要求側トランザクションの終了を意味しますが、公開APIのエラー分類は変えず、デッドロック犠牲者とタイムアウトはどちらも `Error::TxAborted` として報告され、区別はこの型とテキストログの中だけに残ります。

```cpp
enum class LockResult {
    kGranted,         // the lock is held by the requesting transaction
    kDeadlockVictim,  // the deadlock detector chose this transaction
    kTimeout,         // the per-request wait budget expired (02 5.3)
    kInterrupted,     // interrupt_all_waits() (shutdown) or teardown
};
```

`src/tx/lock_manager.hpp:LockMode` はロックのモードです。2つのモードが競合するのは少なくとも一方が排他である場合に限ります(`src/tx/lock_manager.hpp:LockManager::conflicts`)。データパスの読み取りは共有ロックを取りませんが、ロックマネージャの契約としては共有モードと、共有から排他へのアップグレード規則も保持されています。

```cpp
enum class LockMode { kShared, kExclusive };
```

`src/storage/page.hpp:ValueData` はバージョンの値の「表現」です。バージョンストアの歩行は値そのものではなくこの表現を返し、実体化は呼び出し側がリーフのラッチの外で行います。`stream_get` はオープン時に一度だけ解決した表現へ束縛されます。

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

- `stored` — セル内に格納されたバイト列です。`chain_head` が 0 のとき値全体、それ以外のときは空です。
- `total_length` — 値の全長です。表現がオーバーフローチェーンを指す場合も全体の長さが分かります。
- `chain_head` — 値オーバーフローチェーンの先頭 PageID で、値がセル内にある場合は 0 です。

不変条件: `chain_head == 0` のとき `stored` が値の全バイトを保持し、`chain_head != 0` のとき実バイトはチェーン側にのみ存在します。

`src/tx/version_store.hpp:VersionStore::VisibleEntry` はストリーミングスキャンの1ステップの結果であり、実体化されたキーと、可視バージョンの表現を組にして返します。

```cpp
    struct VisibleEntry {
        std::string key;
        ValueData value;
    };
```

また、バージョンのメタデータ自体はセル内に生成者IDと削除者IDの2つだけを持ち、コミットシーケンスはセルに保存されません。可視性は常に、IDを状態表で解決して判定します(`design-mvcc/01-mvcc-2pl.md` セクション4.1)。

## 主要な設計判断

- **書き込みは待つ。** 旧設計の no-wait 規則は廃止され、競合するロック要求はブロックします。これが本設計で最も大きな振る舞いの変更であり、デッドロック検出が存在する理由そのものです。
- **読み取りはロックしない。** `Get` / `ScanRange` はキーロックを取らず、読み取り専用トランザクションが書き手にアボートさせられることはなくなりました。代償として書き込みスキューが起こり得ます。直列化可能性が必要なアプリは、共通キーを書くことで直列化する必要があります。
- **first-writer-wins は採用しない。** 後発の書き手は先行者を失敗させるのではなく待たせ、先行者のコミット後に新しい先頭バージョンを置き換えます。ただし `Put` は最新状態に作用し `Get` はスナップショットを読むため、スナップショットから導いた値がより新しいコミット済みの値を上書きする、いわゆる lost update はアプリケーションレベルでは起こり得ます。
- **公開(publication)が可視化点。** コミットは WAL フラッシュで耐久化され、その後の状態表への公開で初めて他者から見えるようになります。コミット時にページを書き換えることは決してありません。
- **検出対象はキーロックだけ。** ページラッチは検出から意図的に除外されています。これが成り立つ要は「ページラッチを保持したままキーロックを待つスレッドは存在しない」という条項であり、トランザクション層はツリーへ降りる前にロックを取得することでこれを守ります。
- **犠牲者は自分でアボートする。** 検出器は他トランザクションの待機者にフラグを立てるだけで、実際のアボート手続きは犠牲者自身のスレッドが通常の手順で実行します。スレッドをまたいだトランザクション状態の操作は設計のどこにも存在しません。
- **保持期間は最古のスナップショットに縛られる。** 死んだバージョンの回収はバキュームの仕事であり、その地平線(horizon)は最古の生存スナップショットです。長寿命の読み取り専用トランザクションは、その開始後に作られたすべてのバージョンを保持し続けます。

他のセクションとの関係: バージョンセルの物理配置とスピルは [5 B-linkツリーとオーバーフロー](5-B-Link-Tree.md)、バージョンの書き込みがどう記録・復旧されるかは [7 WALとリカバリ](7-WAL-and-Recovery.md)、死んだバージョンの回収スケジュールは [8 バックグラウンド処理](8-Background-Processing.md) を参照してください。

Sources:

- design-mvcc/01-mvcc-2pl.md
- design-mvcc/02-deadlock-detection.md
- src/tx/lock_manager.hpp
- src/tx/version_store.hpp
- src/storage/page.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
