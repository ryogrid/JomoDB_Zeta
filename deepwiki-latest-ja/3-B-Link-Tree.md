# B-linkツリー

<details>
<summary>関連ソースファイル</summary>

- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/storage/page.hpp)
- [`src/tree/tree.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/tree/tree.hpp)

</details>

B-linkツリーは、JomoDB-Z の唯一のストレージ構造である。データベースに別個のヒープやセカンダリインデックスはなく、バッファプール上のページ列で構成されるこのツリーのリーフセル自体が、キーとその MVCC バージョン列を保持するクラスタードインデックスである(`src/tree/tree.hpp:Tree`)。リーフでは、1 つのキーの全バージョンが新しい順に連続したセルとして並び、各セルが生成者/削除者のトランザクション ID を担う。グループが配置予算を超えると最古のバージョンはオーバーフローバッチ(バージョン連鎖)へこぼれ、リーフ内のセル列はそのキーの論理チェーンの最新セグメントにすぎなくなる。

制御とデータは主にトランザクション層から入る。トランザクション層はキーの排他ロックを保持したうえで、チェーン先頭の状態照会(`src/tree/tree.hpp:Tree::head_state`)と書き込みプリミティブ(insert/rewrite/mark/erase)を呼び分け、可視性判定はバージョンストアの担当である。ツリーが加えたすべてのページ変更は `PageChangeSink` を通じて報告され、トランザクション層の生理的 WAL 記録(physiological logging)に渡る。ページのバイト形式そのものは `src/storage/page.hpp` が担い、この層は形式だけを知ってツリーロジックを持たない。しきい値を超えたキー/値はオーバーフローチェーンに置かれ、この層のすべての比較はチェーン側の記述子プリミティブ経由で行われる。

## コンポーネント

- [3.1 ツリーの構造と操作](3-B-Link-Tree/3.1-Tree-Operations.md) — `Tree` クラスによるポイント検索・挿入・削除・範囲スキャン、ラッチ結合による降下、ページ分割とセパレータの掲示、ページ形式 `TreePage` の上に成り立つセル配置。
- [3.2 ページ差分と変更シンク](3-B-Link-Tree/3.2-Page-Diff-and-Change-Sink.md) — 変更前イメージのスナップショットと `PageChangeSink` によるページ変更の報告経路。生理的 WAL 記録への受け渡し。
- [3.3 オーバーフローチェーン](3-B-Link-Tree/3.3-Overflow-Chains.md) — 長いキー/値とスピルバッチを保持するオーバーフローチェーン(`OverflowChains`)と、記述子ベースの比較。

## サブシステム図

```mermaid
flowchart TD
    TX["トランザクション層(キーの排他ロックを保持)"]
    VS["バージョンストア(可視性判定)"]
    TREE["src/tree/tree.hpp: Tree"]
    CHAINS["src/tree/overflow_chain.hpp: OverflowChains"]
    SINK["src/tree/page_change_sink.hpp: PageChangeSink"]
    PAGE["src/storage/page.hpp: TreePage / OverflowPage"]
    BP["src/storage/buffer_pool.hpp(バッファプール、DbInner 経由)"]
    WAL["WAL 記録(トランザクション層の生理的記録)"]

    TX -->|"head_state と書き込みプリミティブ"| TREE
    VS -->|"visit_chain / scan_chains"| TREE
    TREE -->|"チェーンの生成・読取・解放と比較"| CHAINS
    TREE -->|"ページの取得とラッチ(PageGuard)"| BP
    TREE -->|"セル形式の読み書き"| PAGE
    CHAINS -->|"オーバーフローページの形式"| PAGE
    TREE -->|"変更したページを報告"| SINK
    SINK -->|"生理的レコードとして記録"| WAL
```

## データフロー

読み取りの経路:

1. バージョンストアなどが `src/tree/tree.hpp:Tree::visit_chain` または `src/tree/tree.hpp:Tree::scan_chains` を呼ぶ。ツリーは共通降下 `src/tree/tree.hpp:Tree::locate` で対象リーフへ到達する。
2. リーフの読み取りラッチの下でキーのバージョン列がコピーされ、コールバックへ渡される。これが可視性評価の評価点であり、どのバージョンが見えるかの判定自体はバージョンストアが行う。

書き込みの経路:

1. トランザクション層が `src/tree/tree.hpp:Tree::head_state` でチェーン先頭の生成者/削除者と値表現を取得し、キーロックの下で書き込み内容を決める。
2. 書き込みプリミティブ(`src/tree/tree.hpp:Tree::insert_version`、`rewrite_version_value`、`mark_head_deleted`、`erase_version`、`clear_deleter`)が書き込みモードで降下し、リーフの変更前イメージをスナップショットする。
3. 挿入や書き換えでグループがスピル予算を超える場合は、先に `src/tree/tree.hpp:Tree::spill_group_if_needed` が最古のバージョン群を 1 つの新しいバッチへ移し、シンク経由でリーフ変更より前に公開する。
4. セルがリーフに収まらなければ `src/tree/tree.hpp:Tree::split_leaf` / `split_internal` が分割し、`src/tree/tree.hpp:Tree::post_separator` がセパレータを親へ掲示する。ルートの付け替えは `src/tree/tree.hpp:Tree::install_root` が DbInner のルートラッチ経由でのみ行う。
5. バッチ内にいるバージョンへの補償(undo)は `src/tree/tree.hpp:Tree::batch_copy_compensate` がバッチコピーで処理する。
6. 変更されたページはすべて `PageChangeSink` へ報告され、呼び出し側が WAL に記録する。vacuum の `src/tree/tree.hpp:Tree::unlink_empty_leaf` も同じ経路で構造変更を報告するが、孤児チェーンの解放は呼び出し側の責務である。

```mermaid
sequenceDiagram
    participant TX as "トランザクション層"
    participant TREE as "Tree"
    participant BP as "バッファプール"
    participant SINK as "PageChangeSink"

    TX->>TREE: "head_state(key) で先頭状態を照会"
    TREE->>BP: "読み取りラッチでリーフを取得"
    BP-->>TREE: "PageGuard"
    TREE-->>TX: "HeadState(生成者、削除者、値表現)"
    TX->>TREE: "insert_version(key, value, creator, sink)"
    TREE->>BP: "書き込みラッチでリーフを再取得"
    TREE->>TREE: "変更前イメージをスナップショットし、必要ならスピル"
    TREE->>SINK: "変更したページを報告"
    SINK-->>TX: "呼び出し側が WAL に記録"
```

## 共有データ型

このサブシステムの語彙は、セルに何が物理的に格納されているかを表す記述子と、ツリーがコピーして返すバージョン情報である。

`src/storage/page.hpp:KeyDescriptor` — セルやページヘッダに物理的に格納されたバイト列、その文字列全体の長さ、残りを保持するオーバーフローチェーンの先頭をまとめた記述子である。

```cpp
struct KeyDescriptor {
    std::span<const std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool complete() const { return chain_head == 0; }
};
```

- `stored` はセル内に実際に置かれたバイト列で、`chain_head` が 0 でなければ先頭 64 バイトのプレフィックスにすぎない。
- `total_length` は文字列全体の長さで、0 は「文字列なし」(最左の疑似セルやハイキーを持たないページ)を表す。本物のキーやセパレータは決して空でない。
- `chain_head` が 0 のとき格納バイト列が文字列全体であり(`complete()`)、表現は文字列としきい値だけから決まる純粋な関数である。

`src/storage/page.hpp:ValueData` — バージョンの値表現の所有形である。

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

- `stored` はセルに格納されたバイト列で、`chain_head` が 0 なら値全体、そうでなければ空であり、値の本体は値オーバーフローチェーン側にある。
- 書き込みプリミティブは値そのものではなくこの表現形を受け取り、呼び出し側がチェーン生成を済ませたうえで渡す。

`src/tree/tree.hpp:Tree::VersionInfo` — リーフからコピーして取り出した 1 バージョンである。

```cpp
    struct VersionInfo {
        std::vector<std::byte> value;
        std::uint64_t value_length = 0;
        PageId value_chain_head = 0;
        TxId creator = 0;
        TxId deleter = 0;
        PageId version_chain_head = 0;

        // The version's value representation in owned form.
        ValueData value_data() const {
            return ValueData{value, value_length, value_chain_head};
        }
    };
```

- `creator` / `deleter` は生成者/削除者のトランザクション ID で、可視性規則はこれをステータステーブルで解決する。
- `version_chain_head` はリーフ内セグメントの最後(グループ最古のセル)でのみ意味を持ち、最新のスピルバッチを指す。バージョンストアは未決定の可視性ウォークをここから続ける。

`src/tree/tree.hpp:Tree::HeadState` — キーロックの下で読まれるチェーン先頭の状態で、トランザクション層はこの答えから書き込み内容を決める。

```cpp
    struct HeadState {
        bool exists = false;
        TxId creator = 0;
        TxId deleter = 0;
        std::optional<ValueData> value;
        std::uint64_t key_length = 0;
        PageId key_chain_head = 0;
        std::vector<std::byte> key_stored;
    };
```

- `value` は先頭の値表現(格納バイト列とチェーン先頭)で、バイト列そのものが必要な呼び出し側は `Tree::chains()` 経由で実体化する。
- `key_length` / `key_chain_head` / `key_stored` はキー自身の記述子フィールドで、挿入経路が既存のキーチェーンを新しいバージョンに再利用するためにある。

## 主要な設計判断

- **ツリーがストレージそのものである。** 別個のヒープはなく、リーフセルが MVCC バージョンセルである。1 キーの全バージョンは 1 リーフ内に新しい順で連続し、分割点は決してチェーンの内部には選ばれない(`src/tree/tree.hpp:Tree::insert_version`)。
- **可視性判定はツリー層の仕事ではない。** ツリーはチェーンの仕組み(位置特定、先頭への挿入、その場での書き換え、削除マーク、バージョン除去)を所有するが、スナップショットに見えるバージョンの決定はバージョンストアが行う。例外はテスト用の最新状態の便宜形 `put()` / `erase()` のみである。
- **プレフィックス比較で全体を決めない。** セパレータは緩和された不変条件の下で短縮されたプレフィックスであり、この層のすべての比較はチェーン側の記述子プリミティブを経由する。プレフィックスの比較結果だけで、文字列全体でしか決まらないことを決めることはない。
- **ページ形式とツリーロジックの分離。** `src/storage/page.hpp` はバイト形式だけを知り、ファイル・バッファプール・ツリーのいずれにも依存しない。リーフセルの固定部は 56 バイトで、キーの総長/チェーンヘッド、値の総長/チェーンヘッド、生成者、削除者、バージョンチェーンヘッドの 7 フィールドを保持する。
- **引数検証は公開 API と同一だが、サイズ上限はこの層で強制しない。** キーは空でない任意のバイト列であり(UTF-8 の条件はない)、構成で決まるサイズ上限の強制はトランザクション層の担当である(`src/tree/tree.hpp:validate_key_arg`)。
- **ルートの変更は 1 か所だけ。** ルートの付け替えは DbInner のルートラッチ経由でのみ行われ、祖先は常に共有ラッチ、排他ラッチは対象リーフかセパレータ掲示ノードだけというラッチ規律に従う。

Sources:

- src/storage/page.hpp
- src/tree/tree.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
