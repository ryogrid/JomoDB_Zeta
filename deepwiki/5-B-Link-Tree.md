# B-linkツリーとオーバーフロー

<details>
<summary>関連ソースファイル</summary>

- [`design-mvcc/06-overflow-storage.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/design-mvcc/06-overflow-storage.md)
- [`jomodb-design/03-b-link-tree.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/03-b-link-tree.md)
- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/storage/page.hpp)
- [`src/tree/overflow_chain.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/tree/overflow_chain.hpp)
- [`src/tree/tree.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/tree/tree.hpp)

</details>

このサブシステムは、データベースの実データを保持する唯一の構造である。ヒープや別表は無く、単一の B-link ツリー(Lehman & Yao)がそのままストレージであり、リーフページがキーと値の MVCC バージョンセルを直接保持するクラスタ化インデックスになっている。ツリー層(`src/tree/tree.hpp:Tree`)はバッファプール上のページに対して点検索・挿入・削除・範囲スキャンを行い、ラッチ結合による下降、分割時のセパレータ掲示、ルート変更は `DbInner` のルートラッチ経由、というラッチプロトコルに従う。

セルに収まらないバイト列はオーバーフローチェーンに置かれる。キーと値はどちらも任意のバイト列で、上限はデフォルト 10 GiB(設定で変更可能)であり、ページに収まるかどうかは内部表現の問題にすぎない。長いキーは 64 バイトのプレフィックスをセルに残して残りをキーチェーンに、長い値はバージョンごとの値チェーンに、古いバージョンの溢れはバージョン・バッチに格納される。チェーンの読み書き・比較・解放はすべてチェーン・モジュール(`src/tree/overflow_chain.hpp:OverflowChains`)が一手に担い、ツリー・バージョンストア・トランザクション層・リカバリはこのモジュール経由でチェーンを扱う。ツリー層が加えたすべてのページ変更は `PageChangeSink` を通じて報告され、トランザクション層の生理的(フィジオロジカル)WAL 記録に使われる。可視性(どのバージョンがスナップショットに見えるか)はツリー層の仕事ではなく、バージョンストアの担当である。

## コンポーネント

- [5.1 B-linkツリー本体](5-B-Link-Tree/5.1-Tree-Core.md) — `Tree` クラスによる下降・分割・セパレータ掲示、リーフ内のバージョンセグメントとライタープリミティブ(`insert_version`、`rewrite_version_value`、`mark_head_deleted` など)。
- [5.2 オーバーフローチェーン](5-B-Link-Tree/5.2-Overflow-Chains.md) — `OverflowChains` / `ChainWriter` / `ChainReader` による write-once なチェーンページ(ページ種別 3)の書き込み・厳密な読み取り・記述子比較・解放と、スピルバッチの形式。
- [5.3 ページ差分と変更シンク](5-B-Link-Tree/5.3-Page-Diffs.md) — `PageChangeSink` がツリー層のページ変更をトランザクション層の WAL キャプチャへ中継する仕組み。

## サブシステム図

```mermaid
flowchart TD
    TX["トランザクション層 tx/"] -->|"insert_version / visit_chain"| TREE["ツリー本体 src/tree/tree.hpp Tree"]
    VS["バージョンストア tx/version_store.hpp"] -->|"チェーンの生成 読み取り 解放"| CHAINS["チェーンモジュール src/tree/overflow_chain.hpp OverflowChains"]
    TREE -->|"chains 経由でチェーン操作"| CHAINS
    TREE -->|"ラッチ結合でページ取得"| POOL["バッファプール storage/buffer_pool.hpp"]
    CHAINS -->|"ページの確保と取得"| POOL
    TREE -->|"変更を報告"| SINK["変更シンク src/tree/page_change_sink.hpp PageChangeSink"]
    CHAINS -->|"初回公開 PageImage を報告"| SINK
    SINK -->|"生理的 WAL 記録"| TX
    TREE -->|"ルート PageID とページ種別簿記"| INNER["DbInner core/db_inner.hpp"]
    CHAINS -->|"ページ種別簿記"| INNER
```

## データフロー

主要な経路は次のとおりである。

1. **大きな値の書き込み**: トランザクション層がキーの排他ロックを取ったうえで、まず値チェーンを完成させる(`src/tree/overflow_chain.hpp:OverflowChains::write_chain`)。次に `src/tree/tree.hpp:Tree::insert_version` がリーフへ下降し、新しいバージョンセルをチェーンの先頭に据える。セルがチェーン先頭 PageID を名指しする前にチェーンが完成していることが、原子性の前提である。
2. **読み取り**: `src/tree/tree.hpp:Tree::visit_chain` がリーフの読みラッチの下でキーのバージョン列(新しい順)をコピーしてバージョンストアへ渡し、可視バージョンの判定はバージョンストアが行う。値がチェーン化されている場合は先頭 PageID と総長だけをラッチの下でコピーし、ラッチを解放してから `src/tree/overflow_chain.hpp:OverflowChains::read_chain` で 1 フレームずつストリーミングする。
3. **範囲スキャン**: `src/tree/tree.hpp:Tree::scan_chains` が開始キーのリーフへ一度だけ下降し、右リンクをラッチ結合でたどりながらキー昇順にバージョン列を訪問する。
4. **スピル**: `insert_version` や `rewrite_version_value` でリーフ内セグメントが配置予算を超えそうになると、`Tree::spill_group_if_needed` が最も古いバージョン群を 1 つのバッチとして `src/tree/overflow_chain.hpp:OverflowChains::write_batch` で書き出し、セグメント末尾セルの `version_chain_head` からリンクする。バッチ側のバージョンに対する補償操作はバッチコピー(`Tree::batch_copy_compensate`)で行う。
5. **キー比較**: 下降・二分探索・スキャン境界判定のすべての比較は `src/tree/overflow_chain.hpp:OverflowChains::compare` の記述子プリミティブを通る。格納プレフィックスが一致した場合だけチェーンをたどるため、プレフィックス比較が完全な文字列でしか決まらない事柄を決めることはない。
6. **ストリーミング書き込み**: `stream_put` は `src/tree/overflow_chain.hpp:ChainWriter` が値チェーンを 1 ページずつ組み立てる。ページは後継が確保された時点で公開され(1 ページの公開遅延)、`ChainWriter::finish` が末尾を公開する。読み側は前方専用カーソルの `src/tree/overflow_chain.hpp:ChainReader` が担う。
7. **解放**: 参照が消えたチェーンは `src/tree/overflow_chain.hpp:OverflowChains::free_chain` が直接(無ログで)解放する。バキュームは空リーフの切断に `src/tree/tree.hpp:Tree::unlink_empty_leaf` を使い、孤立したチェーン先頭は呼び出し側がログ記録後に解放する。

## 共有データ型

コンポーネント間で受け渡される中心的な語彙は、セルやページヘッダに格納されるバイト列の「表現」を表す 2 つの記述子と、スピルバッチのレコード形式である。

格納キー記述子。格納バイト列・総長・チェーン先頭の 3 つで 1 つのバイト列を denote し、表現は文字列と閾値の純粋関数である(`src/storage/page.hpp:KeyDescriptor`、109 行目)。

```cpp
struct KeyDescriptor {
    std::span<const std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool complete() const { return chain_head == 0; }
};
```

- `stored`: セルまたはページヘッダに物理的に格納されたバイト列(キー全体、または 64 バイトのプレフィックス)。
- `total_length`: denote されるバイト列全体の長さ。0 は「文字列なし」(最左の疑似セル、ハイキーを持たないページ)を意味し、実キーやセパレータが空になることはない。
- `chain_head`: 残りのバイト列を保持するオーバーフローチェーンの先頭 PageID。0 のとき格納バイト列が文字列全体である。
- 不変条件: `chain_head == 0` なら格納長は総長に等しく、そうでなければ格納長は `kKeyPrefixBytes`(64)である。

値の表現の所有形式(`src/storage/page.hpp:ValueData`、123 行目)。

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

- `stored`: バージョンのセルに格納されたバイト列。`chain_head` が 0 のとき値全体、そうでないとき空である。
- `total_length`: 値全体の長さ。`chain_head`: 値チェーンの先頭 PageID で、0 のとき値はセル内に格納されている。
- `Tree::VersionInfo` やライタープリミティブはこの形式で値表現を受け渡し、ツリー層はバイト列そのものではなく表現を操作する。

スピルバッチの 1 レコード(`src/tree/overflow_chain.hpp:VersionRecord`)。

```cpp
struct VersionRecord {
    TxId creator = 0;
    TxId deleter = 0;
    ValueData value;

    bool operator==(const VersionRecord&) const = default;
};
```

- バッチのバイト列はレコードの連結(新しい順)であり、ディスク上では 32 バイトの固定部(creator、deleter、値の総長、値チェーン先頭)に格納値バイト列が続く。
- キーは格納されない。バッチは 1 つのキーに属し、それを名指しする参照によってのみ到達できる。

## 主要な設計判断

- **ツリー自体がストレージである**。ヒープは無く、二次インデックスも無い。リーフセルがバージョンそのものであり、オーバーフローはページ外格納としてこれにぶら下がる。
- **表現は長さの純粋関数である**。インライン閾値(キー 1,024 バイト、値 1,024 バイト、プレフィックス 64 バイト)はコンパイル時定数でディスク形式の一部であり、表現を決めるフラグビットは存在しない。総長フィールドはすべて 64 ビットである。
- **値は最新バージョンだけがインラインになる**。古いバージョンが残るとセグメントが 1 ページに収まらなくなるため、追い越されたバージョンの値は変換されて独自の値チェーンを持つ。バージョンごとにチェーンは独立で、重複排除はしない(寿命をバージョン単位に保つため)。
- **キーチェーンはキーの全バージョンで共有される**が、セパレータは共有しない。セパレータは隣接キーの共通プレフィックスから切り出した短縮文字列であり、分割はキーチェーンをコピーしない。
- **チェーンは write-once で、WAL 記録は初回公開の `PageImage` のみ**。多ギガバイトの記録は存在せず、大きな `Put` の WAL 量はデータの約 1 倍である。解放は無ログで、参照の除去が先行する(reference-removal-first)。
- **チェーン解放の安全性は可視性が担保する**。値チェーンとキーチェーンはスナップショットの pin によって保護され隔離期間(epoch)を必要としないが、投機的にたどられるバージョンバッチだけは操作 epoch による quarantine を経て解放される。
- **比較は常に厳密である**。セパレータに対する不変条件は「左部分木の最大値より大きく、右部分木の最小値以下」という緩和形に置き換えられ、すべての経路判定は denote された文字列同士の比較として行われる。

Sources:

- design-mvcc/06-overflow-storage.md
- jomodb-design/03-b-link-tree.md
- src/storage/page.hpp
- src/tree/overflow_chain.hpp
- src/tree/tree.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
