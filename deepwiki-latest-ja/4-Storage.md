# ページとストレージ

<details>
<summary>関連ソースファイル</summary>

- [`src/storage/buffer_pool.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/storage/buffer_pool.hpp)
- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/2551acf6928d3835c21c5a9cbaa2f033e1f0c9ec/src/storage/page.hpp)

</details>

ページとストレージは、JomoDB_Zeta のすべての永続データが通る層です。データは 4 KiB の固定長ページ(`src/storage/page.hpp:kPageSize` = 4096)を単位とし、ページイメージのバイト形式を定義するコーデック層(`TreePage`、`OverflowPage`)と、そのページをメモリ上にキャッシュしてディスクとの間で出し入れするバッファプール(`BufferPool`)から構成されます。バッファプールは B-link ツリーと DB ファイルの間の唯一の経路であり、ツリーはファイルへ直接アクセスしません。

制御の入口はツリーからの `BufferPool::fetch` / `new_page` で、出口はディスクマネージャ経由の DB ファイルへの位置指定書き込みです。横方向には、ダーティページの書き戻し前に WAL を所定の LSN までフラッシュさせるフック(`WalFlushHook`)を通じて WAL 層と結びつき、チェックポイントとはダーティページ表(DPT)のスナップショットと指定ページのフラッシュで結びつきます。リカバリは `load_image` によって、通常の `fetch` では読めないページへ PageImage レコードの内容を直接インストールできます。

## コンポーネント

- [4.1 ページ形式](4-Storage/4.1-Page-Format.md) — 4 KiB ページのバイトレイアウト、スロット構造、リーフ/内部/オーバーフローの各セル形式とチェックサムを定義するコーデック層(`src/storage/page.hpp`)。
- [4.2 バッファプールとClock退避](4-Storage/4.2-Buffer-Pool.md) — フレーム管理、ピンとラッチを担う RAII ハンドル `PageGuard`、Clock 退避、書き戻しと DPT 記録を行う `BufferPool`(`src/storage/buffer_pool.hpp`)。
- [4.3 ディスクマネージャとファイル](4-Storage/4.3-Disk-Manager-and-Files.md) — DB ファイルと WAL セグメントへの位置指定 I/O を担うディスクマネージャとファイル配置。
- [4.4 メタページ](4-Storage/4.4-Meta-Page.md) — ページ 0 と 1 に置かれる 2 つのメタページコピーと、再起動に必要な情報(リカバリ開始 LSN など)の保持形式。
- [4.5 空き容量マップ](4-Storage/4.5-Free-Space-Map.md) — ページごとの空き容量を追跡し、挿入先リーフの選択やバキュームに使われる空き容量マップ(FSM)。

## サブシステム図

```mermaid
flowchart TD
    TREE["B-linkツリー(上位層)"]
    BP["BufferPool src/storage/buffer_pool.hpp"]
    PG["PageGuard(ピン+ラッチのRAIIハンドル)"]
    CODEC["TreePage / OverflowPage src/storage/page.hpp"]
    DM["DiskManager src/storage/disk_manager.hpp"]
    DBF[("DBファイル(ページイメージ)")]
    WALHOOK["WalFlushHook(WALフラッシュ要求)"]
    CKPT["チェックポイント(DPTスナップショット取得)"]

    TREE -->|"fetch / new_page"| BP
    BP -->|"PageGuardを返す"| PG
    PG -->|"bytes()でページイメージへアクセス"| CODEC
    BP -->|"ミス時の読み込み / 書き戻し"| DM
    DM --> DBF
    BP -->|"書き戻し前にWALルールを強制"| WALHOOK
    CKPT -->|"snapshot_dirty_pages / flush_pages"| BP
```

## データフロー

ページ取得から書き戻しまでの主要な経路は次のとおりです。

1. ツリーは `src/storage/buffer_pool.hpp:BufferPool::fetch` を呼ぶ。これがツリーにとっての唯一の入口で、内部の `BufferPool::get_frame` がページテーブルを引き、ヒットすればそのまま、ミスすれば空きフレームを確保する。
2. ミス時は `src/storage/buffer_pool.hpp:BufferPool::pick_victim_locked` が Clock スイープで退避候補を選び、候補がダーティなら `BufferPool::write_back_frame` で書き戻してから、ディスクマネージャ経由で対象ページを読み込む。新規ページは `BufferPool::new_page` がディスク読みを省略し、ゼロ埋めしてダーティとして返す。
3. 呼び出し側は返された `src/storage/buffer_pool.hpp:PageGuard` の `bytes()` でページイメージに触れ、`src/storage/page.hpp:TreePage` または `src/storage/page.hpp:OverflowPage` のコーデックでセルを読み書きする。書き込みガードは破棄時にダーティ化を要求でき(`PageGuard::mark_dirty`)、ガードの破棄がラッチ解放とアンピンを行う。
4. WAL レコードがページについて追記されるたび、記録側は `src/storage/buffer_pool.hpp:BufferPool::note_page_record` を呼び、クリーンからダーティへの遷移時にその LSN をフレームの recLSN として固定する。PageImage レコードの追記は `BufferPool::note_page_fpi` が現チェックポイントエポックの位置として別に記録する。
5. チェックポイントは `src/storage/buffer_pool.hpp:BufferPool::snapshot_dirty_pages` で DPT スナップショット(ページ ID と recLSN の組、ただしエポック内 PageImage を持つページはその位置でシードされる)を取得し、`BufferPool::flush_pages` でそのページ群を書き戻す。
6. 書き戻し(`BufferPool::write_back_frame`)は、まず `WalFlushHook` でページ LSN までの WAL フラッシュを要求し、次に `src/storage/page.hpp:seal_page_checksum` でチェックサムを封入してから、位置指定書き込みで DB ファイルへ出す。
7. リカバリ時は `src/storage/buffer_pool.hpp:BufferPool::load_image` が、チェックサム不一致や欠落で通常の `fetch` が失敗するページに対して、PageImage レコードの内容をフレームへ直接インストールする。

```mermaid
sequenceDiagram
    participant TR as "ツリー"
    participant BP as "BufferPool"
    participant DM as "DiskManager"
    participant DBF as "DBファイル"

    TR->>BP: "fetch(PageId, LatchMode)"
    alt "フレームにヒット"
        BP-->>TR: "PageGuard(既存フレーム)"
    else "ミス"
        BP->>BP: "pick_victim_locked で退避候補を選択"
        BP->>DM: "read_page(PageId)"
        DM->>DBF: "位置指定読み込み"
        DBF-->>DM: "ページイメージ"
        DM-->>BP: "ページイメージ"
        BP-->>TR: "PageGuard(新規フレーム)"
    end
    TR->>TR: "PageGuard の破棄でラッチ解放とアンピン"
```

## 共有データ型

このサブシステムの語彙となる型は `src/storage/page.hpp` に集約されています。ページイメージそのものは所有権を持たない固定長バイト配列として受け渡されます。

```cpp
using PageImage = std::array<std::byte, kPageSize>;
```

出典: `src/storage/page.hpp:PageImage`。すべてのページはこの 4,096 バイトの形でバッファプール、ディスクマネージャ、リカバリの間を移動します。バッファプールの各フレームも `PageImage` を 1 つ保持します(`src/storage/buffer_pool.hpp:BufferPool::Frame`)。

ページ種別は先頭バイトで判別され、チェックサム検証や封入はこの値でディスパッチされます。

```cpp
enum class PageType : std::uint8_t {
    kLeaf = 1,
    kInternal = 2,
    kOverflow = 3,  // design-mvcc/06 section 2.1; OverflowPage below
};
```

出典: `src/storage/page.hpp:PageType`。ページ 0 と 1 はメタページコピーで、この列挙の対象外です。

セルやページヘッダに格納されるキーは、全体が収まらない場合にオーバーフローチェーンへ逃がされるため、「格納されたバイト列」と「文字列全体」を分けて表す記述子が使われます。

```cpp
struct KeyDescriptor {
    std::span<const std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool complete() const { return chain_head == 0; }
};
```

出典: `src/storage/page.hpp:KeyDescriptor`。`stored` はセルやヘッダに物理的に置かれたバイト列(全体が収まる場合は文字列そのもの、そうでない場合は先頭 `kKeyPrefixBytes` = 64 バイト)、`total_length` は文字列全体の長さ、`chain_head` は残りを保持するオーバーフローチェーンの先頭ページ(0 のとき格納バイトが全体)です。不変条件として、`total_length` が 0 の場合は「文字列なし」(最左の疑似セルやハイキーを持たないページ)を意味し、実在するキーやセパレータが空になることはありません。

値については、所有権を持つ形がバージョンの値表現として使われます。

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

出典: `src/storage/page.hpp:ValueData`。`chain_head` が 0 のとき `stored` が値全体であり、0 でないとき `stored` は空で、値全体は値オーバーフローチェーン側にあります。インラインに格納できるのは最新バージョンの値だけであり、それ以外のバージョンの値は常にチェーン側に置かれます。

## 主要な設計判断

- **ページ層はバイト形式だけを知る。** `src/storage/page.hpp` のコーデックはファイル、バッファプール、ツリーのロジックを一切知らず、ツリーの降下や分割はこのプリミティブの上に構築されます。メタページのコーデックはこの層ではなく `storage/meta_page.hpp` に分離されています。
- **バッファプールがツリーとファイルの間の唯一の経路。** ページの読み書きはすべて `BufferPool::fetch` / `new_page` / `load_image` を通り、書き戻し時には必ず WAL フラッシュフックとチェックサム封入を経由します。
- **フレームの簿記とイメージを分離する。** 簿記(`FrameMeta`)はプールのミューテックスの下に置き、ページイメージはフレームごとの `std::shared_mutex` ラッチの背後に置きます。これにより、プールのミューテックスを解放した後でもラッチを取得できます。
- **recLSN はクリーンからダーティへの遷移で固定する。** 最初のレコード以降の追記では recLSN を進めません。これによりチェックポイントの DPT スナップショットと、分析フェーズがログ走査から導く recLSN が一致します。
- **チェックポイントエポック内の PageImage 位置をページ単位で記憶する。** `note_page_fpi` の記録はフレームの退避を越えて保持され、DPT スナップショットのシードに使われます。フレームの recLSN が通常レコードを指していても、その下にある PageImage から再演できるため、torn page を修復可能に保つための仕組みです。
- **オーバーフローページは原則として書き込み一度きり。** ページは最終内容で作成され、以後は変更されません。例外はバージョンスイッチの前バッチ先頭フィールドと、ストリーミングチェーンの公開前の次ポインタだけです。
- **しきい値は形式定数であり設定ではない。** キーのインライン上限 1,024 バイト、接頭辞 64 バイト、値のインライン上限 1,024 バイトはいずれも `src/storage/page.hpp` の定数で、設定ファイルでは変更できません。

Sources:

- src/storage/buffer_pool.hpp
- src/storage/page.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta-wiki` @ `2551acf69`</sub>
