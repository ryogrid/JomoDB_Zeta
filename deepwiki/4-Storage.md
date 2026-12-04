# ストレージ層

<details>
<summary>関連ソースファイル</summary>

- [`jomodb-design/02-files-and-pages.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/02-files-and-pages.md)
- [`jomodb-design/04-buffer-pool.md`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/jomodb-design/04-buffer-pool.md)
- [`src/storage/buffer_pool.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/storage/buffer_pool.hpp)
- [`src/storage/disk_manager.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/storage/disk_manager.hpp)
- [`src/storage/page.hpp`](https://github.com/ryogrid/JomoDB_Zeta/blob/61cb25ad4fa63b3107944d9fc20cd0d76a7427a8/src/storage/page.hpp)

</details>

ストレージ層は、データベースファイルを 4 KiB ページの配列として扱い、その上のバイト形式・キャッシュ・入出力を担う層である。上位の B-link ツリーはページを `src/storage/buffer_pool.hpp:BufferPool::fetch` 経由でのみ取得し、ディスクマネージャへ直接触れることはない(`jomodb-design/04-buffer-pool.md` 第1節)。制御とデータは「ツリー → バッファプール → ディスクマネージャ → DB ファイル」の一方向のパイプで流れ、書き戻しの際は WAL ルールを守るため、バッファプールが書き戻し前に `WalFlushHook` でログマネージャへ先行レコードのフラッシュを要求する。

ページ内部のバイトレイアウトは `src/storage/page.hpp` が担う純粋な形式層であり、ファイルもバッファプールも知らない。ページ 0 と 1 はメタページの複製(A/B)で、ツリーページはページ 2 以降に置かれる(`src/storage/page.hpp:TreePage` のコメント。メタページのコーデックは `storage/meta_page.hpp`、形式バージョン 2)。なお `jomodb-design/02-files-and-pages.md` は旧設計の記述(メタページはページ 0 のみ、ツリーページは 1 以降)を含むため、現行レイアウトの正はヘッダ側にある。

## コンポーネント

- ページ形式とデータベースファイル — 4,096 バイト固定ページ、64 バイトヘッダ、スロット配列とセル形式、オーバーフローページ形式を定義する基盤。[4.1 ページ形式とデータベースファイル](4-Storage/4.1-Pages-and-Files.md)
- メタページと高速再起動 — ページ 0/1 の A/B メタ複製が保持するルートページやチェックポイント情報と、再起動を高速化する仕組み。[4.2 メタページと高速再起動](4-Storage/4.2-Meta-Pages.md)
- ディスクマネージャ — DB ファイルを所有し、ページ単位の位置指定読み書きだけを行う、キャッシュもポリシーも持たない最下層。[4.3 ディスクマネージャ](4-Storage/4.3-Disk-Manager.md)
- バッファプールと Clock 退避 — 全ページアクセスの唯一の経路。フレームのピン/ラッチ、Clock アルゴリズムによる退避、WAL ルールに従う書き戻しを担う。[4.4 バッファプールとClock退避](4-Storage/4.4-Buffer-Pool.md)
- 空き領域マップ(FSM) — 解放されたページの再利用を管理する台帳。[4.5 空き領域マップ(FSM)](4-Storage/4.5-Free-Space-Map.md)

## サブシステム図

```mermaid
flowchart TD
    TREE["B-linkツリー(上位層)"] -->|"fetch / new_page / load_image"| BP["バッファプール src/storage/buffer_pool.hpp"]
    BP -->|"PageGuard(ラッチ済みページ)"| TREE
    TREE -->|"ページ内バイト操作"| TP["ページ形式 src/storage/page.hpp の TreePage / OverflowPage"]
    BP -->|"read_page / write_page"| DM["ディスクマネージャ src/storage/disk_manager.hpp"]
    DM -->|"位置指定読み書き PageId * 4096"| DBF["DBファイル(4 KiBページの配列)"]
    BP -->|"書き戻し前に WalFlushHook でフラッシュ要求"| WAL["ログマネージャ(WAL)"]
    BP -->|"snapshot_dirty_pages / flush_pages"| CP["チェックポイント処理"]
    META["メタページ(ページ0/1、storage/meta_page.hpp)"] -->|"open時にルート等を供給"| TREE
```

## データフロー

ページ読み取り(`fetch`)の主要経路:

1. ツリーが `src/storage/buffer_pool.hpp:BufferPool::fetch` を呼ぶ。プールミューテックスの下でページテーブルを引き、ヒットすればピン数を増やして参照ビットを立てる。
2. ミスの場合は `src/storage/buffer_pool.hpp:BufferPool::pick_victim_locked` が Clock スイープで犠牲フレームを選ぶ。全フレームがピン留めされていれば `Error::BufferFull` を返す(バッファフルはプール枯渇のみを意味する)。
3. 犠牲フレームがダーティなら `src/storage/buffer_pool.hpp:BufferPool::write_back_frame` が先に書き戻す。その後 `src/storage/disk_manager.hpp:DiskManager::read_page` で対象ページを読み込み、`src/storage/page.hpp:verify_page_checksum` でチェックサムを検証する。
4. フレームのラッチを取得した `src/storage/buffer_pool.hpp:PageGuard` を返す。ガードの破棄がアンラッチとアンピンを行い、`mark_dirty()` が呼ばれていればその時点でダーティフラグが立つ。
5. 書き戻し時は WAL ルールに従い、まず `WalFlushHook` でページ LSN までの WAL フラッシュを保証し、次にチェックサムを封緘(`src/storage/page.hpp:seal_page_checksum`)してから `src/storage/disk_manager.hpp:DiskManager::write_page` で書き込む。
6. ロギング側はレコード追加直後に `src/storage/buffer_pool.hpp:BufferPool::note_page_record` を呼び、フレームの recLSN(クリーンになってから最初のレコードの LSN)を記録する。これがチェックポイントのダーティページテーブル(DPT)の材料になり、`src/storage/buffer_pool.hpp:BufferPool::snapshot_dirty_pages` と `src/storage/buffer_pool.hpp:BufferPool::flush_pages` がチェックポイント処理を支える。

```mermaid
sequenceDiagram
    participant TR as "ツリー"
    participant BP as "BufferPool"
    participant DM as "DiskManager"
    participant DBF as "DBファイル"
    TR->>BP: fetch(PageId, LatchMode)
    BP->>BP: ページテーブル検索とピン留め
    alt ミス
        BP->>DM: read_page(PageId)
        DM->>DBF: 位置指定読み出し
        DBF-->>DM: 4 KiBページイメージ
        DM-->>BP: 読み込み完了
        BP->>BP: チェックサム検証
    end
    BP-->>TR: PageGuard(ラッチ済み)
    TR->>TR: ページ読み書きと mark_dirty
    TR->>BP: ガード破棄でアンラッチとアンピン
```

## 共有データ型

ページイメージそのものは `src/storage/page.hpp:PageImage`、すなわち 1 ページ分の固定長バイト配列である。

```cpp
using PageImage = std::array<std::byte, kPageSize>;
```

セルやページヘッダに格納されるキーは、格納バイト列・全体長・オーバーフローチェーン先頭をまとめた記述子で表される(`src/storage/page.hpp:KeyDescriptor`)。

```cpp
struct KeyDescriptor {
    std::span<const std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool complete() const { return chain_head == 0; }
};
```

`stored` はセル内に物理的に格納されたバイト列(全体が入る場合はキー全体、長い場合は先頭 64 バイトの接頭辞)、`total_length` は元のバイト列の全長、`chain_head` は残りを保持するオーバーフローチェーンの先頭ページ(0 なら格納バイト列が全体そのもの)である。不変条件として、表現はバイト列と閾値(キー 1,024 バイト以下はセル内格納)だけから決まる純粋関数であり、`total_length` が 0 の場合は「文字列なし」(最左の疑似セルやハイキーなしページ)を意味する。

値側の所有形式は `src/storage/page.hpp:ValueData` である。

```cpp
struct ValueData {
    std::vector<std::byte> stored;
    std::uint64_t total_length = 0;
    PageId chain_head = 0;

    bool operator==(const ValueData&) const = default;
};
```

`stored` はセル内に格納されたバイト列(チェーンがある場合は空)、`total_length` は値の全長、`chain_head` は値オーバーフローチェーンの先頭(0 なら値全体がセル内)である。値がセル内に格納されるのは、そのキーの最新バージョンだけという規則と対になっている。

バッファプールのフレーム台帳は `src/storage/buffer_pool.hpp:BufferPool::FrameMeta` で、プールミューテックスの下でのみ触られる。

```cpp
    struct FrameMeta {
        std::optional<PageId> page_id;  // nullopt when the frame is empty
        std::uint32_t pin_count = 0;
        bool dirty = false;
        // The page's recLSN for the dirty page table (03 section
        // 4.1): the LSN of the first WAL record for this page
        // since it was last known clean. Set by note_page_record
        // on the clean-to-dirty transition; kNoRecLsn while the
        // page is clean or still awaiting its first record.
        Lsn rec_lsn = kNoRecLsn;
        bool ref_bit = false;    // Clock reference bit
        bool loading = false;    // a disk load into this frame is in progress
        bool evicting = false;   // the old page is being written back for reuse
    };
```

`page_id` はキャッシュ中のページ(空フレームは `nullopt`)、`pin_count` は現在の利用者数で、0 でなければ退避できない。`rec_lsn` は DPT 用に「最後にクリーンだった時点以降の最初の WAL レコード」の LSN を保持し、クリーンな間は番兵 `kNoRecLsn` である。`ref_bit` は Clock の参照ビット、`loading` / `evicting` はロード中・退避中のフレームへ二重にアクセスさせないための状態である。ページイメージとラッチ自体は別構造(`Frame`)にあり、台帳と分離されている点が並行性の要である。

## 主要な設計判断

- **ページは 4,096 バイト固定、ヘッダ 64 バイト。** DB ファイルはページの配列であり、ページ `n` はオフセット `n * 4096` に位置する(`src/storage/disk_manager.hpp:DiskManager::read_page`)。メモリマップは使わず、位置指定読み書きのみでアクセスする。
- **バッファプールがツリーと DB ファイルの間の唯一の経路。** フレーム数はオープン時に固定され、増減しない。プールミューテックスはメモリ上の台帳操作だけに使い、ディスク I/O やページラッチ取得の間は保持しない。
- **台帳とラッチの分離。** 台帳(`FrameMeta`)はプールミューテックスの下、ページイメージとラッチ(`std::shared_mutex`)はフレームごと、という分離により、ミューテックス解放後にラッチを取得できる。フレームはアドレス安定化のため `std::unique_ptr` 越しにヒープ確保される。
- **退避は Clock アルゴリズム。** 参照ビットによる2回目の機会を与え、全フレームがピン留めの場合のみ `Error::BufferFull` になる。LRU のような順序管理は持たない。
- **書き戻しは常に WAL ルール付き。** ダーティページを書く前にそのページ LSN までの WAL フラッシュを保証し、チェックサムを封緘してから書く。ページ単体の書き込みでは DB ファイルを sync せず、耐久性は WAL が担う。
- **オーバーフローページは書き込み一度きり(write-once)。** ページ種別 3、64 バイトヘッダ + 4,032 バイトのペイロードで、値・キー・バージョンバッチの3種のチェーンを構成する(`src/storage/page.hpp:OverflowPage`)。公開後は原則として変更されず、リカバリとバキュームの推論を単純に保つ。
- **メタページはバッファプールを経由しない。** ページ 0/1 の A/B 複製はオープン時に直接読まれ、高速再起動の起点になる。詳細は [4.2 メタページと高速再起動](4-Storage/4.2-Meta-Pages.md) を参照。

隣接セクション: [3 コアエンジン](3-Core-Engine.md) | [5 B-linkツリーとオーバーフロー](5-B-Link-Tree.md) | [7 WALとリカバリ](7-WAL-and-Recovery.md)

Sources:
- jomodb-design/02-files-and-pages.md
- jomodb-design/04-buffer-pool.md
- src/storage/buffer_pool.hpp
- src/storage/disk_manager.hpp
- src/storage/page.hpp

<sub>Generated by deepwiki-with-muse from `JomoDB_Zeta` @ `61cb25ad4`</sub>
