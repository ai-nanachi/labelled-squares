# 4×4の正方形パズルで、中心点にすると消える動き

**Hikaru Nakashima**　2026年12月31日　プレプリント　校訂版 1.5

[本文（英語PDF）](paper/squares.pdf)　[補足（英語PDF）](supplement/fixed.pdf)　[検証手順](REVIEW.md)　[English](README.md)

4×4の正方形の中に、1辺が1の正方形を12枚または13枚置きます。駒は区別し、回転させずに動かします。境界の接触は許します。目的はすべての駒が元の場所に戻る動きを、その中心点だけが平面内を自由に動く場合と比較することです。

## 証明の前に問いを確かめる

[日本語4ページ](questions/question-ja.pdf) ・ [解説を選んで確認](questions/ja.html) ・ [定理別の検証手順](questions/README.ja.md)

[開正方形をそのまま使った定義](questions/OpenSquares.lean#L17-L30) と [中心座標の条件](questions/PrizeQuestions.lean#L22-L53) は、どちらも Mathlib だけを読み込みます。[両者の一致](questions/Touching.lean#L13-L102) と [係数ごとの結論](questions/GeometricAnswers.lean#L14-L24) を先に読めます。

[表1の2通りの道を試す](questions/strip.html?lang=ja) ・ [論文とLeanの123件の対応表](questions/strip.md)

紙で追うときは、[5〜6頁の符号と8手](paper/squares.pdf#page=5)、[9頁の安定化群の条件](paper/squares.pdf#page=9)、[12頁の12枚の結論](paper/squares.pdf#page=12)、[14頁からの13枚の計算](paper/squares.pdf#page=14) の順が近道です。

## 12枚と13枚で何が変わるか

2枚を一組として、片方から見た相手が何回まわったかを符号付きで数えます。全ペアのこの回数で、動きの整数係数の一次ホモロジー類を区別できるでしょうか。

| 枚数 | 正方形の一次ホモロジー | 点の一次ホモロジー | 中心を取る写像が一次ホモロジー上で消す部分 |
| ---: | --- | --- | --- |
| 12 | ℤ⁶⁶ | ℤ⁶⁶ | 0 |
| 13 | ℤ⁷⁸ ⊕ ℤ/2 | ℤ⁷⁸ | ℤ/2 |

中心を取る写像が整数係数の一次ホモロジー上に誘導する準同型は、どちらも全射です。配置そのものでは、例えば原点を含む点配置には移せません。12枚では回転数で類を区別できます。13枚では全ペアの回転数がゼロでも、2回足して初めてゼロになる類が一つ残ります。これは整数係数での答えです。有理数係数にすると両方とも同型です。

## 8手で現れる例

左上を0として右へ番号を振り、次の行を4から始めます。4、5、6を空きマスにして、矢印1つにつき1枚を隣へ動かします。

![中央の5を通って2枚が交互に動き、元の場所に戻る8手の図](paper/cross.png)

    1 → 5 → 6       9 → 5 → 4       6 → 5 → 1       4 → 5 → 9

矢印の数字はマス番号です。最初にマス1にいた駒が1組目と3組目、マス9にいた駒が2組目と4組目を動きます。中心点の動きは互いにぶつけずに縮められます。正方形としての動きに残る違いを、本文では符号で検出します。格子上で1枚を隣へ滑らせる数え方なら8手が最短です。初期位置で駒を名付け、開始時刻と進む向きを区別すると128通りです。

[動かせる図解](docs/index.html)は、ファイルを保存してブラウザで開くと通信なしで使えます。空きマス3つを選ぶと、全560配置のそれぞれで必要な最短手数と実例が分かります。配置を指定した場合の最短手数は8〜18手です。

## 検証の入口

- [12枚と13枚の結論](src/CentreTheorem.lean) の `ordered_answers` と `centre_classification`
- [8手の証明](src/StarClass.lean) と [128通りの集計](src/InitialCounts.lean)
- [配置別の最短手数](src/ClosedForm.lean) と [同じ手順で実現できる性質](src/OneSite.lean)

[検証記録](CHECKS.md)と[環境の準備](TOOLCHAIN.md)を添えています。

**AIの利用** 主に OpenAI GPT-6.3 Astra を使用し、検証・監査には Google Gemini Neon と Grok 4.7（SpaceXSI、旧xAI）を用いました。

著者の連絡先は本文PDFの1ページ目をご覧ください。

[任意係数の判定と3ページの英文ノート](../answers/coefficients/README.ja.md) ・ [再利用条件](../LICENSE-ARTICLES.md) ・ [Leanの再利用条件](../LICENSE-LEAN.md)
