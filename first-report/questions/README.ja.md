# 証明の前に、問いを確かめる

[行ごとの解説と操作例](ja.html) · [English](README.md) · [本論の付録 I](../paper/squares.pdf#page=30) · [補遺](../supplement/fixed.pdf)

まず N. Wawrykow の講義スライドの[10頁](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=10)と[60頁](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=60)を、[OpenSquares.lean の17〜30行](OpenSquares.lean#L17-L30)と見比べてください。既存の解法を一つも読み込まずに、何を問うているかを確認できます。
## 同じ配置を異なる座標で表す

[SquareGrid](../src/SquareGrid.lean) の `LabelledSquare.SF` は各駒の左下の頂点を、[PrizeQuestions](PrizeQuestions.lean) の `FourByFourQuestion.SF` は中心を記録します。[Coordinates](Coordinates.lean) の `translate` が各座標に 1/2 を加えて両者を結び、`sameMap` が点への写像の一致を示します。`Q12` と `Q13` は抽象群の同型の問いです。特定の誘導準同型を調べるには `onH₁` と [Answers](Answers.lean) をご覧ください。 [検証環境の準備](../TOOLCHAIN.md)

## 定理の意味を確認する順序

1. **図形をそのまま書く。** [OpenSquares](OpenSquares.lean#L17-L30) では、閉じた箱に一辺1の開正方形を収め、どの2枚にも共通点がないことを求めます。中心は連続的に動きます。`Fin n → ℂ` はラベルごとの中心の組です。ラベルを入れ替えた配置は区別します。
2. **中心だけで書く。** [PrizeQuestions](PrizeQuestions.lean#L22-L53) では、中心の両座標を 1/2 以上 7/2 以下に限り、2枚の中心の差が少なくとも一方の軸で1以上なら許します。行き先は平面全体の相異なる点の組です。ここまでの2ファイルの依存先は Mathlib だけです。
3. **両者の一致を証明する。** [Touching](Touching.lean#L13-L102) で壁と重なりの条件を双方向に証明します。2軸の差がともに1未満なら中点は両方の内部にあり、逆も三角不等式から従います。[Conventions](Conventions.lean) では境界での接触、ラベル交換、斜めの重なり、箱の外の点も調べられます。
4. **同型があるかを見る。** [GeometricAnswers](GeometricAnswers.lean#L14-L24) と [Readback](Readback.lean#L15-L32) の両方を開きます。後者は問題を複素数の差の実部と虚部で書き直し、既に得た証明がそのまま使えることを示しています。`Nonempty (… ≃+ …)` は、加法群の同型が少なくとも一つあるという意味です。
5. **中心をとる写像そのものを見る。** [Coordinates](Coordinates.lean#L85-L119) は、駒の角を使った座標と中心座標を平行移動で結びます。[WithCentres](WithCentres.lean#L21-L70) でホモロジーに移し、[Answers](Answers.lean#L17-L79) で群の比較、写像の性質、座標での形を区別して述べています。

| 係数 | 12枚 | 13枚 | 13枚で中心写像の核に残るもの |
| --- | --- | --- | --- |
| 整数 ℤ | 同型 | 非同型 | ℤ/2 |
| 有理数 ℚ | 同型 | 同型 | 0 |
| 2元体 𝔽₂ | 同型 | 非同型 | 𝔽₂ |

出題スライドには係数の指定がありません。任意のアーベル群 A を係数にすると、12枚では中心写像が同型になり、13枚では全射で核が A/2A になります。13枚で中心写像が同型になる必要十分条件は、A の2倍写像が全射であることです。特定の写像に核があるという情報だけで、任意の係数での抽象群の非同型を結論することはできません。

## 手数を数える段階

[EightSlides](EightSlides.lean#L18-L85) には8手の列、その連続な軌道、点にすると消える類、8手未満の下界があります。格子は位相の計算の手段で、同時に手数を測る際の約束です。出題された空間には格子条件を課しません。

[PrescribedStart](PrescribedStart.lean#L24-L56) は1手の規則から書き、計算に使う関数との一致を示しています。[every_start](PrescribedStart.lean#L144-L151) の入力条件は0〜15の異なる13個の位置がラベル順に与えられることだけです。[104〜117行](PrescribedStart.lean#L104-L117) に別々の例外があります。十字形までの距離を補正する4配置と、往復より2手短縮できる16配置です。

[StraightGap](StraightGap.lean#L66-L127) は、選んだ最短手順を直線で元の中心へ戻す間、各ペアの中心間の最大ノルム距離が max(s, 1 − 2s) 以上になることを示します。ここで s は縮める割合です。全体での保証は 1/3 です。[補遺6頁](../supplement/fixed.pdf#page=6) には手計算の証明もあります。

## 再検証

第一報の展開先で実行します。はじめの3行は Python 3.10 以上で動作します。4行目以降は[指定の Lean と構築済み Mathlib](../PROOF.md) が必要です。BIN を lean、leanexport、lean4lean の実行ファイルがあるフォルダーに、PKGS を mathlib と依存パッケージが入っているフォルダーに置き換えてください。

```
python -B verify.py --sources-only
python -B questions/guide.py --check
python -B check_questions.py --scope answers --plan
python -B check_questions.py --scope definitions --bin BIN --packages PKGS
python -B check_questions.py --scope obstruction --bin BIN --packages PKGS
python -B check_questions.py --scope answers --negative --bin BIN --packages PKGS
```

| 範囲 | 検証すること | 統合版 | 分割版 | 指定定理数 |
| --- | --- | ---: | ---: | ---: |
| definitions | 図形・座標・境界条件の一致 | 4 | 4 | 9 |
| obstruction | 16手の交換子による13枚の写像の非単射性 | 7 | 38 | 13 |
| answers | 二つの問い、三つの係数と中心写像 | 28 | 100 | 32 |
| star | 8手の反例と下界 | 30 | 107 | 38 |
| starts | 指定初期配置と中心間距離 | 37 | 182 | 53 |
| all | 上記に既存の420定理を加えた全体 | 37 | 182 | 473 |

統合版と分割版の列は、読み込み用に自動生成する入口を除くモジュール数です。まっさらな一時フォルダーで構築します。両版を比較するときは、まだ存在しない出力ファイル名を二つ指定してください。

```
python -B check_questions.py --scope all --negative --bin BIN --packages PKGS --save-export compact.jsonl
python -B check_questions.py --scope all --negative --bin BIN --packages PKGS --split --save-export split.jsonl
python -B check_questions.py --scope all --compare compact.jsonl split.jsonl
```

`--negative` は本来の証明が通ってから、接触禁止や次数変更など8通りの変更を加え、同じ証明が指定位置の型不一致で拒否されることを確かめます。変更した命題がすべて偽だと主張する検査ではありません。`--lean-only` は書き出しと第2カーネルによる検証を省きます。

形式検証は書かれた定義のもとで結論が従うことを確認します。出題者の問いをその定義が表しているかは、上記の順で人が照合できます。ブラウザー上の動作例は説明用で、証明には使いません。
