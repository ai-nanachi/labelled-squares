# 正方形と配置空間

Hikaru Nakashima · 2026年12月31日 · 2026-v15 · [English](README.md)

## 12枚と13枚で何が変わるか

一辺4の閉じた箱の中で、番号を付けた開単位正方形を、辺の向きを保って動かします。境界での接触は許します。それぞれの正方形を中心点に置き換えると、ループのどの情報が失われるでしょうか。

**定理1。** 中心を取る写像が整数係数の一次ホモロジー上に誘導する準同型は、12枚では同型です。13枚では全射で、核は位数2の巡回群です。有理数係数ではどちらも同型です。

[第一報 1.5](papers/A1/squares.pdf) · [答えだけ・1ページ](answers/hard-squares-answer-ja.pdf) · [空き配置560通りの補足](papers/A1b/fixed.pdf) · [任意の係数](answers/coefficients/coefficient-note.pdf)

[原問・スライド60](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=60)には係数の指定がありません。13枚の例では位置4、5、6を空けます。次の8手で全ての駒は初期位置に戻り、どの対の巻き数もゼロですが、正方形の配置空間ではこの閉路が核を生成します。

    1 → 5 → 6    9 → 5 → 4    6 → 5 → 1    4 → 5 → 9

## Lean 4 で定理を読む

1. [開正方形と設問](first-report/questions/OpenSquares.lean)
2. [境界での接触と座標条件の同値性](first-report/questions/Touching.lean)
3. [係数ごとの答え](first-report/questions/GeometricAnswers.lean)
4. [中心を取る写像の主定理](first-report/src/CentreTheorem.lean)

[4ページの対照表](first-report/questions/question-ja.pdf) · [再現方法](VERIFICATION.md) · [証明の範囲](SCOPE.md)

## 論文を読む

[論文集PDF](hard-squares-collected-papers-2026-v15.pdf) ・ [各編の正式題名と掲載頁](CONTENTS.md) ・ [版と引用](EDITION.md)

最短手順の幾何については、[A2](papers/A2/sharp.pdf) が中心を動かせる二つの領域を比較し、[A3](papers/A3/twelve-patterns.pdf) が空き配置ごとの最短手順を分類します。12枚の高次の階数は [C4](papers/C4/pivots.pdf) が確定値です。一般の長方形を扱う F1〜F4 は外部比較定理の整数係数版を仮定します。[F5](papers/F5/threshold.pdf) の反例はこの仮定から独立です。

## 配布ファイルの選び方

- `labelled-squares-r1.5.zip` は第一報と補足、係数ノート、短答、対応する形式証明を単独で読むための一式です。
- `hard-squares-reader-2026.zip` がこの読者版です。全48編を収めています。フォルダの構成を保って展開し、[日本語の目次](ja.html)を開いてください。
- `hard-squares-proofs-2026.zip` には全編のTeX・検証資料と実行手順があります。第一報のZIPは単独版と同じです。

[検証の範囲](SCOPE.md) は編ごとに異なります。第一報の形式証明、各編で補題を検査した範囲、数学的な議論を本文で読む範囲を区別しています。

## 付録

[8手と28点の図解](ja.html#appendix) ・ [図解の英語版と操作案内](figures.html) ・ [Lean索引](answers/lean/index.html?lang=ja) ・ [問いと証明](answers/check-ja.html) ・ [係数の解説](answers/coefficients/ja.html)

**AIの利用** 主に OpenAI GPT-6.3 Astra を使用し、検証・監査には Google Gemini Neon と Grok 4.7（SpaceXSI、旧xAI）を用いました。一部の Lean 証明の草稿作成にも Grok を使用しました。

[論文と自作図の利用条件](LICENSE-ARTICLES.md) ・ [Leanの利用条件](LICENSE-LEAN.md)
