# Further statements for readers

[First report](../first-report/CHECKS.md) · [Checks by paper](../VERIFICATION.md) · [日本語](#追加資料の読み方)

The notes below have their own checks. The rows overlap with each other and with the 48 verification runs. Each row counts the stated theorems and the declarations reached by following their dependencies. A numerical total across rows would double-count work.

| Starting point | Questions | Declarations replayed | What was checked |
| --- | ---: | ---: | --- |
| [Vacancy condition and translated coordinates](vacancies/range-check.log) | 7 | 18,977 | The statements can be read without importing the puzzle proof. |
| [The two directions of the conjecture](vacancies/reuse-check.log) | 16 | 35,227 | All four reading files were rebuilt with 23 previously checked modules. Three altered types were rejected. |
| [Same sixteen statements, fresh build](vacancies/source-check.log) | 16 | 35,227 | All 27 project modules were compiled from sources. The two exports have identical lengths and SHA256 digests. |
| [Five geometric corollaries](geometry/geometry-check.log) | 5 | 43,443 | The 413 modules of A3 were drawn from the verified local build after checking their sources. The five targets were compiled and replayed. |
| [An isomorphism and a noninjective map](coefficients/reuse-check.log) | 4 | 35,112 | The [sequence example](coefficients/README.md) uses 26 verified dependencies. The 4 statements and 3 deliberate mismatches were checked afresh. |
| [Same sequence example, fresh build](coefficients/source-check.log) | 4 | 35,112 | A build of all 27 modules from source yields the same exported declarations, byte length and SHA256. |
| [The algebraic criterion](coefficients/algebra-check.log) | 5 | 15,520 | BinaryPart imports only Mathlib. Its five statements are included in the next two runs. |
| [Arbitrary abelian coefficients](coefficients/criterion-reuse.log) | 10 | 38,588 | The two new files are compiled against 26 existing modules, with their sources checked. Four altered statements are rejected. |
| [Same criterion, fresh build](coefficients/criterion-source.log) | 10 | 38,588 | All 28 modules are built from source. The two exports agree in length and SHA-256. |

For any abelian coefficient group, the [three-page argument](coefficients/coefficient-note.pdf) gives the criterion for isomorphism. [Theorem thirteen](coefficients/WhichCoefficients.lean#L59-L76) concerns abstract groups. [Theorem answer](coefficients/WhichCoefficients.lean#L46-L53) additionally asks for a noninjective centre map.

In the vacancy reading, [PrintedAnswer.lean](vacancies/PrintedAnswer.lean#L15-L35) refutes the necessary direction by specialising to twelve squares. The proposed sufficient direction in F4 assumes the integral forms of GKW Theorems 1.3 and 1.5. In the geometry reading, [StatedThresholds.lean](geometry/StatedThresholds.lean#L26-L88) distinguishes a word selected before the window from a shortest word supplied by the reader. The [source files and commands](vacancies/README.md) and [geometry instructions](geometry/README.md) explain how to check both. The remaining comparison between mathematical intent and formal definitions requires reading the statements.

## 追加資料の読み方

第一報の473項目と別に、[空きマス数の必要性](vacancies/README.ja.md)と[最短手と幾何](geometry/README.ja.md)を読めるようにしました。表の各行は対象が重なります。7項目は空きマス数の条件と座標変換、16項目はその7項目を含む結果です。一般の十分条件を与える [F4](../papers/F4/sharp.pdf) は、GKWの定理1.3と1.5の整数係数版を前提とします。

空きマス数の16項目では、依存する23モジュールを利用した実行と、全27モジュールをソースから構築した実行で、検証に渡したデータの長さとSHA256が一致しました。

幾何の5項目は、413モジュールを含む A3 の検証済みビルドに対し、元のソースを照合してから追加ファイルをコンパイルし、依存する宣言を含めて別カーネルで検証しました。

[二進列の例](coefficients/README.ja.md)では、二つの群が同型でも中心写像が単射にならないことを確かめます。4項目からたどれる35,112宣言を別カーネルで確認しました。[一般の係数群の判定](coefficients/WhichCoefficients.lean#L46-L76)も別途形式化し、代数部分では15,520宣言、原題への適用を含めて38,588宣言を確認しました。
