# What disappears when squares become points?

Hikaru Nakashima · 2026-v15 · Preprint  
[日本語](ja.md) · [One-page PDF](hard-squares-answer-en.pdf) · [First report](../papers/A1/squares.pdf) · [Volume · 972 pp.](../hard-squares-collected-papers-2026-v15.pdf) · [Verification](../VERIFICATION.md) · [Compare with Lean](../first-report/questions/README.md)

Move labelled open unit squares in a closed 4 × 4 box, keeping the edges parallel to the walls and allowing boundary contact. Compare their centres with ordered distinct points in the whole plane. When every tile returns home, do all pairwise winding numbers of the centres determine the integral first homology class of the motion?

| Tiles | Answer | Integral first homology, squares → centres |
| --- | --- | --- |
| 12 | **Yes** The 66 pairwise windings determine the class. | ℤ⁶⁶ → ℤ⁶⁶ |
| 13 | **No** The 78 windings miss one summand of order two. | ℤ⁷⁸ ⊕ ℤ/2 → ℤ⁷⁸ |

Taking centres induces a surjection on integral first homology in both cases. It is an isomorphism for twelve squares. For thirteen the kernel has order two. Over the rationals both induced maps are isomorphisms. In the integral case the groups for thirteen squares are not even abstractly isomorphic.

For each pair, count the signed turns of the arrow from one centre to the other.

## A shortest witness in eight slides

Number the sites across each row from 0 at the top left. Leave 4, 5 and 6 vacant. Each tile keeps its starting number. Each arrow is one slide. Move tile 1, then 9, then 1, then 9.

```text
 0  1  2  3
 ·  ·  ·  7      1 → 5 → 6      9 → 5 → 4
 8  9 10 11      6 → 5 → 1      4 → 5 → 9
12 13 14 15
```

All tiles are back home. The loop of centres contracts to a point, yet the loop of squares represents a nonzero class. Adding that class to itself gives zero.

The doubling statement concerns homology. Whether traversing the loop twice contracts through square motions is a separate question.

[Theorem 1 of the first report](../papers/A1/squares.pdf) · [Original questions](https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf#page=60) · [Reuse · CC BY-SA 4.0](../LICENSE-ARTICLES.md)

[Coefficients · 係数について](coefficients/README.md) · [Lean coverage · 検証範囲](check-en.html)

**Disclosure.** OpenAI GPT-6.3 Astra was the main AI contributor. Google Gemini Neon and Grok 4.7 (SpaceXSI, formerly xAI) assisted with review and auditing.
