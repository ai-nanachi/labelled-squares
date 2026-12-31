# Proof and reproducibility record

Hikaru Nakashima · 31 December 2026

## Reading the two claims

The statements in [CentreTheorem.lean](src/CentreTheorem.lean) are about the actual centre map on singular homology. The names below are in `LabelledSquare.Statement`.

| Question | Entry point | Conclusion |
| --- | --- | --- |
| Abstract groups over the integers | `ordered_answers` | An additive isomorphism exists at twelve and none exists at thirteen |
| The map at twelve | `positive_twelve` | Bijective on elements and an isomorphism in the category of abelian groups |
| The map at thirteen | `exact_thirteen` and `split13` | Surjective with the specified element of order two generating the kernel |
| Other maps at thirteen | `no_embedding_thirteen` | No injective additive homomorphism to the first homology of the point space |
| Both ranks and the coordinate descriptions | `centre_classification` | 66 and 78 free coordinates, with a binary coordinate at thirteen |

[The Lean guide](PROOF.md#reproduction) names the toolchain, library revision, commands and theorems. [The review guide](REVIEW.md) separates the hand proofs and numerical checks. Agreement of the two builds is an additional control on grouping the modules. Both builds use the same underlying proof sources.

## Revision 1.5 · From the question to the proof

Start with the [objects and quantifiers](questions/README.md). The [setup guide](TOOLCHAIN.md) identifies the binaries. The first two runs isolate
the question and the thirteen-square obstruction. The two full runs check the same 473 conclusions listed in
[check_questions.py](check_questions.py). Module counts exclude the generated entry point.
Times are elapsed seconds for the reference runs, including the independent kernel. They depend on the hardware and other work on the same computer.

| Run | Project modules | Named conclusions | Declarations replayed | Seconds |
| --- | ---: | ---: | ---: | ---: |
| [Definitions](evidence/reader-definitions.log) | 4 | 9 | 18,098 | 87.56 |
| [Obstruction](evidence/reader-obstruction.log) | 7 | 13 | 26,728 | 168.48 |
| [All, grouped](evidence/reader-all.log) | 37 | 473 | 39,524 | 1,557.78 |
| [All, individual files](evidence/reader-split.log) | 182 | 473 | 39,536 | 2,604.36 |

Each build starts with uncompiled project modules. Lean checks the proofs and reports
their axioms. Lean4Lean then checks the exported dependency closure. The only axioms
are propositional extensionality, classical choice and the quotient soundness principle.
Each full run rejects eight altered statements by a type mismatch. These negative controls
test the gate that checks a statement against the proposed theorem. They imply nothing
about the truth of the altered statements themselves.

All 473 target types agree by name. Lean generates different names for some auxiliary
declarations. Once these are compared structurally, the [comparison](evidence/reader-compare.json)
finds 0 differing references and the two interfaces have the same
digest. This comparison omits proof bodies, opaque bodies, binder names and binder
implicitness. It supplements proof checking. Both layouts share the same mathematical
argument. A person still has to compare the definitions with the problem.

The [table checks](evidence/reader-tables.log) include separately recomputing the
labelled moves and the straight-line clearances. These finite computations have
different roles from the proof that paths of continuous configurations can be reduced
to grid motions.

## Additional numerical and display controls

The test in [transcription.py](proofs/transcription.py) reads the equation subscripts directly from the TeX. It also checks both rank tables and all eight adjacent lifts. See [the detailed formats](proofs/FORMAT.md) for the algorithms.

The interactive explorer uses the same 560 words as the Lean solver. [The display test](evidence/explorer.log) checks each endpoint and samples the point interpolation at five fractions for every pair and vertex. The uniform separation bound in the supplement is proved by inequalities for every fraction. The sampled display check is only a regression test.

`SHA256SUMS` covers every distributed file except itself. It checks the supplied bytes. It is neither a timestamp nor an independent signature.
