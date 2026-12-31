# Replaying the proof of the two answers

Start in the folder containing [check_questions.py](check_questions.py). The distributed project uses a small Python driver to build both presentations of the same proof in temporary directories. Lake is needed only if you prepare dependencies with it. The project does not require a local `lakefile`.

## Pinned inputs

* Python 3.10 or later. The verification driver uses the standard library.
* The [Lean 4.37.0-rc1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1), commit [0b77e129](https://github.com/leanprover/lean4/tree/0b77e12952ad39077d80d8bd6b66d601f225c321). Use the `lean`, `leanexport` and `lean4lean` binaries from the same distribution. In the commands below `BIN` denotes the directory containing them.
* [Mathlib at 31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8), with its pinned dependencies built using this Lean release. `PKGS` denotes the directory containing `mathlib` and its siblings. Each compiled library must be in its own `.lake/build/lib/lean` directory.

### Preparing the libraries

If you already have the above dependencies, skip this step. Otherwise use a separate, empty work directory outside the downloaded package. Copy [lean-toolchain](lean-toolchain) there and create a file named `lakefile.toml` containing

```toml
name = "squarecheck"
version = "0.1.0"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
```

With Git, the specified Lean release and its Lake on the path, run `lake update` and `lake exe cache get` in that directory. This preparation uses the network. If a cache is unavailable, build Mathlib with `lake build Mathlib`. Check `git -C .lake/packages/mathlib rev-parse HEAD` against the revision above. Use the absolute path of `.lake/packages` for `PKGS`. The proof drivers themselves download nothing. They use locally built libraries, which are part of the input to elaboration.

### Checking the files, statements and proofs

Return to the directory containing this guide. Replace `BIN` and `PKGS` below with the two absolute paths. Quote paths containing spaces. The first three commands use Python only.

```text
python -B verify.py --sources-only
python -B questions/strip_table.py
python -B check_questions.py --scope all --plan
python -B check_questions.py --scope definitions --bin BIN --packages PKGS
python -B check_questions.py --scope all --negative --bin BIN --packages PKGS --save-export compact.jsonl
python -B check_questions.py --scope all --negative --bin BIN --packages PKGS --split --save-export split.jsonl
python -B check_questions.py --scope all --compare compact.jsonl split.jsonl
```

Each export path must be new. For a second run, choose new output names. To keep the extracted tree unchanged, give absolute paths for the exports outside that tree. [The question guide](questions/README.md) describes intermediate scopes. The detailed build record is in [CHECKS.md](CHECKS.md).

Read [the open-set definition](questions/OpenSquares.lean), [the inequalities](questions/PrizeQuestions.lean) and [their equivalence](questions/Touching.lean) before relying on a successful check. Changing a coefficient, the order of a quantifier or the topology can change the problem. The negative controls deliberately try eight incorrect matches of proofs to target statements. They test the correspondence, not the falsity of each altered statement.

## What the second check establishes

The [LeanExport source](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/LeanExport.lean) belongs to the same Lean release. Its input consists of a compiled entry point and the requested declaration names. [The distribution build recipe](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/CMakeLists.txt#L968-L982) selects the `lean4-bundle-4.35` tag of [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) and invokes [a build-time adjustment](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/script/lean4lean-minimal-init.sh). This identifies the build recipe. The reference runs used the supplied binaries.

Lean elaborates the sources with warnings treated as errors. The export includes the dependencies of the named targets. The audit checks their names, the toolchain revision, axioms, allowed opaque declarations and record counts. Lean4Lean replays this export. An exact final count, zero exit status and no diagnostics are required. The count adds definition, theorem, inductive, quotient and opaque records. Metadata and axiom records are accounted for separately. In particular, the finite decisions made with `decide +kernel` are proof terms checked by the kernel. The diagrams, browser controls and reported timings play no role in this inference.

Replaying a dependency closure does not establish that a natural-language statement was translated correctly. The two source layouts test the organization of one argument. The audit of the exported objects relies on the exporter, the two checkers and the correspondence of the objects to the sources. A checksum identifies bytes and does not establish mathematical truth or authenticity.

### Executables used in the reference runs

These SHA-256 values identify Windows x86-64 executables. They are not expected to match other platforms or local builds.

| File | SHA-256 |
| --- | --- |
| `lean.exe` | `a2a725e1239d5a7f955d911ce811858e08b376296a22a67ded6dd327134c17ae` |
| `leanexport.exe` | `91cda59d8ed7f7528ca25784a29db2f461dc173645b3aeb0ec2b5b1c90eb82c1` |
| `lean4lean.exe` | `f2f9afc661d0ffd993cf0b0e276421952c2d1b8058deb57632939d566dff4391` |
