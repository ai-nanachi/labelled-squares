# What the formal checks cover

The mathematical question determines the statement to check. The most direct entry point is the first report. Compare the open squares, the treatment of touching, the centre map and the two homology answers. For fixed starting boards, inspect the minimum at each board, including the quantifier over starting positions.

* **First report and supplement, A1 and A1b.** Two layouts expose the same 473 named targets. The exported declarations passed Lean4Lean. Counting these twice would overstate the coverage. The original topology, sign conventions and explicit comparison map are accessible in the statement guide.
* **Companion papers A2 and A3.** Read each formal statement with its input predicates. The geometry reading file has its own five targets. Additional formalizations outside this edition are excluded. The finite statements alone do not give a formal proof of every geometric assertion.
* **Parts B through G.** These are auxiliary checks. Coverage is local to each declaration. Combinatorial, algebraic and numerical checks leave geometric and topological arguments to the reader. The complete collection has no single end-to-end formal proof.

The table lists named targets from the recorded exports. A count measures the size of an interface. Each row is linked to its evidence by archive name and digest in kernel-checks.csv. Where a paper shares an export, the number is shared. Two comments and the corresponding grouped sources changed. The checked statements and proofs are unchanged. Each link below opens one named target as a starting point. The full name list for that run is supplied with the verification materials.

## 読み方

第一報では、開正方形、接触の扱い、中心写像、整数一次ホモロジーの結論を順に照合できます。二つの構成は同じ473項目を公開します。A2・A3の後続研究とB～Gの補題検証には、本文の議論が必要な部分があります。表の件数は証明の完成率を表しません。

For F1 through F4 the integral forms of Theorems 1.3 and 1.5 in [González, Kahle and Wawrykow](https://arxiv.org/abs/2602.21300v1) are assumptions. F5 supplies independent counterexamples at one fewer vacancy. Combining the two sides to obtain sharpness still uses the integral inputs.

[Commands and evidence](VERIFICATION.md) · [Name index](answers/lean/index.html?lang=en) · [Article titles](CONTENTS.md)

| Paper | Targets by export | Example declaration | What to inspect |
| --- | --- | --- | --- |
| A1 | A1+A1b compact 473 / A1+A1b split 473 | [`OpenSquares.integers`](answers/lean/index.html?lang=en&theorem=OpenSquares.integers) | Read the two group comparisons in terms of actual open squares. For the maps, read `FourByFourQuestion.inclusion_maps` as well. |
| A1b | A1+A1b compact 473 / A1+A1b split 473 | [`FourByFour.Schedule.solver_spec`](answers/lean/index.html?lang=en&theorem=FourByFour.Schedule.solver_spec) | Check what is minimized at a prescribed start and how the three vacancies represent all placements up to relabelling. |
| A2 | A2 default 515 | [`LabelledSquare.Threshold.three_parameters`](answers/lean/index.html?lang=en&theorem=LabelledSquare.Threshold.three_parameters) | Distinguish the allowed centre regions and straight interpolation. The section 7 sign check is for the 652 supplied words. |
| A3 | A3 default 628 | [`FourByFour.Circuits.counts`](answers/lean/index.html?lang=en&theorem=FourByFour.Circuits.counts) | Compare the word equivalence and the geometric input with the census. The 3,836 classes in the article are a different count. |
| B1 | B1 default 15 | [`SquareBraids.grid_characterization`](answers/lean/index.html?lang=en&theorem=SquareBraids.grid_characterization) | Inspect the grid predicate and signed obstructions before the passage to braid groups. |
| B2 | B2 default 30 | [`Vacant.crossing`](answers/lean/index.html?lang=en&theorem=Vacant.crossing) | Compare the crossing calculation with the passage from a board to paths. |
| B3 | B3 default 84 | [`Packed.equation`](answers/lean/index.html?lang=en&theorem=Packed.equation) | Inspect the packing equation and the cell choices for the two-row model. |
| B4 | B4 default 37 | [`Reduction.same_label`](answers/lean/index.html?lang=en&theorem=Reduction.same_label) | Check which label is fixed under the reduction and the assumptions used in counting. |
| B5 | B5 default 29 | [`Detect.product_sums`](answers/lean/index.html?lang=en&theorem=Detect.product_sums) | Inspect the reconstruction from sums and the geometric window assumptions. |
| C1 | C1 default 48 | [`Counts.twelve`](answers/lean/index.html?lang=en&theorem=Counts.twelve) | Compare the count at twelve with the group and cell arguments in the text. |
| C2 | C2 default 12 | [`MirrorsFour.subsetRank`](answers/lean/index.html?lang=en&theorem=MirrorsFour.subsetRank) | Check which subset of the matrix is used and the implication for the bound. |
| C3 | C3 default 25 | [`Sector.hadamard`](answers/lean/index.html?lang=en&theorem=Sector.hadamard) | Read the change of sectors and the treatment of the rectangular cases alongside C4. |
| C4 | C4 default 192 | [`Measured.full_answer`](answers/lean/index.html?lang=en&theorem=Measured.full_answer) | Separate the rank arithmetic from the certified matrix ranks and additional hypotheses for the sphere count. |
| C5 | C5 default 246 | [`RotationLedger.class76`](answers/lean/index.html?lang=en&theorem=RotationLedger.class76) | Check the rotation table for a partition. The assertion about 13-primary torsion is a separate conclusion. |
| C6 | C6 default 12 | [`Deficit.deficit_exact`](answers/lean/index.html?lang=en&theorem=Deficit.deficit_exact) | Distinguish the numerical deficit from realizing a retraction with that many spheres. |
| C7 | C7 default 869 | [`SignedRanks.at13_7_3s_2s_1`](answers/lean/index.html?lang=en&theorem=SignedRanks.at13_7_3s_2s_1) | Inspect a signed rank and the product of symmetric groups specified by the colours. |
| C8 | C8 default 15 | [`Locked.two_normals`](answers/lean/index.html?lang=en&theorem=Locked.two_normals) | Check the subgroup hypotheses against the list of 36 conjugacy classes. |
| D1 | D1 default 19 | [`Orbits.annihilator`](answers/lean/index.html?lang=en&theorem=Orbits.annihilator) | Distinguish integer annihilators from the geometric realization of the image. |
| D2 | D2 default 26 | [`TopCounts.plane`](answers/lean/index.html?lang=en&theorem=TopCounts.plane) | Compare the count in the plane to the classes reached on a board. |
| D3 | D3 default 18 | [`ExteriorChecks.multipleFour`](answers/lean/index.html?lang=en&theorem=ExteriorChecks.multipleFour) | Compare the multiple in the exterior calculation with the sharp statement in D4. |
| D4 | D4 default 105 | [`IntegralImage.four_membership`](answers/lean/index.html?lang=en&theorem=IntegralImage.four_membership) | Read the membership test with its integral lattice. Individual slide and winding checks appear separately. |
| D5 | D5 default 71 | [`CountTable.values_18_7`](answers/lean/index.html?lang=en&theorem=CountTable.values_18_7) | Check a tabulated value and the scope of the count for disjoint triangles. |
| D6 | D6 default 14 | [`FlagSpanning.largeCombination`](answers/lean/index.html?lang=en&theorem=FlagSpanning.largeCombination) | Distinguish span of the given motions from the unknown full image. |
| D7 | D7 default 32 | [`ColourTests.recover_profile`](answers/lean/index.html?lang=en&theorem=ColourTests.recover_profile) | Compare the recovered profile with the congruence test on cycles. |
| D8 | D8 default 17 | [`Binary.quotient_list`](answers/lean/index.html?lang=en&theorem=Binary.quotient_list) | Inspect the hypotheses on the two-primary quotient. |
| D9 | D9 default 18 | [`Threshold.minimum`](answers/lean/index.html?lang=en&theorem=Threshold.minimum) | Read the minimum with the allowed colour transfers fixed. |
| D10 | D10 default 19 | [`Layers.simultaneousExponents`](answers/lean/index.html?lang=en&theorem=Layers.simultaneousExponents) | Inspect the primary conditions for the selected interval of lattices. |
| D11 | D11 default 19 | [`Counts.optimalAtThree`](answers/lean/index.html?lang=en&theorem=Counts.optimalAtThree) | The minimum concerns universal recovery by one subgroup norm and relabelling. |
| D12 | D12 default 17 | [`IntSumDiff.antiInvariant`](answers/lean/index.html?lang=en&theorem=IntSumDiff.antiInvariant) | Compare the parity calculation with the construction on the cover. |
| D13 | D13 default 22 | [`FourSigns.rightSign`](answers/lean/index.html?lang=en&theorem=FourSigns.rightSign) | Read the sign choices together with the restrictions on direct transfers. |
| D14 | D14 default 22 | [`FourfoldIndex.selectedCounts`](answers/lean/index.html?lang=en&theorem=FourfoldIndex.selectedCounts) | Inspect the selected finite counts. The resulting bound 36 is sufficient. Its minimality is open. |
| D15 | D15 default 32 | [`PairTransfer.enoughNames`](answers/lean/index.html?lang=en&theorem=PairTransfer.enoughNames) | Check the pairing and the number of names required for this transfer method. |
| E1 | E1 default 28 | [`Face.evalCycle`](answers/lean/index.html?lang=en&theorem=Face.evalCycle) | Compare signed evaluations with the central-face incidence convention. |
| E2 | E2 default 47 | [`Jumps.allEdges`](answers/lean/index.html?lang=en&theorem=Jumps.allEdges) | Check the edge conditions that enter the calculation. |
| E3 | E3 default 38 | [`Census.sandwich`](answers/lean/index.html?lang=en&theorem=Census.sandwich) | Compare the bounding argument with the numerical inputs for the 512 masks. |
| E4 | E4 default 74 | [`Joint.vertexPotential`](answers/lean/index.html?lang=en&theorem=Joint.vertexPotential) | Compare the potential and the integral lattice tests. The grid retains all its edges. |
| F1 | F1 default 11 | [`Strip.firstSquares`](answers/lean/index.html?lang=en&theorem=Strip.firstSquares) | Word and strip calculations. Integral comparisons are assumed. |
| F2 | F2 default 9 | [`Multi.comparisonTable`](answers/lean/index.html?lang=en&theorem=Multi.comparisonTable) | Check the comparison table. Read the total-degree-two boundary images and the order on overlaps in the paper. Integral comparisons are assumed. |
| F3 | F3 default 17 | [`Uniform.envelope`](answers/lean/index.html?lang=en&theorem=Uniform.envelope) | The numerical envelope and word identities supplement the topological argument. Integral comparisons are assumed. |
| F4 | F4 default 28 | [`Wall.rankSample`](answers/lean/index.html?lang=en&theorem=Wall.rankSample) | Local calculations on walls and words. Integral comparisons and the proof of the general topological assertion are outside this export. |
| F5 | F5 default 34 | [`Maxima.columnBound`](answers/lean/index.html?lang=en&theorem=Maxima.columnBound) | Inspect the bound and the counterexample argument independently of the sufficiency claim in F4. |
| F6 | F6 default 19 | [`Series.density`](answers/lean/index.html?lang=en&theorem=Series.density) | Check the density calculation and the separate hypothesis on the size of the rectangle. |
| G1 | G1 default 18 | [`ThreePaths.distance_sum`](answers/lean/index.html?lang=en&theorem=ThreePaths.distance_sum) | Check the distance estimate and the geometric argument for the five-disc case in section 21. |
| G2 | G2 default 39 | [`AngularCuts.reversed`](answers/lean/index.html?lang=en&theorem=AngularCuts.reversed) | Separate the collinearity calculation from equality with a board image. |
| G3 | G3 default 15 | [`StarDefect.mod4_cases`](answers/lean/index.html?lang=en&theorem=StarDefect.mod4_cases) | Inspect the congruences and the equivariance required of the lifting rule. |
| G4 | G4 default 45 | [`VisibleMap.edgeInverse`](answers/lean/index.html?lang=en&theorem=VisibleMap.edgeInverse) | Read the map and the kernel separately from the computation of the ambient first Betti number. |
| G5 | G5 default 49 | [`LineLifts.notSplitFour`](answers/lean/index.html?lang=en&theorem=LineLifts.notSplitFour) | Compare the extension test with the unordered configuration argument. |
| G6 | G6 default 70 | [`Distinction.oddOrderBand`](answers/lean/index.html?lang=en&theorem=Distinction.oddOrderBand) | Compare the signed blocks, weights and the underlying comparison map. An abstract group alone does not determine the answer. |
