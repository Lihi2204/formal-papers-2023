# Structure Constants and Chevalley Commutators for Type $F_4$ (`arXiv:2312.03439v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey G. Kolesnikov and Anna I. Polovinkina, *"The Table of the Structure Constants for the Complex Simple Lie Algebra of Type $F_4$ and its Application to the Calculation of Commutators in the Chevalley Group of Type $F_4$ over Fields and Rings"* (`arXiv:2312.03439v1`, 2023-12-06).

## Source & Attribution

- **Title**: *The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields and Rings*
- **Author(s)**: Sergey G. Kolesnikov, Anna I. Polovinkina
- **Copyright**: Copyright © 2023 Sergey G. Kolesnikov, Anna I. Polovinkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03439 (`arXiv:2312.03439v1`, math.GR, 2023-12-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2312_03439` across the modules in [`Papers/arxiv_2312_03439/`](Papers/arxiv_2312_03439/).
- **Canonical carriers**: Built directly over `Mathlib` Euclidean spaces, Lie algebras, algebras/rings, and simple graphs, together with `TauCeti.DynkinType.F4`, `TauCeti.IsChevalleySystem`, `TauCeti.IsExtraspecialPair`, `F4.lieAlgebraBaseChange`, `TauCeti.DynkinType.ChevalleyDatum`, `DynkinType.scChevalleyDatum`, and `F4.chevalleyGroup`.
- **Coverage & Discrepancies**: All seven numbered theorems (`Theorems 1–7`), both definitions (`Definitions 1–2`), all twelve tables (`Tables 1–12`), all `116` structure-constant derivation steps, all seven diagrams (`Pictures 1–7`), all `272` symbolic commutator formulas of §1.4, and all `272` all-positive special-case formulas of §2.2 of `arXiv:2312.03439v1` are formalized. Every local typographical discrepancy discovered in the source TeX is formally refuted by a counterexample under standard Lean axioms and replaced by its sharp repaired identity; see [Formalization Notes](#formalization-notes) for the itemized table.

## Module Architecture

| Module | Paper Section | Key Formalized Contents |
| :--- | :--- | :--- |
| [`RootSystem.lean`](Papers/arxiv_2312_03439/RootSystem.lean) | §1.1, Table 1 | Euclidean $F_4$ roots in `EuclideanSpace ℝ (Fin 4)`, Bourbaki base $\{a,b,c,d\}$, lexicographic order `f4LexLinearOrder`, Table 1 (`table1PosRoot`, `table1Height`, `table1Length`), compatibility with `f4SimplyConnectedRootDatum`, §1.1 discrepancies (`not_f4Base_printedLine129`, `two_smul_e_notMem_f4EuclideanRoots`). |
| [`StructureTables.lean`](Papers/arxiv_2312_03439/StructureTables.lean) | §1.2 Table 2, §2.1 Tables 5–6 | Table 1–to–`TauCeti` bijection `f4LexEquiv`, 20 extraspecial pairs `ExtraspecialSigns`, `f4PosStructureConstant`, `f4StructureConstant`, coboundary formula `f4Table2Formula_eq`, Tables 5–6 (`f4Table5`, `f4Table6`, `f4PosStructureConstant_pos_pos`, `f4PosStructureConstant_pos_neg`). |
| [`StructureTableFormulas.lean`](Papers/arxiv_2312_03439/StructureTableFormulas.lean) | §1.2 Tables 3–4 | Symbolic structure-constant formulas `f4Table3Formula_eq` and `f4Table4Formula_eq`, plus Table 3 line 254 non-root counterexample `table3_line254_printedVector_notMem_f4EuclideanRoots` and repair `f4StructureConstant_bAddC_table1Pos20`. |
| [`StructureDerivation.lean`](Papers/arxiv_2312_03439/StructureDerivation.lean) | §1.2 steps `(001)–(116)`, Pictures 1–6 | Carter identities on `F4` (`f4StepEquation_f4StructureConstant`), topological DAG `f4StepDeps`, Pictures 1–6 edge discrepancies `f4PictureEdges_discrepancies` and repair `mem_f4StepDeps_iff_repairedPictureEdges`, step `(050)` non-root counterexamples and repair `step050_repaired_identity`. |
| [`StructureConstants.lean`](Papers/arxiv_2312_03439/StructureConstants.lean) | §1.2 Theorem 1, §2.1 Theorem 2 | Genuine Lie-algebra Chevalley-system realization over `ℚ` and `ℂ` (`isChevalleySystem_f4ComplexChevalleySystem`, `isSimple_f4ComplexLieAlgebra`), **Theorem 1** (`f4ComplexRootVector_lie_table3`, `f4ComplexRootVector_lie_table4`), **Theorem 2** (`f4ComplexRootVector_allOnes_table5`, `f4ComplexRootVector_allOnes_table6`), and 20-sign realization `f4StructureConstant_pinnedExtraspecialSigns`. |
| [`RootDecompositions.lean`](Papers/arxiv_2312_03439/RootDecompositions.lean) | §3.1 Definitions 1–2 | Generic $s$-decompositions wrt $\Delta \subseteq \Pi(\Phi)$, $Q_{r,s}^\Delta$, and $K_{r,s}^\Delta$ (`numberK`) for any valid `DynkinType`, with first-step, last-step, and sign-coboundary identities. |
| [`RootDecompositionMatrices.lean`](Papers/arxiv_2312_03439/RootDecompositionMatrices.lean) | §3.1 Theorems 3–4, §3.2 Theorem 5 | Directed graphs $G(\Phi^\pm, \Delta)$, adjacency/weight matrices, **Theorem 3** (`card_properRootDecompositions_neg_eq_sum_pow`), **Theorem 4** (`numberK_pos_eq_sum_pow`, `numberK_neg_eq_sum_pow`), and **Theorem 5** (`numberK_pos_eq_neg_swap`). |
| [`GraphTables.lean`](Papers/arxiv_2312_03439/GraphTables.lean) | §3.2 Picture 7 | Bridge between `DynkinType.F4` and Table 1 all-positive constants, `f4DeltaAll`, `f4DeltaBCD`, and **Picture 7** (`f4Picture7Edges`, `negRootDigraph_adj_f4DeltaAll_iff`, `negRootDigraph_adj_f4DeltaBCD_iff`). |
| [`GraphTableVerification.lean`](Papers/arxiv_2312_03439/GraphTableVerification.lean) | §3.2 Matrices & Tables 7–12 | Printed $24 \times 24$ adjacency/weight matrices and **Tables 7–12** (`f4Table7_eq_card_properRootDecompositions`, `f4Table8_eq_numberK`, `f4Table9_eq_f4Table8_duality`, `f4Table10_eq_card_properRootDecompositions`, `f4Table11_eq_numberK`, `f4Table12_eq_f4Table11_duality`). |
| [`IteratedCommutatorsPos.lean`](Papers/arxiv_2312_03439/IteratedCommutatorsPos.lean) | §3.3 Theorem 6 | Right-normed iterated commutators in `D.points R` for any Chevalley datum `D : ChevalleyDatum t ht`, `datumHigherHeightRootSubgroup`, and **Theorem 6** (`iteratedCommutator_pos_eq_mul_higherHeight`). |
| [`IteratedCommutatorsNeg.lean`](Papers/arxiv_2312_03439/IteratedCommutatorsNeg.lean) | §3.3 Theorem 7 | Quasiregular / square-zero ideals (`IsQuasiregularIdeal`), `datumTorusAndHigherHeightSubgroup`, and **Theorem 7** (`iteratedCommutator_neg_eq_mul_torus_higherHeight`) for any Chevalley datum `D : ChevalleyDatum t ht`. |
| [`IteratedCommutators.lean`](Papers/arxiv_2312_03439/IteratedCommutators.lean) | §3.3 $F_4$ specializations | $F_4$ specializations of Theorems 6–7 for arbitrary and simply connected Chevalley data (`f4_datum_iteratedCommutator_*`, `f4_iteratedCommutator_*`) and explicit integer / dual-number witnesses. |
| [`ChevalleyCommutator.lean`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean) | §1.3 | Torus-based root-subgroup separation `signedRootSubgroup_ne_of_ne`, `f4SignedRootSubgroup` in `F4.chevalleyGroup valid_F4 R`, general 1-factor and 2-factor commutator identities (Cases 1–3), and general §1.3 line 2284 disproof `signedRootSubgroup_comm_neg_case1_printedLine2284_ne`. |
| [`CommutatorTableEngine.lean`](Papers/arxiv_2312_03439/CommutatorTableEngine.lean) | §1.3–§1.4, §2.2 | Computable factor specification `CommFormulaSpec`, symbolic/all-positive evaluation bridge `f4_commutator_eq_evalCommRHS_expected`, complex disproof engine `exists_complex_ne_evalCommRHS_of_isDisprovable`, and concrete $F_4$ line 2284 witness `f4_line2284_counterexample`. |
| [`CommutatorFormulasPosNeg.lean`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) | §1.4 Pos/Neg `(01)–(68)` | All 68 positive (`64` exact + `4` repaired) and 68 negative (`63` exact + `5` repaired) commutator formulas over every `[CommRing R]`, `8` complex disproofs, negative `(20)` non-root analysis, and pair completeness (`section14_pos_pair_completeness`, `section14_neg_pair_completeness`). |
| [`CommutatorFormulasMixed.lean`](Papers/arxiv_2312_03439/CommutatorFormulasMixed.lean) | §1.4 Mixed `(001)–(136)` | All 136 mixed-sign commutator formulas (`99` exact + `37` repaired) over every `[CommRing R]`, `37` complex disproofs (`section14_mixed_printed_disproof_forall`), and 136-pair completeness (`section14_mixed_pair_completeness`). |
| [`SpecialCaseFormulas.lean`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean) | §2.2 `(01)–(68)`, `(001)–(136)` | All 272 all-positive commutator formulas (`222` exact + `50` repaired) over every `[CommRing R]`, `49` root-valued complex disproofs + negative `(20)` non-root analysis, 272-pair completeness (`section22_pair_completeness`), and §1.4 specialization agreement (`section22_spec_matches_section14_allOnes`). |

## Formalization Notes

All local typographical discrepancies and minor hypothesis adjustments in `arXiv:2312.03439v1` are summarized below; every mathematical discrepancy is refuted under standard Lean axioms and paired with its exact identity:

- **§1.1 Root system**: [`not_f4Base_printedLine129`](Papers/arxiv_2312_03439/RootSystem.lean), [`two_smul_e_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/RootSystem.lean).
- **§1.2 Table 3, step `(050)`, Pictures 1 & 3**: [`table3_line254_printedVector_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/StructureTableFormulas.lean) / [`f4StructureConstant_bAddC_table1Pos20`](Papers/arxiv_2312_03439/StructureTableFormulas.lean); [`step050_printedFirstSubscript_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/StructureDerivation.lean), [`step050_printedSecondSubscript_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/StructureDerivation.lean) / [`step050_repaired_identity`](Papers/arxiv_2312_03439/StructureDerivation.lean); [`f4PictureEdges_discrepancies`](Papers/arxiv_2312_03439/StructureDerivation.lean) / [`mem_f4StepDeps_iff_repairedPictureEdges`](Papers/arxiv_2312_03439/StructureDerivation.lean).
- **§1.3 Line 2284**: [`signedRootSubgroup_comm_neg_case1_printedLine2284_ne`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`f4_line2284_counterexample`](Papers/arxiv_2312_03439/CommutatorTableEngine.lean) / [`signedRootSubgroup_comm_neg_case1`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean).
- **§1.3 Cases 2–3 ($G_2$ root-string hypotheses)**: [`signedRootSubgroup_comm_case2`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`signedRootSubgroup_comm_neg_case2`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`signedRootSubgroup_comm_case3`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`signedRootSubgroup_comm_neg_case3`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`f4SignedRootSubgroup_comm_case2`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), and [`f4SignedRootSubgroup_comm_case3`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean) generalize fields $K$ to arbitrary `[CommRing R]` and explicitly include the length-4 root-string exclusion hypotheses $3r+s, 3r+2s \notin \Phi$ (Case 2) and $r+3s \notin \Phi$ (Case 3), which hold automatically for $F_4$ and every non-$G_2$ reduced indecomposable root system.
- **§1.4 Commutator tables (`46` formula discrepancies + tag `\eqno{(43)}` at `pos (51)`)**: [`section14_pos_printed_disproof_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_neg_printed_disproof_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_neg20_printedVector_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_neg20_printedTuple_notMem_f4SimpleCoeff`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_neg20_oneFactor_ne`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_mixed_printed_disproof_forall`](Papers/arxiv_2312_03439/CommutatorFormulasMixed.lean), paired with [`section14_pos_repaired_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_neg_repaired_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), [`section14_neg20_repaired`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean), and [`section14_mixed_repaired_forall`](Papers/arxiv_2312_03439/CommutatorFormulasMixed.lean).
- **§2.2 All-positive commutator tables (`50` formula discrepancies)**: [`section22_pos_printed_disproof_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg_printed_disproof_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg20_printedVector_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg20_printedTuple_notMem_f4SimpleCoeff`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg20_oneFactor_ne`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_mixed_printed_disproof_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), paired with [`section22_pos_repaired_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg_repaired_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg20_repaired`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), and [`section22_mixed_repaired_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean).
- **§3.1 Theorems 3–4 (height ordering)**: [`card_properRootDecompositions_pos_eq_pow_posAdjMatrix`](Papers/arxiv_2312_03439/RootDecompositionMatrices.lean), [`card_properRootDecompositions_neg_eq_pow_negAdjMatrix`](Papers/arxiv_2312_03439/RootDecompositionMatrices.lean), [`numberK_pos_eq_pow_posWeightMatrix`](Papers/arxiv_2312_03439/RootDecompositionMatrices.lean), and [`numberK_neg_eq_pow_negWeightMatrix`](Papers/arxiv_2312_03439/RootDecompositionMatrices.lean) explicitly include the implicitly required $\mathrm{ht}(s) \le \mathrm{ht}(r)$ assumption for the natural-number matrix power $(\mathrm{ht}(r) - \mathrm{ht}(s))$; height-unrestricted sum-of-powers formulations (`card_properRootDecompositions_neg_eq_sum_pow`, `numberK_pos_eq_sum_pow`, `numberK_neg_eq_sum_pow`) are also proved.

Every item below records a local typographical, formula, or hypothesis adjustment relative to the compiled LaTeX source `main.tex` of Sergey G. Kolesnikov and Anna I. Polovinkina, *"The Table of the Structure Constants for the Complex Simple Lie Algebra of Type $F_4$ and its Application to the Calculation of Commutators in the Chevalley Group of Type $F_4$ over Fields and Rings"* (`arXiv:2312.03439v1`, 2023-12-06). Each mathematical discrepancy is formally refuted by a counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and paired with its sharp repaired theorem in `Papers.arxiv_2312_03439`.

---

### 1. Root System, Structure Tables, Diagrams, Commutator Cases, and Matrix Formulas (§1.1–§1.3, §3.1)

| Section / Item | Source Location | Discrepancy in Source | Lean Counterexample / Repair |
| :--- | :--- | :--- | :--- |
| §1.1 $\pm e_i \pm e_j$ index range | `main.tex:121, 135` | Index restriction written $(1 \le i \le 4)$ without $i < j$; taking $i = j$ produces $2 e_i$ of squared norm $4 \notin F_4$. | Counterexample: [`two_smul_e_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/RootSystem.lean). |
| §1.1 Fundamental roots $\Pi(F_4)$ | `main.tex:129` | First display prints $a = e_2 - e_1, b = e_3 - e_2$ instead of Bourbaki roots $a = e_2 - e_3, b = e_3 - e_4$ used in Table 1 and throughout the paper. | Counterexample: [`not_f4Base_printedLine129`](Papers/arxiv_2312_03439/RootSystem.lean). |
| §1.2 Table 3 `(047)` | `main.tex:254` | Row label under $N_{b+c, r}$ prints $a + 2b + 3d + 2d$ (squared norm $31 \notin F_4$) instead of $a + 2b + 3c + 2d$. | Counterexample: [`table3_line254_printedVector_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/StructureTableFormulas.lean); Repair: [`f4StructureConstant_bAddC_table1Pos20`](Papers/arxiv_2312_03439/StructureTableFormulas.lean). |
| §1.2 Step `001.`, `41.`, `049.` | `main.tex:412–420, 785, 888` | Item `001.` is printed twice (`412–415` and `417–420`); header `41.` omits leading zero (`785`); display for `049.` (`888`) writes summands in order $a+2d+4c+2b$ inside $S$. | Formula equations verified by [`f4StepEquation_f4StructureConstant`](Papers/arxiv_2312_03439/StructureDerivation.lean). |
| §1.2 Step `(050)` | `main.tex:908` | Displayed identity prints non-root subscripts $a+2b+4c+2b$ ($\|\cdot\|^2 = 10$) and $-2a-3b-4c-2b$ ($\|\cdot\|^2 = 14$) instead of $a+2b+4c+2d$ and $-2a-3b-4c-2d$. | Counterexamples: [`step050_printedFirstSubscript_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/StructureDerivation.lean), [`step050_printedSecondSubscript_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/StructureDerivation.lean); Repair: [`step050_repaired_identity`](Papers/arxiv_2312_03439/StructureDerivation.lean). |
| §1.2 Pictures 1 and 3 | `main.tex:1855, 1912, 2033, 2070` | Picture 1 prints reversed arrow `53 → 34` (text cites `34 → 53`) and self-loop `45 → 45` (node label `45` instead of `16`, intended `16 → 45`); Picture 3 prints `26 → 46` (intended `26 → 45`) and `16 → 33` (intended `15 → 33`); isolated base steps `19, 28` and terminal steps `14, 116` are omitted from Pictures 1–6. | Counterexample: [`f4PictureEdges_discrepancies`](Papers/arxiv_2312_03439/StructureDerivation.lean); Repair: [`f4RepairedPictureEdges`](Papers/arxiv_2312_03439/StructureDerivation.lean), [`mem_f4StepDeps_iff_repairedPictureEdges`](Papers/arxiv_2312_03439/StructureDerivation.lean). |
| §1.3 Case 1 (negative) | `main.tex:2284` | Displays $[x_{-s}(u), x_{-r}(t)] = x_{-r-s}(C_{11,-r,-s}(-t)u) = x_{r+s}(-N_{sr} t u)$ with $x_{r+s}$ in the final equality instead of $x_{-r-s}$. | General disproof: [`signedRootSubgroup_comm_neg_case1_printedLine2284_ne`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean); Concrete $F_4$ witness: [`f4_line2284_counterexample`](Papers/arxiv_2312_03439/CommutatorTableEngine.lean); Repair: [`signedRootSubgroup_comm_neg_case1`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean). |
| §1.3 Cases 2–3 ($G_2$ exclusion) | `main.tex:2226, 2287–2315` | States Cases 2)–3) for any reduced indecomposable root system $\Phi$ over a field $K$ assuming only $2r+s \in \Phi, r+2s \notin \Phi$ (Case 2) or $2r+s \notin \Phi, r+2s \in \Phi$ (Case 3); in type $G_2$, length-4 root strings ($3r+s, 3r+2s \in \Phi$ or $r+3s \in \Phi$) produce extra factors. | Generalizations over `[CommRing R]` with explicit exclusions $3r+s, 3r+2s \notin \Phi$ / $r+3s \notin \Phi$ (automatic for $F_4$): [`signedRootSubgroup_comm_case2`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`signedRootSubgroup_comm_neg_case2`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`signedRootSubgroup_comm_case3`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`signedRootSubgroup_comm_neg_case3`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`f4SignedRootSubgroup_comm_case2`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean), [`f4SignedRootSubgroup_comm_case3`](Papers/arxiv_2312_03439/ChevalleyCommutator.lean). |
| §3.1 Theorems 3–4 ($\mathrm{ht}(s) \le \mathrm{ht}(r)$) | `main.tex:5619–5626` | Uses matrix exponent $k = \mathrm{ht}(r) - \mathrm{ht}(s)$ without stating $\mathrm{ht}(s) \le \mathrm{ht}(r)$ explicitly (since $T_\pm(\Delta)$ and $N_\pm(\Delta)$ are strictly upper-triangular nilpotent). | Explicit guard `(scBase t ht).height s.1 ≤ (scBase t ht).height r.1` on `^ (height r - height s).toNat` theorems and unrestricted `*_eq_sum_pow` theorems in [`RootDecompositionMatrices.lean`](Papers/arxiv_2312_03439/RootDecompositionMatrices.lean). |

---

### 2. General Symbolic Commutator Formulas of §1.4 (`272` Formulas)

In §1.4, **46** formulas (`4` positive, `5` negative, `37` mixed-sign) differ from the true Chevalley commutator identities, and positive `(51)` at `main.tex:2656` misprints `\eqno{(43)}` in place of `\eqno{(51)}` (the formula of `(51)` itself is exact).

- **Positive-root disproofs (`4`)**: [`section14_pos_printed_disproof_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) refutes all four printed formulas in `F4.chevalleyGroup valid_F4 ℂ` for every `s : ExtraspecialSigns`; [`section14_pos_repaired_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) proves all four repairs over every commutative ring `R`.
- **Negative-root disproofs (`5`)**: [`section14_neg_printed_disproof_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) refutes `(03)`, `(31)`, `(48)`, and `(59)` in `F4.chevalleyGroup valid_F4 ℂ`; for `(20)`, [`section14_neg20_printedVector_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) and [`section14_neg20_printedTuple_notMem_f4SimpleCoeff`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) prove that the printed subscript $b - 2c - 2d$ (`\|b - 2c - 2d\|^2 = 10`) is not a root of $F_4$, and [`section14_neg20_oneFactor_ne`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) shows the truncated one-factor product is also unequal over `ℂ`; [`section14_neg_repaired_forall`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) and [`section14_neg20_repaired`](Papers/arxiv_2312_03439/CommutatorFormulasPosNeg.lean) prove all five repairs over every `[CommRing R]`.
- **Mixed-sign disproofs (`37`)**: [`section14_mixed_printed_disproof_forall`](Papers/arxiv_2312_03439/CommutatorFormulasMixed.lean) refutes all 37 printed formulas in `F4.chevalleyGroup valid_F4 ℂ` for every `s : ExtraspecialSigns`; [`section14_mixed_repaired_forall`](Papers/arxiv_2312_03439/CommutatorFormulasMixed.lean) proves all 37 repairs over every `[CommRing R]`.

### 2.1 §1.4 Positive-Root Formula Discrepancies (`4` formulas + `1` tag typo)

| Formula | Source | Commutator | Printed RHS | Repaired RHS |
| :--- | :--- | :--- | :--- | :--- |
| `(51)` tag | `main.tex:2656` | $[x_{b+2c+d}(u), x_a(t)]$ | Prints `\eqno{(43)}` | Equation number is `(51)`; mathematical formula is exact. |
| `(31)` | `main.tex:2521` | $[x_b(u), x_{a+b+2c+d}(t)]$ | $x_{a+2b+2c+d}(\varepsilon_{68}\gamma_2 tu)$ | $x_{a+2b+2c+d}(\varepsilon_{68}\gamma_2 tu)\,x_{2a+3b+4c+2d}(-\varepsilon_{80}\delta_{3456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(39)` | `main.tex:2570` | $[x_{b+c}(u), x_{a+2b+3c+2d}(t)]$ | $x_{a+b}(-2\delta_{16}\gamma_3 tu)$ | $x_{a+3b+4c+2d}(-2\delta_{16}\gamma_3 tu)$ |
| `(48)` | `main.tex:2632` | $[x_{b+2c}(u), x_{a+b+c+d}(t)]$ | $x_{a+2b+3c+d}(-\varepsilon_{58}\delta_{1245}\gamma_2 tu)$ | $x_{a+2b+3c+d}(-\varepsilon_{58}\delta_{1245}\gamma_2 tu)\,x_{2a+3b+4c+2d}(-\varepsilon_{80}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(59)` | `main.tex:2714` | $[x_{b+2c+2d}(u), x_{a+b+c}(t)]$ | $x_{a+2b+3c+2d}(\varepsilon_{3480}\delta_{1245}\gamma_2 tu)$ | $x_{a+2b+3c+2d}(\varepsilon_{3480}\delta_{1245}\gamma_2 tu)\,x_{2a+3b+4c+2d}(-\varepsilon_{3480}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$ |

### 2.2 §1.4 Negative-Root Formula Discrepancies (`5` formulas)

| Formula | Source | Commutator | Printed RHS | Repaired RHS |
| :--- | :--- | :--- | :--- | :--- |
| `(03)` | `main.tex:2813–2814` | $[x_{-d}(u), x_{-b-2c}(t)]$ | $x_{-b-2c-d}(-\varepsilon_3 tu)\,x_{-b-2c-2d}(-\varepsilon_{34} tu)$ | $x_{-b-2c-d}(-\varepsilon_3 tu)\,x_{-b-2c-2d}(-\varepsilon_{34} t u^2)$ |
| `(20)` | `main.tex:2931–2932` | $[x_{-c-d}(u), x_{-b}(t)]$ | $x_{-b-c-d}(-\varepsilon_{12}\delta_1 tu)\,x_{b-2c-2d}(-\varepsilon_{34}\delta_{12} t u^2)$ (`b-2c-2d ∉ F_4`) | $x_{-b-c-d}(-\varepsilon_{12}\delta_1 tu)\,x_{-b-2c-2d}(-\varepsilon_{34}\delta_{12} t u^2)$ |
| `(31)` | `main.tex:3010` | $[x_{-b}(u), x_{-a-b-2c-d}(t)]$ | $x_{-a-2b-2c-d}(-\varepsilon_{68}\gamma_2 tu)$ | $x_{-a-2b-2c-d}(-\varepsilon_{68}\gamma_2 tu)\,x_{-2a-3b-4c-2d}(-\varepsilon_{80}\delta_{3456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(48)` | `main.tex:3136` | $[x_{-b-2c}(u), x_{-a-b-c-d}(t)]$ | $x_{-a-2b-3c-d}(\varepsilon_{58}\delta_{1245}\gamma_2 tu)$ | $x_{-a-2b-3c-d}(\varepsilon_{58}\delta_{1245}\gamma_2 tu)\,x_{-2a-3b-4c-2d}(-\varepsilon_{80}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(59)` | `main.tex:3227` | $[x_{-b-2c-2d}(u), x_{-a-b-c}(t)]$ | $x_{-a-2b-3c-2d}(-\varepsilon_{3480}\delta_{1245}\gamma_2 tu)$ | $x_{-a-2b-3c-2d}(-\varepsilon_{3480}\delta_{1245}\gamma_2 tu)\,x_{-2a-3b-4c-2d}(-\varepsilon_{3480}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$ |

### 2.3 §1.4 Mixed-Sign Formula Discrepancies (`37` formulas)

| Formula | Source | Commutator | Printed RHS | Repaired RHS |
| :--- | :--- | :--- | :--- | :--- |
| `(030)` | `main.tex:3513` | $[x_b(u), x_{-b-c}(t)]$ | $x_{-c}(\delta_1 tu)$ | $x_{-c}(\delta_1 tu)\,x_{-b-2c}(-\delta_{12} t^2 u)$ |
| `(032)` | `main.tex:3521` | $[x_b(u), x_{-b-c-d}(t)]$ | $x_{-c-d}(\varepsilon_{12}\delta_1 tu)$ | $x_{-c-d}(\varepsilon_{12}\delta_1 tu)\,x_{-b-2c-2d}(-\varepsilon_{34}\delta_{12} t^2 u)$ |
| `(034)` | `main.tex:3535` | $[x_b(u), x_{-a-2b-2c-d}(t)]$ | $x_{-a-b-2c-d}(-\varepsilon_{68}\gamma_2 tu)$ | $x_{-a-b-2c-d}(-\varepsilon_{68}\gamma_2 tu)\,x_{-2a-3b-4c-2d}(\varepsilon_{80}\delta_{3456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(038)` | `main.tex:3559` | $[x_{b+c}(u), x_{-b-2c}(t)]$ | $x_{-c}(\delta_2 tu)$ | $x_{-c}(\delta_2 tu)\,x_b(\delta_{12} t u^2)$ |
| `(049)` | `main.tex:3638` | $[x_{b+c+d}(u), x_{-b-2c-2d}(t)]$ | $x_{-c-d}(\varepsilon_{1234}\delta_2 tu)$ | $x_{-c-d}(\varepsilon_{1234}\delta_2 tu)\,x_b(\varepsilon_{34}\delta_{12} t u^2)$ |
| `(054)` | `main.tex:3677` | $[x_{b+2c}(u), x_{-b-2c-d}(t)]$ | $x_{-d}(\varepsilon_3 tu)$ | $x_{-d}(\varepsilon_3 tu)\,x_{-b-2c-2d}(-\varepsilon_{34} t^2 u)$ |
| `(057)` | `main.tex:3692` | $[x_{b+2c}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-a-b-c-d}(\varepsilon_{58}\delta_{1245}\gamma_2 tu)$ | $x_{-a-b-c-d}(\varepsilon_{58}\delta_{1245}\gamma_2 tu)\,x_{-2a-3b-4c-2d}(\varepsilon_{80}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(062)` | `main.tex:3731` | $[x_{b+2c+d}(u), x_{-b-2c-2d}(t)]$ | $x_{-d}(\varepsilon_4 tu)$ | $x_{-d}(\varepsilon_4 tu)\,x_{b+2c}(\varepsilon_{34} t u^2)$ |
| `(069)` | `main.tex:3790` | $[x_{b+2c+2d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-a-b-c}(-\varepsilon_{3480}\delta_{1245}\gamma_2 tu)$ | $x_{-a-b-c}(-\varepsilon_{3480}\delta_{1245}\gamma_2 tu)\,x_{-2a-3b-4c-2d}(\varepsilon_{3480}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$ |
| `(073)` | `main.tex:3814` | $[x_a(u), x_{-a-b-c}(t)]$ | $x_{-b-c}(\delta_{13}\gamma_1 tu)$ | $x_{-b-c}(\delta_{13}\gamma_1 tu)\,x_{-a-2b-2c}(\delta_{34}\gamma_{12} t^2 u)$ |
| `(074)` | `main.tex:3818` | $[x_a(u), x_{-a-b-c-d}(t)]$ | $x_{-b-c-d}(\varepsilon_{25}\delta_{13}\gamma_1 tu)$ | $x_{-b-c-d}(\varepsilon_{25}\delta_{13}\gamma_1 tu)\,x_{-a-2b-2c-2d}(\varepsilon_{89}\delta_{34}\gamma_{12} t^2 u)$ |
| `(076)` | `main.tex:3826` | $[x_a(u), x_{-a-b-2c-d}(t)]$ | $x_{-b-2c-d}(\varepsilon_{36}\delta_{1234}\gamma_1 tu)$ | $x_{-b-2c-d}(\varepsilon_{36}\delta_{1234}\gamma_1 tu)\,x_{-a-2b-4c-2d}(\varepsilon_{80}\delta_{3456}\gamma_{12} t^2 u)$ |
| `(079)` | `main.tex:3846` | $[x_{a+b}(u), x_{-a-b-c}(t)]$ | $x_{-c}(\delta_3 tu)$ | $x_{-c}(\delta_3 tu)\,x_{-a-b-2c}(-\delta_{34} t^2 u)$ |
| `(080)` | `main.tex:3850` | $[x_{a+b}(u), x_{-a-b-c-d}(t)]$ | $x_{-c-d}(\varepsilon_{15}\delta_3 tu)$ | $x_{-c-d}(\varepsilon_{15}\delta_3 tu)\,x_{-a-b-2c-2d}(-\varepsilon_{67}\delta_{34} t^2 u)$ |
| `(082)` | `main.tex:3861` | $[x_{a+b}(u), x_{-a-2b-2c-d}(t)]$ | $x_{-b-2c-d}(\varepsilon_{38}\delta_{1234}\gamma_2 tu)$ | $x_{-b-2c-d}(\varepsilon_{38}\delta_{1234}\gamma_2 tu)\,x_{-a-3b-4c-2d}(\varepsilon_{80}\delta_{3456}\gamma_{23} t^2 u)$ |
| `(086)` | `main.tex:3885` | $[x_{a+b+c}(u), x_{-a-b-2c}(t)]$ | $x_{-c}(\delta_4 tu)$ | $x_{-c}(\delta_4 tu)\,x_{a+b}(\delta_{34} t u^2)$ |
| `(088)` | `main.tex:3893` | $[x_{a+b+c}(u), x_{-a-2b-2c}(t)]$ | $x_{-b-c}(-\delta_{14}\gamma_2 tu)$ | $x_{-b-c}(-\delta_{14}\gamma_2 tu)\,x_a(-\delta_{34}\gamma_{12} t u^2)$ |
| `(094)` | `main.tex:3948` | $[x_{a+b+c+d}(u), x_{-a-b-2c-2d}(t)]$ | $x_{-c-d}(\varepsilon_{1567}\delta_4 tu)$ | $x_{-c-d}(\varepsilon_{1567}\delta_4 tu)\,x_{a+b}(\varepsilon_{67}\delta_{34} t u^2)$ |
| `(096)` | `main.tex:3962` | $[x_{a+b+c+d}(u), x_{-a-2b-2c-2d}(t)]$ | $x_{-b-c-d}(-\varepsilon_{2589}\delta_{14}\gamma_2 tu)$ | $x_{-b-c-d}(-\varepsilon_{2589}\delta_{14}\gamma_2 tu)\,x_a(-\varepsilon_{89}\delta_{34}\gamma_{12} t u^2)$ |
| `(097)` | `main.tex:3967–3969` | $[x_{a+b+c+d}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-b-2c-d}(-2\varepsilon_{58}\delta_{1245}\gamma_2 tu)$ | $x_{-b-2c}(-2\varepsilon_{58}\delta_{1245}\gamma_2 tu)$ |
| `(100)` | `main.tex:4000` | $[x_{a+b+2c}(u), x_{-a-b-2c-d}(t)]$ | $x_{-d}(\varepsilon_6 tu)$ | $x_{-d}(\varepsilon_6 tu)\,x_{-a-b-2c-2d}(-\varepsilon_{67} t^2 u)$ |
| `(102)` | `main.tex:4011` | $[x_{a+b+2c}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-b-c-d}(-\varepsilon_{28}\delta_{15}\gamma_2 tu)$ | $x_{-b-c-d}(-\varepsilon_{28}\delta_{15}\gamma_2 tu)\,x_{-a-3b-4c-2d}(\varepsilon_{80}\delta_{56}\gamma_{23} t^2 u)$ |
| `(105)` | `main.tex:4031` | $[x_{a+b+2c+d}(u), x_{-a-b-2c-2d}(t)]$ | $x_{-d}(\varepsilon_7 tu)$ | $x_{-d}(\varepsilon_7 tu)\,x_{a+b+2c}(\varepsilon_{67} t u^2)$ |
| `(110)` | `main.tex:4074` | $[x_{a+b+2c+d}(u), x_{-a-2b-4c-2d}(t)]$ | $x_{-b-2c-d}(-\varepsilon_{3680}\delta_{1256}\gamma_2 tu)$ | $x_{-b-2c-d}(-\varepsilon_{3680}\delta_{1256}\gamma_2 tu)\,x_a(-\varepsilon_{80}\delta_{3456}\gamma_{12} t u^2)$ |
| `(112)` | `main.tex:4090` | $[x_{a+b+2c+2d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-b-c}(\varepsilon_{6780}\delta_{15}\gamma_2 tu)$ | $x_{-b-c}(\varepsilon_{6780}\delta_{15}\gamma_2 tu)\,x_{-a-3b-4c-2d}(\varepsilon_{6780}\delta_{56}\gamma_{23} t^2 u)$ |
| `(115)` | `main.tex:4110` | $[x_{a+2b+2c}(u), x_{-a-2b-2c-d}(t)]$ | $x_{-d}(\varepsilon_8 tu)$ | $x_{-d}(\varepsilon_8 tu)\,x_{-a-2b-2c-2d}(-\varepsilon_{89} t^2 u)$ |
| `(116)` | `main.tex:4114` | $[x_{a+2b+2c}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-c-d}(-\varepsilon_{18}\delta_5 tu)$ | $x_{-c-d}(-\varepsilon_{18}\delta_5 tu)\,x_{-a-2b-4c-2d}(-\varepsilon_{80}\delta_{56} t^2 u)$ |
| `(119)` | `main.tex:4134` | $[x_{a+2b+2c+d}(u), x_{-a-2b-2c-2d}(t)]$ | $x_{-d}(\varepsilon_9 tu)$ | $x_{-d}(\varepsilon_9 tu)\,x_{a+2b+2c}(\varepsilon_{89} t u^2)$ |
| `(122)` | `main.tex:4152` | $[x_{a+2b+2c+d}(u), x_{-a-3b-4c-2d}(t)]$ | $x_{-b-2c-d}(-\varepsilon_{30}\delta_{1256}\gamma_3 tu)$ | $x_{-b-2c-d}(-\varepsilon_{30}\delta_{1256}\gamma_3 tu)\,x_{a+b}(-\varepsilon_{80}\delta_{3456}\gamma_{23} t u^2)$ |
| `(123)` | `main.tex:4159` | $[x_{a+2b+2c+d}(u), x_{-2a-3b-4c-2d}(t)]$ | $x_{-a-b-2c-d}(\varepsilon_{60}\delta_{3456}\gamma_{13}\alpha_1 tu)$ | $x_{-a-b-2c-d}(\varepsilon_{60}\delta_{3456}\gamma_{13}\alpha_1 tu)\,x_b(-\varepsilon_{80}\delta_{3456}\gamma_{123}\alpha_1 t u^2)$ |
| `(124)` | `main.tex:4169` | $[x_{a+2b+2c+2d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-c}(\varepsilon_{90}\delta_5 tu)$ | $x_{-c}(\varepsilon_{90}\delta_5 tu)\,x_{-a-2b-4c-2d}(-\varepsilon_{90}\delta_{56} t^2 u)$ |
| `(128)` | `main.tex:4199` | $[x_{a+2b+3c+d}(u), x_{-a-2b-4c-2d}(t)]$ | $x_{-c-d}(-\varepsilon_{10}\delta_6 tu)$ | $x_{-c-d}(-\varepsilon_{10}\delta_6 tu)\,x_{a+2b+2c}(\varepsilon_{80}\delta_{56} t u^2)$ |
| `(129)` | `main.tex:4206` | $[x_{a+2b+3c+d}(u), x_{-a-3b-4c-2d}(t)]$ | $x_{-b-c-d}(\varepsilon_{20}\delta_{16}\gamma_3 tu)$ | $x_{-b-c-d}(\varepsilon_{20}\delta_{16}\gamma_3 tu)\,x_{a+b+2c}(-\varepsilon_{80}\delta_{56}\gamma_{23} t u^2)$ |
| `(130)` | `main.tex:4213` | $[x_{a+2b+3c+d}(u), x_{-2a-3b-4c-2d}(t)]$ | $x_{-a-b-c-d}(-\varepsilon_{50}\delta_{36}\gamma_{13}\alpha_1 tu)$ | $x_{-a-b-c-d}(-\varepsilon_{50}\delta_{36}\gamma_{13}\alpha_1 tu)\,x_{b+2c}(-\varepsilon_{80}\delta_{123456}\gamma_{123}\alpha_1 t u^2)$ |
| `(131)` | `main.tex:4222` | $[x_{a+2b+3c+2d}(u), x_{-a-2b-4c-2d}(t)]$ | $x_{-c}(\delta_6 tu)$ | $x_{-c}(\delta_6 tu)\,x_{a+2b+2c+2d}(\varepsilon_{90}\delta_{56} t u^2)$ |
| `(132)` | `main.tex:4229` | $[x_{a+2b+3c+2d}(u), x_{-a-3b-4c-2d}(t)]$ | $x_{-b-c}(-\delta_{16}\gamma_3 tu)$ | $x_{-b-c}(-\delta_{16}\gamma_3 tu)\,x_{a+b+2c+2d}(-\varepsilon_{6780}\delta_{56}\gamma_{23} t u^2)$ |
| `(133)` | `main.tex:4236` | $[x_{a+2b+3c+2d}(u), x_{-2a-3b-4c-2d}(t)]$ | $x_{-a-b-c}(\delta_{36}\gamma_{13}\alpha_1 tu)$ | $x_{-a-b-c}(\delta_{36}\gamma_{13}\alpha_1 tu)\,x_{b+2c+2d}(-\varepsilon_{3480}\delta_{123456}\gamma_{123}\alpha_1 t u^2)$ |

---

### 3. All-Positive Special-Case Commutator Formulas of §2.2 (`272` Formulas)

In §2.2 (`ExtraspecialSigns.allOnes`), **50** formulas (`4` positive, `6` negative, `40` mixed-sign) differ from the true Chevalley commutator identities: the 46 §1.4 discrepancies (with mixed `(100)` and `(129)` also negating the first-factor coefficient sign), negative `(42)`, and mixed `(046)`, `(099)`, and `(101)`.

- **Positive-root disproofs (`4`)**: [`section22_pos_printed_disproof_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean); repaired in [`section22_pos_repaired_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean).
- **Negative-root disproofs (`6`)**: [`section22_neg_printed_disproof_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean) for `(03)`, `(31)`, `(42)`, `(48)`, and `(59)`, plus [`section22_neg20_printedVector_notMem_f4EuclideanRoots`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), [`section22_neg20_printedTuple_notMem_f4SimpleCoeff`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean), and [`section22_neg20_oneFactor_ne`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean) for `(20)`; all six repaired in [`section22_neg_repaired_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean) and [`section22_neg20_repaired`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean).
- **Mixed-sign disproofs (`40`)**: [`section22_mixed_printed_disproof_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean); repaired in [`section22_mixed_repaired_forall`](Papers/arxiv_2312_03439/SpecialCaseFormulas.lean).

### 3.1 §2.2 Positive-Root Formula Discrepancies (`4` formulas)

| Formula | Source | Commutator | Printed RHS | Repaired RHS |
| :--- | :--- | :--- | :--- | :--- |
| `(31)` | `main.tex:4482` | $[x_b(u), x_{a+b+2c+d}(t)]$ | $x_{a+2b+2c+d}(tu)$ | $x_{a+2b+2c+d}(tu)\,x_{2a+3b+4c+2d}(-t^2 u)$ |
| `(39)` | `main.tex:4516` | $[x_{b+c}(u), x_{a+2b+3c+2d}(t)]$ | $x_{a+b}(-2tu)$ | $x_{a+3b+4c+2d}(-2tu)$ |
| `(48)` | `main.tex:4556` | $[x_{b+2c}(u), x_{a+b+c+d}(t)]$ | $x_{a+2b+3c+d}(-tu)$ | $x_{a+2b+3c+d}(-tu)\,x_{2a+3b+4c+2d}(-t^2 u)$ |
| `(59)` | `main.tex:4604` | $[x_{b+2c+2d}(u), x_{a+b+c}(t)]$ | $x_{a+2b+3c+2d}(tu)$ | $x_{a+2b+3c+2d}(tu)\,x_{2a+3b+4c+2d}(-t^2 u)$ |

### 3.2 §2.2 Negative-Root Formula Discrepancies (`6` formulas)

| Formula | Source | Commutator | Printed RHS | Repaired RHS |
| :--- | :--- | :--- | :--- | :--- |
| `(03)` | `main.tex:4674` | $[x_{-d}(u), x_{-b-2c}(t)]$ | $x_{-b-2c-d}(-tu)\,x_{-b-2c-d}(-tu)$ | $x_{-b-2c-d}(-tu)\,x_{-b-2c-2d}(-t u^2)$ |
| `(20)` | `main.tex:4746` | $[x_{-c-d}(u), x_{-b}(t)]$ | $x_{-b-c-d}(-tu)\,x_{b-2c-2d}(-t u^2)$ (`b-2c-2d ∉ F_4`) | $x_{-b-c-d}(-tu)\,x_{-b-2c-2d}(-t u^2)$ |
| `(31)` | `main.tex:4792` | $[x_{-b}(u), x_{-a-b-2c-d}(t)]$ | $x_{-a-2b-2c-d}(-tu)$ | $x_{-a-2b-2c-d}(-tu)\,x_{-2a-3b-4c-2d}(-t^2 u)$ |
| `(42)` | `main.tex:4840` | $[x_{-b-c-d}(u), x_{-a-b-c}(t)]$ | $x_{-a-2b-2c-2d}(tu)$ | $x_{-a-2b-2c-d}(tu)$ |
| `(48)` | `main.tex:4866` | $[x_{-b-2c}(u), x_{-a-b-c-d}(t)]$ | $x_{-a-2b-3c-d}(tu)$ | $x_{-a-2b-3c-d}(tu)\,x_{-2a-3b-4c-2d}(-t^2 u)$ |
| `(59)` | `main.tex:4914` | $[x_{-b-2c-2d}(u), x_{-a-b-c}(t)]$ | $x_{-a-2b-3c-2d}(-tu)$ | $x_{-a-2b-3c-2d}(-tu)\,x_{-2a-3b-4c-2d}(-t^2 u)$ |

### 3.3 §2.2 Mixed-Sign Formula Discrepancies (`40` formulas)

| Formula | Source | Commutator | Printed RHS | Repaired RHS |
| :--- | :--- | :--- | :--- | :--- |
| `(030)` | `main.tex:5098` | $[x_b(u), x_{-b-c}(t)]$ | $x_{-c}(tu)$ | $x_{-c}(tu)\,x_{-b-2c}(-t^2 u)$ |
| `(032)` | `main.tex:5106` | $[x_b(u), x_{-b-c-d}(t)]$ | $x_{-c-d}(tu)$ | $x_{-c-d}(tu)\,x_{-b-2c-2d}(-t^2 u)$ |
| `(034)` | `main.tex:5114` | $[x_b(u), x_{-a-2b-2c-d}(t)]$ | $x_{-a-b-2c-d}(-tu)$ | $x_{-a-b-2c-d}(-tu)\,x_{-2a-3b-4c-2d}(t^2 u)$ |
| `(038)` | `main.tex:5132` | $[x_{b+c}(u), x_{-b-2c}(t)]$ | $x_{-c}(tu)$ | $x_{-c}(tu)\,x_b(t u^2)$ |
| `(046)` | `main.tex:5166` | $[x_{b+c+d}(u), x_{-a-b-c-d}(t)]$ | $x_{-d}(-2tu)$ | $x_{-a}(-2tu)$ |
| `(049)` | `main.tex:5178` | $[x_{b+c+d}(u), x_{-b-2c-2d}(t)]$ | $x_{-c-d}(tu)$ | $x_{-c-d}(tu)\,x_b(t u^2)$ |
| `(054)` | `main.tex:5200` | $[x_{b+2c}(u), x_{-b-2c-d}(t)]$ | $x_{-d}(tu)$ | $x_{-d}(tu)\,x_{-b-2c-2d}(-t^2 u)$ |
| `(057)` | `main.tex:5212` | $[x_{b+2c}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-a-b-c-d}(tu)$ | $x_{-a-b-c-d}(tu)\,x_{-2a-3b-4c-2d}(t^2 u)$ |
| `(062)` | `main.tex:5234` | $[x_{b+2c+d}(u), x_{-b-2c-2d}(t)]$ | $x_{-d}(tu)$ | $x_{-d}(tu)\,x_{b+2c}(t u^2)$ |
| `(069)` | `main.tex:5264` | $[x_{b+2c+2d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-a-b-c}(-tu)$ | $x_{-a-b-c}(-tu)\,x_{-2a-3b-4c-2d}(t^2 u)$ |
| `(073)` | `main.tex:5282` | $[x_a(u), x_{-a-b-c}(t)]$ | $x_{-b-c}(tu)$ | $x_{-b-c}(tu)\,x_{-a-2b-2c}(t^2 u)$ |
| `(074)` | `main.tex:5286` | $[x_a(u), x_{-a-b-c-d}(t)]$ | $x_{-b-c-d}(tu)$ | $x_{-b-c-d}(tu)\,x_{-a-2b-2c-2d}(t^2 u)$ |
| `(076)` | `main.tex:5294` | $[x_a(u), x_{-a-b-2c-d}(t)]$ | $x_{-b-2c-d}(tu)$ | $x_{-b-2c-d}(tu)\,x_{-a-2b-4c-2d}(t^2 u)$ |
| `(079)` | `main.tex:5308` | $[x_{a+b}(u), x_{-a-b-c}(t)]$ | $x_{-c}(tu)$ | $x_{-c}(tu)\,x_{-a-b-2c}(-t^2 u)$ |
| `(080)` | `main.tex:5312` | $[x_{a+b}(u), x_{-a-b-c-d}(t)]$ | $x_{-c-d}(tu)$ | $x_{-c-d}(tu)\,x_{-a-b-2c-2d}(-t^2 u)$ |
| `(082)` | `main.tex:5320` | $[x_{a+b}(u), x_{-a-2b-2c-d}(t)]$ | $x_{-b-2c-d}(tu)$ | $x_{-b-2c-d}(tu)\,x_{-a-3b-4c-2d}(t^2 u)$ |
| `(086)` | `main.tex:5338` | $[x_{a+b+c}(u), x_{-a-b-2c}(t)]$ | $x_{-c}(tu)$ | $x_{-c}(tu)\,x_{a+b}(t u^2)$ |
| `(088)` | `main.tex:5346` | $[x_{a+b+c}(u), x_{-a-2b-2c}(t)]$ | $x_{-b-c}(-tu)$ | $x_{-b-c}(-tu)\,x_a(-t u^2)$ |
| `(094)` | `main.tex:5372` | $[x_{a+b+c+d}(u), x_{-a-b-2c-2d}(t)]$ | $x_{-c-d}(tu)$ | $x_{-c-d}(tu)\,x_{a+b}(t u^2)$ |
| `(096)` | `main.tex:5380` | $[x_{a+b+c+d}(u), x_{-a-2b-2c-2d}(t)]$ | $x_{-b-c-d}(-tu)$ | $x_{-b-c-d}(-tu)\,x_a(-t u^2)$ |
| `(097)` | `main.tex:5384` | $[x_{a+b+c+d}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-b-2c-d}(-2tu)$ | $x_{-b-2c}(-2tu)$ |
| `(099)` | `main.tex:5392` | $[x_{a+b+c+d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-b-2c-2d}(-tu)$ | $x_{-b-2c-d}(-tu)$ |
| `(100)` | `main.tex:5398` | $[x_{a+b+2c}(u), x_{-a-b-2c-d}(t)]$ | $x_{-d}(-tu)$ | $x_{-d}(tu)\,x_{-a-b-2c-2d}(-t^2 u)$ |
| `(101)` | `main.tex:5402` | $[x_{a+b+2c}(u), x_{-a-2b-2c}(t)]$ | $x_{-b}(-tu)$ | $x_{-b}(tu)$ |
| `(102)` | `main.tex:5406` | $[x_{a+b+2c}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-b-c-d}(-tu)$ | $x_{-b-c-d}(-tu)\,x_{-a-3b-4c-2d}(t^2 u)$ |
| `(105)` | `main.tex:5420` | $[x_{a+b+2c+d}(u), x_{-a-b-2c-2d}(t)]$ | $x_{-d}(tu)$ | $x_{-d}(tu)\,x_{a+b+2c}(t u^2)$ |
| `(110)` | `main.tex:5440` | $[x_{a+b+2c+d}(u), x_{-a-2b-4c-2d}(t)]$ | $x_{-b-2c-d}(-tu)$ | $x_{-b-2c-d}(-tu)\,x_a(-t u^2)$ |
| `(112)` | `main.tex:5450` | $[x_{a+b+2c+2d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-b-c}(tu)$ | $x_{-b-c}(tu)\,x_{-a-3b-4c-2d}(t^2 u)$ |
| `(115)` | `main.tex:5464` | $[x_{a+2b+2c}(u), x_{-a-2b-2c-d}(t)]$ | $x_{-d}(tu)$ | $x_{-d}(tu)\,x_{-a-2b-2c-2d}(-t^2 u)$ |
| `(116)` | `main.tex:5468` | $[x_{a+2b+2c}(u), x_{-a-2b-3c-d}(t)]$ | $x_{-c-d}(-tu)$ | $x_{-c-d}(-tu)\,x_{-a-2b-4c-2d}(-t^2 u)$ |
| `(119)` | `main.tex:5482` | $[x_{a+2b+2c+d}(u), x_{-a-2b-2c-2d}(t)]$ | $x_{-d}(tu)$ | $x_{-d}(tu)\,x_{a+2b+2c}(t u^2)$ |
| `(122)` | `main.tex:5494` | $[x_{a+2b+2c+d}(u), x_{-a-3b-4c-2d}(t)]$ | $x_{-b-2c-d}(-tu)$ | $x_{-b-2c-d}(-tu)\,x_{a+b}(-t u^2)$ |
| `(123)` | `main.tex:5498` | $[x_{a+2b+2c+d}(u), x_{-2a-3b-4c-2d}(t)]$ | $x_{-a-b-2c-d}(tu)$ | $x_{-a-b-2c-d}(tu)\,x_b(-t u^2)$ |
| `(124)` | `main.tex:5504` | $[x_{a+2b+2c+2d}(u), x_{-a-2b-3c-2d}(t)]$ | $x_{-c}(tu)$ | $x_{-c}(tu)\,x_{-a-2b-4c-2d}(-t^2 u)$ |
| `(128)` | `main.tex:5522` | $[x_{a+2b+3c+d}(u), x_{-a-2b-4c-2d}(t)]$ | $x_{-c-d}(-tu)$ | $x_{-c-d}(-tu)\,x_{a+2b+2c}(t u^2)$ |
| `(129)` | `main.tex:5526` | $[x_{a+2b+3c+d}(u), x_{-a-3b-4c-2d}(t)]$ | $x_{-b-c-d}(-tu)$ | $x_{-b-c-d}(tu)\,x_{a+b+2c}(-t u^2)$ |
| `(130)` | `main.tex:5530` | $[x_{a+2b+3c+d}(u), x_{-2a-3b-4c-2d}(t)]$ | $x_{-a-b-c-d}(-tu)$ | $x_{-a-b-c-d}(-tu)\,x_{b+2c}(-t u^2)$ |
| `(131)` | `main.tex:5536` | $[x_{a+2b+3c+2d}(u), x_{-a-2b-4c-2d}(t)]$ | $x_{-c}(tu)$ | $x_{-c}(tu)\,x_{a+2b+2c+2d}(t u^2)$ |
| `(132)` | `main.tex:5540` | $[x_{a+2b+3c+2d}(u), x_{-a-3b-4c-2d}(t)]$ | $x_{-b-c}(-tu)$ | $x_{-b-c}(-tu)\,x_{a+b+2c+2d}(-t u^2)$ |
| `(133)` | `main.tex:5544` | $[x_{a+2b+3c+2d}(u), x_{-2a-3b-4c-2d}(t)]$ | $x_{-a-b-c}(tu)$ | $x_{-a-b-c}(tu)\,x_{b+2c+2d}(-t u^2)$ |
