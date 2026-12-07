# Formalization of *Outerplanar Turán number of a cycle* (`arXiv:2310.00557v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled text of `outerplanarck.tex`
(`arXiv:2310.00557v1`, submitted 2023-09-30). Every discrepancy is backed by a compiling
genuine-carrier counterexample in `Papers.arxiv_2310_00557.ExtremalGraphs` under all standing
hypotheses of the paper, together with the amended statement proved in
`Papers.arxiv_2310_00557.CycleTuran`.

### 1. Sign discrepancy in the introductory Fang–Zhai formula (`\label{t0}`, line 75)

- **Compiled location**: `outerplanarck.tex`, lines 74–76.
- **Printed formula**: For `n ≥ k`, with `λ = ⌊(kn - 2k - 1) / (k^2 - 2k - 1)⌋ + 1`, lines 75–76
  print:
  - `2n - λ - 2⌊λ / k⌋ - 3` if `k ∣ λ`,
  - `2n - λ - 2⌊λ / k⌋ - 2` otherwise.
- **Note**: The `2⌊λ / k⌋` term carries a minus sign instead of a plus sign (`+ 2⌊λ / k⌋`).
  Each `k`-th step subtracts `k - 2` edges rather than `k + 2` edges from `2n - 3`, matching
  `λ - 2⌊λ / k⌋` rather than `λ + 2⌊λ / k⌋`. The printed minus sign also conflicts with line 90
  (*"It turns out that Theorem `\ref{t2}` agrees with Theorem `\ref{t0}`"*).
- **Compiling genuine-carrier counterexamples** (`Papers/arxiv_2310_00557/ExtremalGraphs.lean`):
  - `printedFangZhaiFormulaInt` models the literal printed display expression.
  - `counterexample_printed_theorem_one_div_branch` (`k ∣ λ` branch at `n = 4, k = 3`):
    `λ = 3`, `3 ∣ λ`, and `printedFangZhaiFormulaInt 4 3 = 0`, whereas `cycleGraph 4` is a
    `4`-vertex `C_3`-free outerplanar graph with `4` edges (`outerplanarTuranNumber 4 (cycleGraph 3) = 4 ≠ 0`).
  - `counterexample_printed_theorem_one_nondiv_branch` (`¬ (k ∣ λ)` branch at `n = 10, k = 4`):
    `λ = 5`, `4 ∤ λ`, and `printedFangZhaiFormulaInt 10 4 = 11`, whereas `extremalSeqGraph 4 1` is a
    `10`-vertex `C_4`-free outerplanar graph with `15` edges
    (`outerplanarTuranNumber 10 (cycleGraph 4) = 15 ≠ 11`).
- **Formalization**: `Papers.arxiv_2310_00557.FangZhaiFormula.fangZhaiFormula` /
  `fangZhaiFormulaInt`, together with
  `Papers.arxiv_2310_00557.CycleTuran.outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula` and
  `outerplanarTuranNumber_cycleGraph_eq_floor_formula_int`, prove the exact equality for all
  `2 ≤ n` and `3 ≤ k` with `+ 2⌊λ / k⌋`, matching the sharpness family in
  `sharp_modEq_agrees_with_fangZhaiFormulaInt`.

### 2. Index shift in the Section 4 sequence formulas (`outerplanarck.tex`, lines 434–435)

- **Compiled location**: `outerplanarck.tex`, lines 432–436 and
  Figure 4 (`\label{f4}`, lines 357–430).
- **Printed formulas**: Starting from `G_0` with `k - 1` vertices and `2k - 5` edges and
  constructing `G_{m + 1}` from `G_m` by merging `H` (`k^2 - 2k + 1` vertices, `2k^2 - 5k + 1`
  edges along a `2`-vertex boundary edge), lines 434–435 print:
  - `|V_m| = k - 1 + (m + 1)(k^2 - 2k - 1)`,
  - `|E_m| = (2k - 5)(k + 1 + mk)`.
- **Note**: Under the `0`-based indexing used in line 432 and Figure 4 (`G_0` has `4`
  vertices and `5` edges at `k = 5`, `G_1` has `18` vertices and `30` edges, `G_2` has `32`
  vertices and `55` edges), the formulas printed on lines 434–435 give the vertex and edge counts of
  `G_{m + 1}` rather than `G_m`; the `m`-th graph `G_m` has `|V_m| = (k - 1) + m(k^2 - 2k - 1)`
  and `|E_m| = (2k - 5)(1 + mk)`. Line 436 (`|E_m| = (2k - 5)(k|V_m| - k - 1)/(k^2 - 2k - 1)`)
  holds for every member of the sequence.
- **Compiling genuine-carrier counterexample** (`Papers/arxiv_2310_00557/ExtremalGraphs.lean`):
  - `counterexample_section4_index_shift_zero` proves that at `k = 5`, `m = 0`, `extremalSeqGraph 5 0`
    has `4` vertices and `5` edges rather than `18` and `30` (matching the `m + 1` expressions
    verified in `extremalSeqGraph_succ_counts` and Figure 4 counts verified in `figure_four_counts`).

## Source & Attribution

- **Title**: *Outerplanar Tur\'an number of a cycle*
- **Author(s)**: Ervin Győri, Guilherme Zeus Dantas e Moura, Runtian Zhou
- **Copyright**: Copyright © 2023 Ervin Győri, Guilherme Zeus Dantas e Moura, Runtian Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.00557 (`arXiv:2310.00557v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, the four-case strong-induction
proof of the upper bound, the inductive sharpness construction, and the exact piecewise Fang–Zhai
formula from `outerplanarck.tex` (`arXiv:2310.00557v1`, submitted
2023-09-30), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and all declarations placed inside `namespace Papers.arxiv_2310_00557`.

Two compiled-source formula notes are documented in `## Formalization Notes` along with compiling
genuine-carrier counterexamples and repaired formalizations:

1. The introductory display formula (`\label{t0}`, line 75 of `outerplanarck.tex`) prints
   `- 2 ⌊λ / k⌋` in place of `+ 2 ⌊λ / k⌋`; `CycleTuran` proves the amended identity with
   `+ 2 ⌊λ / k⌋`, which agrees with the infinite sharpness family.
2. The Section 4 vertex and edge formulas (lines 434–435 of `outerplanarck.tex`) print the counts
   of `G_{m + 1}` in place of `G_m` under the stated `0`-based indexing (`G_0` on `k - 1`
   vertices); `ExtremalGraphs` verifies both the `0`-indexed `G_m` counts and the `m + 1` counts.

Additionally, the sharpness equality (`\label{t2}`, line 87 of `outerplanarck.tex`) is stated under
the paper's standing finite-graph vertex-count hypothesis `2 ≤ n` (from `\label{t1}`), ensuring
`outerplanarTuranNumber n (cycleGraph k)` evaluates on non-degenerate outerplanar graphs with `n ≥ 2`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2310_00557.Defs` | `outerFace`, `IsOuterplanarDrawing`, `outerplanarTuranNumber`, `cycleGraph` containment equivalence, extremal graph attainment |
| `Papers.arxiv_2310_00557.OuterplanarEquiv` | Topological equivalence `isOuterplanar_iff_exists_isOuterplanarDrawing` between `SimpleGraph.IsOuterplanar`, `HasNoncrossingEdges`, and `IsOuterplanarDrawing` |
| `Papers.arxiv_2310_00557.InnerFacesEuler` | `InnerFace`, `innerFaceSet`, `innerFaceEdges`, `faceSize`, `IsOuterFaceEdge`, inner-face Euler formula, outerplanar edge bound `\|E\| + 3 ≤ 2\|V\|` |
| `Papers.arxiv_2310_00557.FaceBoundary` | Facial boundary walk extraction and two-side edge incidence along simple cycles |
| `Papers.arxiv_2310_00557.FaceEnclosure` | Jordan enclosure `innerFaceSet_subset_jordanInside_of_cycle` for innerfaces bounded by simple cycles |
| `Papers.arxiv_2310_00557.InnerFaceCycle` | Bounding simple cycle `exists_bounding_cycle_of_innerFace` of length `faceSize f ≥ 3` around any innerface |
| `Papers.arxiv_2310_00557.PeripheralLobes` | Peripheral lobe decomposition `innerFace_peripheral_decomposition`, cycle localization, `2`-connectivity preservation, `weakDual`, and `isAcyclic_weakDual` |
| `Papers.arxiv_2310_00557.EdgeMaximal` | `IsBiconnected`, non-`2`-connected cut decomposition, `IsEdgeMaximalOuterplanar`, three-way characterization `edgeMaximal_characterization`, and paths/cycles of all lengths |
| `Papers.arxiv_2310_00557.TriangularBlocks` | `IsTriangularBlock`, `IsTrivialTriangularBlock`, unique edge partition, lobe containment, `IsTerminalTriangularBlock`, `blockFaceGraph`, and `exists_innerFace_terminalTriangularBlocks` |
| `Papers.arxiv_2310_00557.TerminalLobes` | Outerface-edge preservation on lobes (`isOuterFaceEdge_induce_innerFaceLobe`) and full-lobe equality for terminal triangular blocks (`verts_eq_innerFaceLobe_of_isTerminalTriangularBlock`) |
| `Papers.arxiv_2310_00557.CaseTwoContraction` | Contraction decomposition `exists_contraction_decomposition_of_four_plus_face` around a `(4+)`-innerface with at most one non-terminal lobe |
| `Papers.arxiv_2310_00557.FangZhaiFormula` | Piecewise `fangZhaiFormula` / `fangZhaiFormulaInt`, deficiency complementarity, periodicity, congruence divisibility, and subadditivity inequalities |
| `Papers.arxiv_2310_00557.FanChains` | Fan triangulations `fanGraph`, cycle splitting, end-to-end fan chains `fanChainAux`, and outer-edge closing `addOuterEdge` |
| `Papers.arxiv_2310_00557.EdgeGluing` | Boundary-edge gluing `edgeGlue` preserving non-crossing outerplanarity and `C_k`-freeness |
| `Papers.arxiv_2310_00557.ExtremalGraphs` | `baseExtremalGraph`, `extremalGadget`, `extremalSeqGraph`, Figure 4 (`k = 5`) counts, general lower bound, and genuine-carrier formalization notes witnesses |
| `Papers.arxiv_2310_00557.CycleTuran` | Four-case upper-bound proof, linear-fractional bound (`ℕ`, `ℚ`, `ℝ`, `ℤ`), infinite sharpness family, repaired exact Fang–Zhai theorem, and non-vacuity checks |

## Main Declarations (`Papers.arxiv_2310_00557`)

- **Linear-fractional upper bound**:
  `outerplanarTuranNumber_cycleGraph_le_nat`, `outerplanarTuranNumber_cycleGraph_le_rat`,
  `outerplanarTuranNumber_cycleGraph_le_real`, `outerplanarTuranNumber_cycleGraph_le_int`,
  `outerplanarTuranNumber_cycleGraph_le_int_mul`.
- **Infinite sharpness family**:
  `outerplanarTuranNumber_cycleGraph_eq_of_modEq_nat`,
  `outerplanarTuranNumber_cycleGraph_eq_of_modEq_rat`,
  `outerplanarTuranNumber_cycleGraph_eq_of_modEq_real`,
  `outerplanarTuranNumber_cycleGraph_eq_of_modEq_int`.
- **Repaired exact piecewise formula and line-90 agreement**:
  `outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula`,
  `outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormulaInt`,
  `outerplanarTuranNumber_cycleGraph_eq_floor_formula_int`,
  `sharp_modEq_agrees_with_fangZhaiFormulaInt`.
- **Section 3 case decompositions and structural characterizations**:
  `case_one_large_innerface`, `case_two_four_plus_innerface`, `case_three_not_biconnected`,
  `case_four_triangulated_biconnected`, `edgeMaximal_characterization`, `isAcyclic_weakDual`,
  `exists_innerFace_terminalTriangularBlocks`, `exists_contraction_decomposition_of_four_plus_face`.
- **Verification commands**:
  `lake build`,
  `lake exe axioms --module Papers.arxiv_2310_00557`,
  `lake exe runLinter --no-build`.
