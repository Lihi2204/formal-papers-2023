# Properties of $k$-Descending Trees (`arXiv:2302.05470v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer strictly to the compiled source `main.tex` (`arXiv:2302.05470v1`).

### 1. `def:row-lengths` (`main.tex:281`): `max` vs. `min` in `depth(n)`

- **Source statement**: `def:row-lengths` defines `g_0 = n`, `g_{i+1} = \lfloor g_i / k \rfloor`, and writes `\text{depth}(n) = \max(i : g_i = 0)`.
- **Note**: Because `\lfloor 0 / k \rfloor = 0`, once `g_i = 0`, we have `g_j = 0` for every `j ≥ i`. Hence `{i ∈ ℕ : g_i = 0}` is cofinal (unbounded above) for every `k > 1` and `n ∈ ℕ`, so `\max(i : g_i = 0)` does not exist. The intended depth (matching graph distance from `0` and all subsequent results) is `\min(i : g_i = 0)`.
- **Counterexample (`Asymptotics.lean`)**: `errata_row_lengths_max_unbounded` proves `¬ BddAbove {i : ℕ | iterParent k i n = 0}` for every `k > 1` and `n : ℕ`.
- **Amended formalization (`Asymptotics.lean`)**: `depth` is defined via `Nat.find` (`\min(i : g_i = 0)`), and `depth_eq_dist` proves `depth k n = (treeGraph k).dist 0 n`.

### 2. `thm:grand` (`main.tex:411`) & `def:cci-graph` (`main.tex:383-385`): Boundary Conditions on `(a, b)`, `x`, and `cciCeilRange`

- **Source statement**: `thm:grand` states that for `a, b ∈ ℤ` with `a ≥ 1` and `1 - a ≤ b ≤ a - 1`, letting `k = (a + \sqrt{a^2 + 4b}) / 2`, when `b ≥ 0` there are always `b` distinct lines in the ceil-range of the child-count indicator graph, and when `b < 0` there are always `|b|` distinct lines in the floor-range. Meanwhile `def:child-count-ind` defines the ceil-range as `{0} ∪ (1 - {k}, 1)` (`ceilRange`), whereas `def:cci-graph` writes `(1 - {k}, 1]` (`cciCeilRange`).
- **Discrepancies**:
  1. **Cases yielding `k = 1`**: `(a, b) = (1, 0)` and `(2, -1)` satisfy `a ≥ 1` and `1 - a ≤ b ≤ a - 1`, yet `k = 1`, outside the `k > 1` standing assumption of `def:k-tree`.
  2. **Lower-bound integer case `b = 1 - a` (`a ≥ 3`)**: For `(a, b) = (3, -2)`, `k = 2 > 1` is an integer, so `f_1(x) = f_2(x) = {x}` across `[0, 1)`; at `x = 0`, `0` lines lie in `floorRange 2 = (0, 1]`, and across `[0, 1)` the two branches coincide, giving at most `1 ≠ 2` distinct lines. (Contrast `thm:recurrence`, which uses strict `1 - a < b < 1 + a`.)
  3. **Zero case `b = 0` (`a ≥ 2`)**: For `(a, b) = (2, 0)`, `k = 2` and `f_1(x) = f_2(x) = 0`. Under `ceilRange 2 = {0}`, both branches lie in `ceilRange 2` (count `2 ≠ 0`, not distinct), whereas under `cciCeilRange 2 = (1, 1]` the count is `0`.
  4. **Threshold `x = 1 - {k}` when `b > 0`**: For `(a, b) = (2, 1)` at `x = 1 - {k} ∈ [0, 1)`, `x ∉ cciCeilRange k`, the active child `i = 2` hits `f_2(x) = 1 - {k} ∈ floorRange k`, and `0 ≠ 1` active lines lie in `ceilRange k`.
  5. **Half-open `cciCeilRange` at zero hits**: For `(a, b) = (5, 3)` at `x = 2 - 1 / {k} ∈ [0, 1)`, `f_2(x) = 0`, which lies in `ceilRange k = {0} ∪ (1 - {k}, 1)` (giving `3` lines) but not in `cciCeilRange k = (1 - {k}, 1]` (leaving `2 ≠ 3` lines).
- **Counterexamples (`Grandparent.lean`)**: `errata_grand_k_eq_one`, `errata_grand_boundary_int_neg`, `errata_grand_boundary_zero`, `errata_grand_boundary_threshold`, and `errata_grand_cciCeilRange_zero`.
- **Amended formalization (`Grandparent.lean`)**:
  - `grandparent_pos` establishes `b` distinct active indices in `ceilRange k` for all `a ≥ 1`, `0 < b < 1 + a` (including `b = a`, matching `thm:recurrence`), and `x ∈ [0, 1) \ {1 - {k}}`, with node-level corollary `grandparent_pos_node` for all `n ≥ 1`.
  - `grandparent_neg` establishes `|b|` distinct active indices in `floorRange k` for all `a ≥ 1`, `1 - a < b < 0`, and `x ∈ [0, 1)`, with node-level corollary `grandparent_neg_node` for all `n ≥ 1`.

### 3. Proof of `cor:exact-rho` (`main.tex:466, 468`): Intermediate Display Lines

- **Source text**: The statement of `cor:exact-rho` (`main.tex:437-438`) is accurate as written. However, its proof prints:
  1. (`main.tex:466`): `r_d = ((k_1 - 1)^{d+1} - (k_2 - 1)^{d+1}) / \sqrt{a^2 + 4b}` for `b < 0`, instead of `((k_1 - 1) k_1^d - (k_2 - 1) k_2^d) / \sqrt{a^2 + 4b}`.
  2. (`main.tex:468`): `\rho(k) = k_1 / \sqrt{a^2 + 4b}` for `b ≥ 0`, whereas `b = 0` gives `k_1 / \sqrt{a^2} = 1 ≠ (a - 1) / a`.
- **Counterexamples (`Recurrence.lean`)**: `errata_exact_rho_proof_neg_formula` (for `a = 3, b = -1, d = 1`, the printed formula gives `1` while `r_1 = 2`) and `errata_exact_rho_proof_b_zero` (for `a = 2, b = 0`, `k_1 / \sqrt{a^2 + 4b} = 1 ≠ 1 / 2 = \rho(2)`).
- **Amended formalization (`Recurrence.lean`)**: `rowLength_quadRoot_neg` proves the exact closed form for `b < 0`, and `rho_quadRoot` proves the full statement of `cor:exact-rho` cleanly across `b > 0`, `b < 0`, and `b = 0`.

## Source & Attribution

- **Title**: *Properties of k-Descending Trees*
- **Author(s)**: Agniv Sarkar, Eric Severson
- **Copyright**: Copyright © 2023 Agniv Sarkar, Eric Severson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05470 (`arXiv:2302.05470v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, lemmas, theorems, and corollaries of `arXiv:2302.05470v1` (`main.tex`), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

All results are stated on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph.IsTree`, `SimpleGraph.IsRootedKaryTree`, `SimpleGraph.IsTree.children`, `Quiver.Arborescence`, `Finset.Ico`, `Asymptotics.IsEquivalent`, `LinearRecurrence`, `Real.goldenRatio`, `Nat.fib`) inside `namespace Papers.arxiv_2302_05470`. See `## Formalization Notes` for three compiled-source formalization notes (concerning `def:row-lengths`, boundary conditions of `thm:grand`, and intermediate display lines in the proof of `cor:exact-rho`), each accompanied by compiling counterexamples and amended statements.

## Module Overview

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2302_05470/Defs.lean) | `def:k-ary-tree`, `def:rhythm`, `def:rhythm-tree`, `def:k-tree`, `def:child-count`, `rem:smallest-child`, `rem:average-children`, `def:child-count-ind`, `lem:child-count`, `def:k-asc-tree` | `IsCompleteKAryTree`, `isKAryTree_treeGraph`, `isCompleteKAryTree_sector_one`, `Rhythm`, `parent`, `treeGraph`, `isTree_treeGraph`, `arborescence_treeVertex`, `children`, `childCount`, `smallest_child`, `average_childCount_tendsto`, `childCount_eq_floor_or_ceil`, `isRhythmicTree_of_rat`, `ascParent`, `ascParent_eq_self_iff` |
| [Asymptotics.lean](Papers/arxiv_2302_05470/Asymptotics.lean) | `def:row-lengths`, `def:rho`, `thm:rho_exists`, `cor:rho_bounds`, Table 1 (`fig:f_i-example`) | `iterParent`, `errata_row_lengths_max_unbounded`, `depth`, `depth_eq_dist`, `iterLeftmost`, `rowNodes`, `rowLength`, `josephusConst`, `rho`, `tendsto_rowLength_div_pow`, `rowLength_isEquivalent`, `rho_bounds`, `iterLeftmost_goldenRatio_values` |
| [Grandparent.lean](Papers/arxiv_2302_05470/Grandparent.lean) | `def:cci-graph`, `lem:a-b`, `thm:grand` | `quadRoot`, `quadConj`, `quadRoot_irrational`, `activeChildCount`, `activeChildIndices`, `quadCciFun`, `ithChild`, `child_countIndicator_eq`, `grandparent_pos`, `grandparent_pos_node`, `grandparent_neg`, `grandparent_neg_node`, `errata_grand_*` |
| [Recurrence.lean](Papers/arxiv_2302_05470/Recurrence.lean) | `thm:recurrence`, `cor:exact-rho`, Golden-ratio/Fibonacci & ascending checks | `treeRecurrence`, `rowLength_recurrence`, `rowLength_isSolution_treeRecurrence`, `rowLength_quadRoot_pos`, `rowLength_quadRoot_neg`, `rowLength_quadRoot_zero`, `rho_quadRoot`, `errata_exact_rho_proof_*`, `rowLength_goldenRatio_eq_fib`, `rho_goldenRatio`, `ascParent_two_goldenRatio` |

## Statement-to-Declaration Index

- **`def:k-ary-tree`**: `SimpleGraph.IsRootedKaryTree`, `IsCompleteKAryTree`, `isKAryTree_treeGraph`, `isCompleteKAryTree_sector_one` (`Defs.lean`)
- **`def:rhythm`, `def:rhythm-tree`**: `Rhythm`, `Rhythm.growthRate`, `rhythmicStart`, `rhythmicChildren`, `isRhythmicTree_of_rat` (`Defs.lean`)
- **`def:k-tree`**: `parent`, `treeGraph`, `isTree_treeGraph`, `TreeVertex`, `arborescence_treeVertex` (`Defs.lean`)
- **`def:child-count`**: `children`, `mem_children_iff`, `childCount`, `childCount_eq_ceil_sub_ceil` (`Defs.lean`)
- **`rem:smallest-child`**: `smallest_child` (`Defs.lean`, generalized to all `n : ℕ`)
- **`rem:average-children`**: `average_childCount_tendsto` (`Defs.lean`)
- **`def:child-count-ind`, `lem:child-count`**: `countIndicator`, `floorRange`, `ceilRange`, `childCount_eq_floor_or_ceil` (`Defs.lean`)
- **`def:row-lengths`**: `iterParent`, `errata_row_lengths_max_unbounded`, `depth`, `depth_eq_dist`, `rowNodes`, `rowLength`, `rowLength_eq_ncard` (`Asymptotics.lean`)
- **`def:rho`, `thm:rho_exists`**: `josephusConst`, `iterLeftmost_isEquivalent`, `rho`, `tendsto_rowLength_div_pow`, `rowLength_isEquivalent` (`Asymptotics.lean`)
- **`cor:rho_bounds`**: `rho_bounds` (`Asymptotics.lean`)
- **`def:cci-graph`**: `cciCeilRange` (`Defs.lean`), `activeChildCount`, `activeChildIndices`, `quadCciFun` (`Grandparent.lean`)
- **`lem:a-b`**: `ithChild`, `child_countIndicator_eq`, `ithChild_countIndicator_eq` (`Grandparent.lean`)
- **`thm:grand`**: `grandparent_pos`, `grandparent_pos_node`, `grandparent_neg`, `grandparent_neg_node`, `errata_grand_*` (`Grandparent.lean`)
- **`thm:recurrence`**: `treeRecurrence`, `rowLength_recurrence`, `rowLength_isSolution_treeRecurrence` (`Recurrence.lean`)
- **`cor:exact-rho`**: `rowLength_quadRoot_pos`, `rowLength_quadRoot_neg`, `rowLength_quadRoot_zero`, `rho_quadRoot`, `rho_quadRoot_pos`, `rho_quadRoot_neg`, `rho_quadRoot_zero`, `rowLength_goldenRatio_eq_fib`, `rho_goldenRatio` (`Recurrence.lean`)
- **`def:k-asc-tree`**: `ascParent`, `ascParent_one`, `ascParent_eq_self_iff` (`Defs.lean`), `ascParent_two_goldenRatio`, `ascParent_three_goldenRatio` (`Recurrence.lean`)
