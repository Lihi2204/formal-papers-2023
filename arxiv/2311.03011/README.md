# Full Grid Lattice Polygons with Maximal Sum of Squares of Edge-Lengths (`arXiv:2311.03011v1`)

This Lean 4 formalization covers `arXiv:2311.03011v1` (`full-grid.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, proving all sound definitions and positive results while formally refuting two compiled claims at `n = 20`: Proposition 2 Part 2 (Section 3.2, `full-grid.tex:331`) and the Main Conjecture (unnumbered, Section 1.3, `full-grid.tex:216-217`) — see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Formalization Notes

Reference source: `full-grid.tex` (`arXiv:2311.03011v1`, submitted 2023-11-06; compiled lines 1–396). All counterexample and disproof theorems below hold strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Strict Upper Bound in the Definition of `U(k)` (Section 3.1, `full-grid.tex:304`, `arXiv:2311.03011v1`)

- **Compiled statement**: The displayed formula for `U(k)` writes
  `U(k) = max_{j ∈ ℕ, 1 ≤ j < k/2} F(j, k)`
  together with the piecewise formula at `j = ⌈k / 3⌉` (`16s^3 + 8s^2 - 6s + 1` for `k = 3s + 1`).
- **Note**: At `k = 4` (`s = 1`), the only integer satisfying `1 ≤ j < 4 / 2` is `j = 1`, which evaluates to `F(4, 1) = 13`, whereas the piecewise formula gives `U(4) = F(4, 2) = 19` (`j = ⌈4/3⌉ = 2 = 4/2`). The intended domain is `1 ≤ j ≤ k / 2`.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2311_03011.gainU_lt_strict_half_counterexample` (`FjordGain.lean`) proves `∀ j : ℕ, 1 ≤ j → (j : ℝ) < 4 / 2 → gainF 4 j = 13 ∧ gainF 4 j < gainU 4`.
  - Adjusted formulation: `Papers.arxiv_2311_03011.ceil_div_three_bounds` and `Papers.arxiv_2311_03011.gainF_le_gainU` (`FjordGain.lean`) establish optimality over `1 ≤ j` and `2 * j ≤ k` for all `k ≥ 2`.

### 2. Optimality Parameters in Proposition 2 (Section 3.2, `full-grid.tex:331`, `arXiv:2311.03011v1`)

- **Compiled statement**: Proposition 2 first states that for `n ≥ 9` and `1 ≤ p, q ≤ n - 3`, the `(p, q)`-fjord construction achieves `s(n; p, q)` (`fjordFormula n p q`), and then claims: *"The maximum is achieved when `p = ⌊(n - 3)/3⌋` and, respectively, `q = ⌊(n - 2)/3⌋`."*
- **Note**: The first claim (that `s(n; p, q)` is achieved, hence `a(n) ≥ s(n; p, q)`) holds for all `n ≥ 5` and `1 ≤ p, q ≤ n - 3`, and the optimality claim holds for `9 ≤ n ≤ 19` (as well as `n = 22, 25, 28`). However, the second claim fails starting at `n = 20`: here `⌊(20 - 3)/3⌋ = 5` and `⌊(20 - 2)/3⌋ = 6`, giving `s(20; 5, 6) = 41884`, whereas `(p, q) = (5, 5)` satisfies `1 ≤ 5 ≤ 17` and achieves `s(20; 5, 5) = 41894`. (More generally, `q` in the `(p, q)`-formula leaves the `1/3` neighborhood slightly below `n/3` asymptotically because the cubic penalty `U(q + 1)` grows as `(16/27) q^3`.)
- **Formalization**:
  - First claim proved for all `n ≥ 5` and standing-hypothesis witness: `Papers.arxiv_2311_03011.isGridPolygon_fjordPolygon` and `Papers.arxiv_2311_03011.fjordFormula_le_seqA` (`FjordPolygons.lean`).
  - Adjusted formulation for `9 ≤ n ≤ 19`: `Papers.arxiv_2311_03011.fjordFormula_le_thirds_of_le_nineteen` (`MainTheorem.lean`).
  - Counterexample and disproof: `Papers.arxiv_2311_03011.fjordFormula_twenty_five_five_gt` (`41884 < 41894`) and `Papers.arxiv_2311_03011.not_fjordFormula_max_at_thirds` (`MainTheorem.lean`).
  - Downstream results not formalized (depend on refuted Proposition 2 Part 2): None (`Papers.arxiv_2311_03011.seqAlpha_le_seqA` relies only on Proposition 2 Part 1).

### 3. Main Conjecture (unnumbered, Section 1.3, `full-grid.tex:216-217`, `arXiv:2311.03011v1`)

- **Compiled statement**: *"For `n ≥ 9`, `a(n) = α(n)`."* (Note that the Main Theorem at `lines 183–205` states only the lower bound `a(n) ≥ α(n)` for `n ≥ 9`, which holds.)
- **Note**: The equality conjecture is false at `n = 20`: the `(5, 5)`-fjord polygon `fjordPolygon 20 5 5` is a valid simple `20^2`-gon on `gridFinset 20` with squared edge-length sum `41894`, whereas `α(20) = s(20; 5, 6) = 41884`. Thus `a(20) ≥ 41894 > 41884 = α(20)`.
- **Formalization**:
  - Main Theorem proved for all `n ≥ 9`: `Papers.arxiv_2311_03011.seqAlpha_le_seqA` (`MainTheorem.lean`).
  - Standing-hypothesis witness, value bounds, and conjecture disproof: `Papers.arxiv_2311_03011.isGridPolygon_fjordPolygon` (`FjordPolygons.lean`), `Papers.arxiv_2311_03011.fortyOneEightNineFour_le_seqA_twenty`, `Papers.arxiv_2311_03011.seqAlpha_twenty_eq`, `Papers.arxiv_2311_03011.not_seqA_eq_seqAlpha_forall`, and `Papers.arxiv_2311_03011.not_seqA_eq_seqAlpha_int` (`MainTheorem.lean`).
  - Downstream results not formalized (depend on refuted Main Conjecture): None.

## Source & Attribution

- **Title**: *Full Grid Lattice Polygons with Maximal Sum of Squares of Edge-Lengths*
- **Author(s)**: Oliver Mantas Ališauskas, Giedrius Alkauskas, Valdas Dičiūnas
- **Copyright**: Copyright © 2023 Oliver Mantas Ališauskas, Giedrius Alkauskas, Valdas Dičiūnas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.03011 (`arXiv:2311.03011v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers `full-grid.tex` (compiled body through line 396; submitted 2023-11-06 as `arXiv:2311.03011v1`) inside `namespace Papers.arxiv_2311_03011`, verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Two compiled claims in `arXiv:2311.03011v1`—Proposition 2 Part 2 (Section 3.2, `full-grid.tex:331`) and the Main Conjecture (unnumbered, Section 1.3, `full-grid.tex:216-217`)—are disproved at `n = 20` (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)), and the strict upper inequality in `U(k)` (Section 3.1, `full-grid.tex:304`) is repaired with a counterexample at `k = 4` (`Papers.arxiv_2311_03011.gainU_lt_strict_half_counterexample` and `Papers.arxiv_2311_03011.gainF_le_gainU`).

Sound definitions and verified positive results formalized here:
- The `θ`-parameterized comb lower bound (`liminf a(n)/n^4 ≥ 8/27`, Section 2.1).
- The diagonal gain optimization (under the repaired `1 ≤ j ≤ k/2` domain), first-approximation sequence `β(n)`, and `a(n) ≥ β(n)` for `n ≥ 2` (Proposition 1, Section 3.1).
- The general `(p, q)`-fjord construction proving `a(n) ≥ s(n; p, q)` for all `n ≥ 5` and `1 ≤ p, q ≤ n - 3` (Proposition 2 Part 1, Section 3.2), the Main Theorem `a(n) ≥ α(n)` for all `n ≥ 9`, and the adjusted formulation of Proposition 2 Part 2 for `9 ≤ n ≤ 19` (`Papers.arxiv_2311_03011.fjordFormula_le_thirds_of_le_nineteen`).
- An explicit proper simple `θ = 1/2` family proving `liminf a_0(n)/n^4 ≥ 1/4` (Section 4), plus `limsup a(n)/n^4 ≤ 2/3` (Section 4.1), exact values `a(2) = a_0(2) = 4`, and explicit lower-bound witnesses for `a(3) ≥ 10`, `a(4) ≥ 36`, `a(5) ≥ 98`, `a(6) ≥ 232`, `a_0(4) ≥ 20`, and `a_0(6) ≥ 142`. (Exhaustive computer upper-optimality claims for `3 ≤ n ≤ 6` and non-existence results `a_0(3) = a_0(5) = 0` cited from Chow–Gafni–Gafni 2021 in Tables 1–3 lie outside the constructive witness bounds; the passing remark at `full-grid.tex:180` that proper `n^2`-gons exist only for `n = 4` and `n ≥ 6` overlooks `n = 2`, which admits the unit square `Papers.arxiv_2311_03011.isProperGridPolygon_squarePolygon2` giving `a_0(2) = 4` as in Table 3.)

---

## Refuted Key Results

- **Proposition 2 Part 2** (Section 3.2, `full-grid.tex:331`, `arXiv:2311.03011v1`): The claim that `s(n; p, q)` is maximized over `1 ≤ p, q ≤ n - 3` at `p = ⌊(n - 3)/3⌋` and `q = ⌊(n - 2)/3⌋` for all `n ≥ 9` is refuted under standard Lean axioms by `Papers.arxiv_2311_03011.not_fjordFormula_max_at_thirds` (using the `n = 20` counterexample `Papers.arxiv_2311_03011.fjordFormula_twenty_five_five_gt`, `s(20; 5, 6) = 41884 < 41894 = s(20; 5, 5)`, with standing hypotheses inhabited by `Papers.arxiv_2311_03011.isGridPolygon_fjordPolygon`; amended for `9 ≤ n ≤ 19` in `Papers.arxiv_2311_03011.fjordFormula_le_thirds_of_le_nineteen`). See [Formalization Notes](#formalization-notes).
  - Downstream results not formalized (depend on refuted Proposition 2 Part 2): `None` (the Main Theorem `Papers.arxiv_2311_03011.seqAlpha_le_seqA` depends only on Proposition 2 Part 1).
- **Main Conjecture** (unnumbered, Section 1.3, `full-grid.tex:216-217`, `arXiv:2311.03011v1`): The claim that `a(n) = α(n)` for all `n ≥ 9` is refuted under standard Lean axioms by `Papers.arxiv_2311_03011.not_seqA_eq_seqAlpha_forall` and `Papers.arxiv_2311_03011.not_seqA_eq_seqAlpha_int` (via the valid `(5, 5)`-fjord `20^2`-gon `Papers.arxiv_2311_03011.isGridPolygon_fjordPolygon`, giving `41894 ≤ a(20)` in `Papers.arxiv_2311_03011.fortyOneEightNineFour_le_seqA_twenty` whereas `α(20) = 41884` in `Papers.arxiv_2311_03011.seqAlpha_twenty_eq`). See [Formalization Notes](#formalization-notes).
  - Downstream results not formalized (depend on refuted Main Conjecture): `None`.

---

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2311_03011/Defs.lean) | Core definitions (`gridSet`, `gridFinset`, `IsGridPolygon`, `IsProperGridPolygon`, `sqEdgeSum`, `seqA`, `seqA0`) on `Polygon` / `Polygon.IsSimple` / `EuclideanSpace ℝ (Fin 2)` and primitive-lattice simplicity/properness criteria (`isSimple_gridPolygon_of_primitive`, `isProperGridPolygon_of_primitive`). |
| [`UpperBound.lean`](Papers/arxiv_2311_03011/UpperBound.lean) | Rearrangement upper bound (`3 * sqEdgeSum L ≤ 2 * n^2 * (n^2 - 1)`) via `TauCeti.sum_mul_incSort_decSort_le` and `limsup (seqA n : ℝ) / n^4 ≤ 2/3` (Section 4.1). |
| [`LatticeCycles.lean`](Papers/arxiv_2311_03011/LatticeCycles.lean) | List-cycle infrastructure (`listToCycle`, `cycleEdges`, `cycleTriples`, `cycleSqSum`) and linear half-space separation criteria (`not_latticeSegmentsCross_of_linear_le`, `chainEdges_noncrossing_of_linear_mono`). |
| [`CombLowerBound.lean`](Papers/arxiv_2311_03011/CombLowerBound.lean) | Comb polygon construction `combPolygon n m`, exact Eq. (2) sum `combFormula`, optimization of `θ(1 - θ)^2` at `θ₀ = 1/3`, `liminf (seqA n : ℝ) / n^4 ≥ 8/27`, and `O(n^2)` asymptotic expansion (Section 2.1). |
| [`ProperLowerBoundHalf.lean`](Papers/arxiv_2311_03011/ProperLowerBoundHalf.lean) | Proper `θ = 1/2` comb `properHalfVertices n` (`n ≥ 12`), length `n * n`, and interior strip non-crossing and squared-length lower bound (Section 4). |
| [`ProperLowerBoundBoundary.lean`](Papers/arxiv_2311_03011/ProperLowerBoundBoundary.lean) | Periodic boundary chains, full-grid coverage, and `Nodup` for `properHalfVertices n`. |
| [`ProperLowerBoundChains.lean`](Papers/arxiv_2311_03011/ProperLowerBoundChains.lean) | Translation-invariant finite corner templates (`decide`-verified), boundary primitivity, and nonzero cross-product triples. |
| [`ProperLowerBoundEdges.lean`](Papers/arxiv_2311_03011/ProperLowerBoundEdges.lean) | Overlap decompositions and affine box separation proving non-crossing across all boundary edges of `properHalfVertices n`. |
| [`ProperLowerBound.lean`](Papers/arxiv_2311_03011/ProperLowerBound.lean) | Full properness proof (`isProperGridPolygon_properHalfPolygon`), squared-sum lower bound (`properHalf_sqSum_ge`), and `liminf (seqA0 n : ℝ) / n^4 ≥ 1/4` (Section 4). |
| [`FjordGain.lean`](Papers/arxiv_2311_03011/FjordGain.lean) | Gain function `gainF`, derivative `hasDerivAt_gainFReal`, discrete maximization `gainF_le_gainU`, `k = 4` strict-bound counterexample, `seqBeta`, recurrence `seqBeta_rec`, and `fjordFormula` (Sections 3.1–3.2). |
| [`FjordDiagonals.lean`](Papers/arxiv_2311_03011/FjordDiagonals.lean) | Diagonal lattice lists `diagPts`, effective parameters `fjordKEff` / `fjordJ`, and diagonal zigzag chain invariants for the general fjord polygon. |
| [`FjordChains.lean`](Papers/arxiv_2311_03011/FjordChains.lean) | Top-right, right-fjord, and bottom-fjord chains and length/sum invariants. |
| [`FjordPolygons.lean`](Papers/arxiv_2311_03011/FjordPolygons.lean) | General `(p, q)`-fjord polygon `fjordPolygon n p q` (`n ≥ 5`, `1 ≤ p, q ≤ n - 3`), `isGridPolygon_fjordPolygon`, exact sum `cycleSqSum_fjordVertices`, and `fjordFormula_le_seqA` (Proposition 2 Part 1). |
| [`SmallWitnesses.lean`](Papers/arxiv_2311_03011/SmallWitnesses.lean) | Exact `n = 2` values (`seqA 2 = 4`, `seqA0 2 = 4`), explicit `n = 3, 4` simple and `n = 4, 6` proper witnesses, and Proposition 1 (`seqBeta_le_seqA` for all `n ≥ 2`). |
| [`MainTheorem.lean`](Papers/arxiv_2311_03011/MainTheorem.lean) | Piecewise mod-9 sequence `seqAlpha`, Main Theorem (`seqAlpha_le_seqA` for `n ≥ 9`), sharp `9 ≤ n ≤ 19` repair and `n = 20` counterexample for Proposition 2 Part 2, and `n = 20` disproof of the Main Conjecture. |
