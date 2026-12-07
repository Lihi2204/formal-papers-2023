# Universal Entire Curves in Projective Spaces with Slow Growth (`arXiv:2304.04929`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of all definitions, intermediate lemmas, constructions, and main theorems of Zhangchi Chen, Dinh Tuan Huynh, and Song-Yan Xie, *Universal Entire Curves in Projective Spaces with Slow Growth*.

## Source & Attribution

- **Title**: *Universal Entire Curves in Projective Spaces with Slow Growth*
- **Author(s)**: Zhangchi Chen, Dinh Tuan Huynh, Song-Yan Xie
- **Copyright**: Copyright © 2023 Zhangchi Chen, Dinh Tuan Huynh, Song-Yan Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04929 (`arXiv:2304.04929v2`, submitted 2023-04-10, updated 2023-07-15); DOI: https://doi.org/10.1007/s12220-023-01368-w; J Geom Anal 33, 308 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This formalization covers all definitions, intermediate lemmas (Lemmas 2.1 and 3.1–3.5), constructions, and main theorems (Theorems 1.2 and 1.3, answering Dinh–Sibony's Question 1.1) with zero `sorry`s.

All formalized results use canonical shared carriers for complex projective space (`TauCeti.ComplexProjectiveSpace n`), the Fubini–Study metric (`TauCeti.ComplexProjectiveSpace.fubiniStudyDist`), entire holomorphic curves and reduced Weierstrass representations (`ValueDistribution.EntireCurve`, `ValueDistribution.ReducedRepresentation`), the Shimizu–Ahlfors characteristic (`ValueDistribution.shimizuAhlforsChar`), and the Coordinate Hyperplane First Main Theorem (`ValueDistribution.shimizuAhlforsChar_eq_coordHyperplaneProximity_add_counting_sub`).

## Main Results

- **Theorem 1.3** (`Papers.arxiv_2304_04929.exists_isUniversalCurve_hypercyclic_slowGrowth`): For every dimension `n : ℕ` (strictly generalizing `n ≥ 1`), every admissible positive continuous function `φ : (0, ∞) → (0, ∞)` diverging to `+∞`, and every countable set of angles `E : Set ℝ` (strictly generalizing `E ⊆ [0, 2π)`), there exists a universal entire curve `h : ℂ → ℂℙⁿ` satisfying `shimizuAhlforsChar h r ≤ φ r * Real.log r` for all `r ≥ 1` that is simultaneously hypercyclic for every translation operator `T_a` with `a ≠ 0` of the form `a = r * exp (θ * I)` (`r > 0`, `θ ∈ E`).
- **Theorem 1.2** (`Papers.arxiv_2304_04929.exists_isUniversalCurve_shimizuAhlforsChar_le`): Optimal answer to Dinh–Sibony's Question 1.1: for every `n : ℕ` (generalizing `n ≥ 1`) and admissible growth rate `φ`, there exists a universal entire curve `h : ℂ → ℂℙⁿ` satisfying `shimizuAhlforsChar h r ≤ φ r * Real.log r` for all `r ≥ 1`.
- **Concrete joint witness** (`Papers.arxiv_2304_04929.exists_isUniversalCurve_hypercyclic_slowGrowth_example`): Instantiates Theorem 1.3 jointly on `n = 2`, `φ r = r + 1`, and `E = {0, 1} ⊆ [0, 2π)`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2304_04929`)

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2304_04929/Defs.lean) | `IsUniversalCurve`, `IsHypercyclicTranslation`, `IsAdmissibleGrowthRate`, `monotoneMinorant` | Sec. 1, Sec. 3 (lines 46–92, 179–180) |
| [Separation.lean](Papers/arxiv_2304_04929/Separation.lean) | `IsModelDecayBound`, `modelRadius`, `IsWellSeparatedCenters`, `patchedCoord`, `patchedError`, Lemma 3.1 estimates, origin-disc bound | Sec. 3.2–3.3 (lines 244–279, 439–457) |
| [RungeApprox.lean](Papers/arxiv_2304_04929/RungeApprox.lean) | `isGaussianRat`, `IsGaussianRatPoly`, `IsDominantDegreeTuple`, `IsRationalCurveTuple`, Lemma 2.1 (`runge_approx`, `runge_gaussianRat_approx`), `filledHull_biUnion_closedBall_eq_self`, `multiDisc_runge_gaussianRat_approx` | Sec. 2.2, 3.1 (lines 150–195) |
| [Universality.lean](Papers/arxiv_2304_04929/Universality.lean) | `analyticOnNhd_patchedError_closedBall`, `polyModelTuple`, `modelTupleEnum`, `modelAngleEnum`, `patchedCurve`, Lemma 3.2 (`isUniversalCurve_patchedCurve`), `isHypercyclicTranslation_patchedCurve` | Sec. 3.1–3.2, 3.4 (lines 182–335, 498–500) |
| [GrowthEstimate.lean](Papers/arxiv_2304_04929/GrowthEstimate.lean) | `modelPoleCount`, pole localization, `IsGrowthSeparated`, Lemma 3.3 (`shimizuAhlforsChar_patchedCurve_le_of_growth`), `smallDiscEps`, Lemma 3.4 (`shimizuAhlforsChar_le_of_bound_on_closedBall`), Lemma 3.5 (`shimizuAhlforsChar_patchedCurve_le_small`) | Sec. 3.3 (lines 337–463) |
| [MainTheorems.lean](Papers/arxiv_2304_04929/MainTheorems.lean) | Recursive centers satisfying Eq. (13), Theorem 1.3 (`exists_isUniversalCurve_hypercyclic_slowGrowth`), Theorem 1.2 (`exists_isUniversalCurve_shimizuAhlforsChar_le`), `isAdmissibleGrowthRate_add_one`, `exists_isUniversalCurve_hypercyclic_slowGrowth_example` | Sec. 1 & 3.4 (lines 79–101, 465–500) |

### Reusable Library Prerequisites (`PaperLib.Analysis.Nevanlinna.*`)

- `PaperLib.Analysis.Nevanlinna.ProjectiveCurve`: entire projective curves `EntireCurve n`, compact-open convergence criteria, reduced Weierstrass representations (`ReducedRepresentation`), and canonical meromorphic lifts (`ofMeromorphicTuple`).
- `PaperLib.Analysis.Nevanlinna.ShimizuAhlfors`: pullback Fubini–Study area density, `shimizuAhlforsArea`, `shimizuAhlforsChar`, Cauchy-derivative growth bounds, and the Green-potential representation `shimizuAhlforsChar_eq_circleAverage_sub`.
- `PaperLib.Analysis.Nevanlinna.HyperplaneFirstMain`: `coordHyperplaneZeroMult`, `coordHyperplaneCounting`, `coordHyperplaneIntCounting`, `coordHyperplaneProximity`, and the Coordinate Hyperplane First Main Theorem `shimizuAhlforsChar_eq_coordHyperplaneProximity_add_counting_sub`.

## Mathematical Conventions & Notes

- **Indexing**: Sequence indices `k : ℕ` are `0`-indexed (`k = 0, 1, 2, ...`), corresponding to the paper's `1`-indexed `k_paper = k + 1 ≥ 1`. Consequently `modelRadius δ C k = δ k + 2 ^ (k + 1) * C k`, the punctured error bound is `(1 / 2 : ℝ) ^ k`, and `a_k ∈ ((k + 1)! · ℤ₊) · e^{i ρ_k}`.
- **Directional angles**: Nonzero translations with argument in `E ⊆ [0, 2π)` are expressed directly as `a = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)` for `θ ∈ E` and `r > 0`, matching Section 3.4 (`a ∈ ℝ₊ · e^{iθ}`).
- **Lemma 3.5 interval**: In the source text (`universal-mero.tex`, line 442), Lemma 3.5 prints `[1, R_1 - |a_1|)`, a sign-reversed typography of `[1, |a_1| - R_1)` from lines 403 and 457–463. Since `R_1 < |a_1| - 1` makes `[1, R_1 - |a_1|)` empty, `shimizuAhlforsChar_patchedCurve_le_small` establishes the bound over the full intended interval `Set.Ico 1 (‖a 0‖ - modelRadius δ C 0)`, strictly generalizing the printed statement.

## Formalization Notes

None.
