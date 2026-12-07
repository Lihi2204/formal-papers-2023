# Formalization of `arXiv:2308.15758`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brandon Van Over, Bowen Li, Edwin K. P. Chong, and Ali Pezeshki,
*An Improved Greedy Curvature Bound in Finite-Horizon String Optimization with Application to a
Sensor Coverage Problem* (`arXiv:2308.15758`).

All definitions, lemmas, theorems, and the discrete multi-agent sensor coverage application are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms. The empirical simulation plot in Figure 1
(`sensor_bound.pdf`, not included in the source bundle) is a numerical illustration rather than a
mathematical claim; the `60 × 50` rectangular mission space and linear event mass from Section V
are formally verified to satisfy the hypotheses of the performance guarantee.

## Source & Attribution

- **Title**: *An Improved Greedy Curvature Bound in Finite-Horizon String Optimization with Application to a Sensor Coverage Problem*
- **Author(s)**: Brandon Van Over, Bowen Li, Edwin K. P. Chong, Ali Pezeshki
- **Copyright**: Copyright © 2023 Brandon Van Over, Bowen Li, Edwin K. P. Chong, Ali Pezeshki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15758 (`arXiv:2308.15758`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2308_15758` across the four modules below.

- `Papers/arxiv_2308_15758/Defs.lean`: Strings (`List α`), discrete derivatives `discreteDeriv`,
  feasibility `IsFeasible`, string submodularity `IsStringSubmodularOn` (forward monotonicity and
  diminishing returns), optimal and greedy strategies (`IsOptimalString`, `IsGreedyString`),
  Remark 2 feasibility `ComponentFeasibleAlong`, finite-rank string matroids
  `IsFiniteRankStringMatroid`, uniform string matroids `uniformStringMatroid`, telescoping
  identities, Assumption 1–2 consequences, and finite-domain existence theorems.
- `Papers/arxiv_2308_15758/SetMatroid.lean`: Definition 1 (`IsFiniteRankSetMatroid`) and its
  equivalence with Mathlib's canonical `Matroid α` (`M.eRank = K`), set submodularity
  `IsSetSubmodularOn` with bridges from `TauCeti.IsSubmodular` and
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, the permutation map `strPermSet`, induced
  string matroid `stringMatroidOfMatroid`, projection `stringToSet`, string extension
  `stringExtension`, Lemmas 1–2, and the Conforti–Cornuéjols basis-ordering Lemma 3 proved via
  Brualdi basis exchange (`Matroid.IsBase.exists_exchange_equiv` from
  `PaperLib.Combinatorics.Matroid.BasisExchange`).
- `Papers/arxiv_2308_15758/CurvatureBound.lean`: Feasible positive-derivative action sets
  `feasiblePosActions` (and exact equality with `N^i` on set matroids), stagewise factors
  `stageAlpha`, minimum factor `minAlpha`, greedy curvature `greedyCurvature`, upper bounds
  `curvatureUpperBoundS` (`S(G_K, α) : WithTop ℝ`), `singletonUpperBoundR` (`R`),
  `combinedUpperBoundB` (`B`), stagewise coefficients `stageBeta` and `minBeta`, Lemma 4,
  Theorems 1–2 for both set-matroid string matroids and uniform string matroids, and the
  uniform-string-matroid counterexample and sharp with-replacement repair.
- `Papers/arxiv_2308_15758/SensorCoverage.lean`: Discrete multi-agent sensor coverage model on
  planar lattice points `ℤ × ℤ` embedded into `EuclideanSpace ℝ (Fin 2)` (`visibilityRegion`,
  `sensorDetectProb`, `multiSensorDetectProb`, `sensorCoverageObj`), uniform cardinality constraint
  `sensorMatroid` via `Matroid.unifOn` (`PaperLib.Combinatorics.Matroid.Rank`), proofs of
  monotonicity and submodularity, full instantiations of Theorems 1–2, verification of the
  `60 × 50` experiment setup (`rectMissionSpace`, `rectEventMass`), and concrete non-degenerate
  strict-improvement witnesses.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2308_15758`) |
| :--- | :--- |
| Section II.A setup & Remark 1 (`main.tex:113-148`) | `discreteDeriv`, `IsFeasible`, `IsStringSubmodularOn`, `IsOptimalString`, `IsGreedyString` |
| Remark 2 (`main.tex:152-159`) | `ComponentFeasibleAlong`, `componentFeasibleAlong_uniform` |
| Definition 1 & Remark 3 (`main.tex:170-182`) | `IsFiniteRankSetMatroid`, `Matroid.isFiniteRankSetMatroid_of_eRank_eq`, `IsFiniteRankSetMatroid.toMatroid`, `IsSetSubmodularOn` |
| Definition 2 & Remark 4 (`main.tex:186-198`) | `IsFiniteRankStringMatroid`, `IsFiniteRankStringMatroid.length_eq_of_maximal`, `uniformStringMatroid`, `isFiniteRankStringMatroid_uniform` |
| Section II.C (`φ`, `ψ`, Definition 3, Remarks 5–6, `main.tex:201-221`) | `strPermSet`, `stringMatroidOfMatroid`, `stringToSet`, `stringExtension`, `stringExtension_eq_of_perm` |
| Lemma 1 (`main.tex:225-230`) | `isFiniteRankStringMatroid_ofMatroid` |
| Lemma 2 (`main.tex:233-246`) | `isStringSubmodularOn_stringExtension` |
| Assumptions 1–2 consequences (`main.tex:255-263`) | `IsForwardMonotoneOn.discreteDeriv_nonneg`, `IsStringSubmodularOn.discreteDeriv_le_empty`, `IsStringSubmodularOn.discreteDeriv_div_le_one`, `IsStringSubmodularOn.discreteDeriv_le_first_greedy` |
| Section III greedy curvature & Theorem 1 (`main.tex:303-316`) | `greedyCurvature`, `greedyCurvatureBound_eq`, `conforti_cornuejols_bound_setMatroid`, `conforti_cornuejols_bound_uniform` |
| Lemma 3 & Remark 7 (`main.tex:328-333`) | `exists_basis_ordering_of_isBase`, `exists_basis_ordering_greedy` |
| Definition 4 & Remark 8 (`main.tex:338-347`) | `feasiblePosActions`, `feasiblePosActions_stringMatroidOfMatroid`, `stageAlpha`, `minAlpha`, `stageAlpha_nonneg`, `stageAlpha_le_one`, `stageAlpha_zero` |
| Definition 5 (`main.tex:349-356`) | `curvatureSumS`, `curvatureUpperBoundS` |
| Lemma 4 (`main.tex:361-367`) | `eval_le_curvatureUpperBoundS`, `eval_le_curvatureUpperBoundS_setMatroid`, `eval_le_curvatureUpperBoundS_uniform` |
| Definition 6 & `R` bound (`main.tex:371-379`) | `IsTopSingletons`, `singletonUpperBoundR`, `eval_le_singletonUpperBoundR_of_nodup`, `eval_le_singletonUpperBoundR_setMatroid`, `uniformSingletonUpperBoundR` |
| Definition 7 & Remark 9 (`main.tex:383-393`) | `combinedUpperBoundB`, `stageBeta`, `minBeta`, `combinedUpperBoundB_eq_sum_inv_stageBeta`, `setMatroid_topSingleton_pos_of_greedy_deriv_ne_zero`, `eval_le_combinedUpperBoundB_setMatroid`, `combinedUpperBoundB_le_mul_first`, `eval_le_uniformSingletonUpperBoundR`, `eval_le_uniformCombinedUpperBoundB` |
| Theorem 2 (`main.tex:397-419`) | `theorem2_setMatroid`, `theorem2_uniform_nodup`, `theorem2_uniform`, `theorem2_of_componentFeasible_nodup` |
| Section V sensor coverage (`main.tex:461-490`) | `sensorCoverageObj`, `monotone_sensorCoverageObj`, `isSubmodular_sensorCoverageObj`, `isTauCetiSubmodular_sensorCoverageObj`, `sensorMatroid`, `theorem2_sensorCoverage`, `conforti_cornuejols_sensorCoverage`, `rectMissionSpace`, `rectEventMass`, `exists_sensorCoverage_strict_improvement_witness`, `exists_uniform_orderDependent_strict_improvement_witness`, `exists_setMatroid_literal_def7_zero_increment_gap` |

## Upstream Library Reuse

- `Mathlib.Combinatorics.Matroid`: `Matroid`, `IndepMatroid.ofBddAugment`, `Matroid.eRank`,
  `Matroid.RankFinite`, `Matroid.IsBase`, and `Matroid.Indep`.
- `Mathlib.Analysis.InnerProductSpace.PiL2`: `EuclideanSpace ℝ (Fin 2)` for planar lattice
  distances in Section V.
- `PaperLib.Combinatorics.Matroid.BasisExchange`: `Matroid.IsBase.exists_exchange_equiv` (Brualdi
  basis exchange) used to prove Lemma 3 (`exists_basis_ordering_of_isBase`).
- `PaperLib.Combinatorics.Matroid.Rank`: `Matroid.unifOn` used to define the uniform cardinality
  matroid `sensorMatroid` in Section V.
- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
  and `marginalGain` bridged to `IsSetSubmodularOn` and verified for `sensorCoverageObj`.
- `TauCeti.Order.Lattice.Submodular`: `TauCeti.IsSubmodular` bridged to `IsSetSubmodularOn` and
  verified for `sensorCoverageObj`.

## Formalization Notes

### Without-replacement bound `R` on uniform string matroids with repeated actions

In `arXiv:2308.15758` (`main.tex:335-338`, Definition 6 at `main.tex:371-379`, Remark 9 at
`main.tex:391-393`, and Theorem 2 at `main.tex:397-399`), the second upper bound `R` is defined
by choosing `r_1, ..., r_K` without replacement (`r_i ∈ argmax_{a ∈ X \ {r_1, ..., r_{i-1}}} ρ_a(∅)`),
and the subsequent bound `f(O_K) ≤ R`, `f(O_K) ≤ B`, and `f(G_K) / B ≤ f(G_K) / f(O_K)` are stated
for both (1) finite-rank uniform string matroids and (2) string matroids arising from finite-rank
set matroids.

- **Set-matroid string matroids (and Section V sensor coverage):** Every feasible string in
  `𝒜*_K(M)` is duplicate-free (`O.Nodup`), so `f̃(O) ≤ R`, `f̃(O) ≤ B`, and Theorem 2 hold verbatim
  (`Papers.arxiv_2308_15758.eval_le_singletonUpperBoundR_setMatroid`,
  `Papers.arxiv_2308_15758.theorem2_setMatroid`, and
  `Papers.arxiv_2308_15758.theorem2_sensorCoverage`).
- **Uniform string matroids allowing repeated actions:** When `O_K` repeats an action (explicitly
  permitted in uniform string matroids, `main.tex:249` and `main.tex:322`), selecting `r_1, ..., r_K`
  without replacement can strictly underestimate `f(O_K)`. The compiling counterexample
  `Papers.arxiv_2308_15758.exists_uniform_counterexample_R_lt_opt` constructs a rank-2 uniform
  string matroid over `Fin 2` with the strictly positive additive (hence forward-monotone and
  string-submodular, `f([]) = 0`, `α = 1`) objective `f(A) = 10 · #₀(A) + #₁(A)`, where
  `G_2 = O_2 = [0, 0]`, `f(O_2) = 20`, `r = [0, 1]`, and `B = R = 11 < 20 = f(O_2)`, yielding
  `f(G_2) / f(O_2) = 1 < 20 / 11 = f(G_2) / B`.
- **Sharp repairs proved in full:**
  1. The literal without-replacement bound `B` holds on uniform string matroids whenever `O_K` has
     pairwise distinct actions (`Papers.arxiv_2308_15758.theorem2_uniform_nodup`).
  2. Allowing repetition in `R` to match the uniform string matroid domain yields
     `R_unif = K · ρ_{g_1}(∅)` (`Papers.arxiv_2308_15758.uniformSingletonUpperBoundR`) and
     `B_unif = min(S(G_K, α), K · ρ_{g_1}(∅))`
     (`Papers.arxiv_2308_15758.uniformCombinedUpperBoundB`), for which `f(O) ≤ B_unif ≤ K · ρ_{g_1}(∅)`
     (`Papers.arxiv_2308_15758.eval_le_uniformCombinedUpperBoundB`) and Theorem 2 hold unconditionally
     for all uniform string matroids and all string submodular functions
     (`Papers.arxiv_2308_15758.theorem2_uniform`), as does Theorem 1
     (`Papers.arxiv_2308_15758.conforti_cornuejols_bound_uniform`).

### Combined bound `B = min(S(G_K, α), R)` and zero greedy increments

Following the paper's stated construction (`main.tex:338` and `main.tex:381`),
`Papers.arxiv_2308_15758.combinedUpperBoundB` defines `B` directly as `min(S(G_K, α), R)` (equal
to `R` when `α = 0` and `S(G_K, α) = ∞`). This avoids an indeterminate `0 / 0` term in the
piecewise representation `∑ (1 / β_i) ρ_{g_i}(G_{i-1})` of Definition 7 (`main.tex:384-388`) when
`R < S(G_K, α)` and some greedy increment `ρ_{g_i}(G_{i-1})` vanishes (which under Lean's
totalized division would evaluate that summand to `0` rather than `ρ_{r_i}(∅)`, strictly
underestimating `f̃(O)` as witnessed by
`Papers.arxiv_2308_15758.exists_setMatroid_literal_def7_zero_increment_gap`), while agreeing
identically with that sum whenever `R ≥ S(G_K, α)` or all greedy increments are nonzero
(`Papers.arxiv_2308_15758.combinedUpperBoundB_eq_sum_inv_stageBeta`, with
`Papers.arxiv_2308_15758.setMatroid_topSingleton_pos_of_greedy_deriv_ne_zero` guaranteeing
`f̃([r_i]) > 0` whenever `ρ_{g_i}(G_{i-1}) ≠ 0` on a set matroid).
