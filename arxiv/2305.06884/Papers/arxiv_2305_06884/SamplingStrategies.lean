module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_06884.AuditSetup

import Mathlib.Tactic.FinCases

/-!
# Weighted Sampling Strategies without Replacement: Oracle, `prop-M`, and `prop-MS`

This module formalizes the single-step sampling distributions, importance-weighted observations,
variance decomposition of the expected quadratic growth rate, oracle sampling optimality,
proportional-to-value (`prop-M`) minimax support range, and side-information-weighted (`prop-MS`)
sampling analysis from Section 3 and Appendix B.1 of `arXiv:2305.06884v1`:

- **Single-step sampling distributions on remaining indices `𝒩_n` and importance-weighted
  observations**: probability distributions `IsRemainingDist S q` supported on the remaining index
  set `S : Finset (Fin N)`, importance-weighted observations `stepObs π f q i = f(i) π(i) / q(i)`,
  remaining true misstated fraction `stepTrueMean S π f = ∑ i ∈ S, π(i) f(i)`, unbiasedness
  `stepExpectedObs_eq_stepTrueMean`, observation variance `stepVarObs`, second-moment decomposition
  `stepVarObs_eq_secondMoment_sub_sq`, and expected quadratic growth surrogate
  `stepExpectedQuadBound`.
- **Variance decomposition and oracle sampling strategy `q_n*`**: exact variance decomposition
  `stepExpectedQuadBound_eq_sub_var` and `stepExpectedQuadBound_eq_sub_var_raw`, the zero-variance
  oracle distribution `oracleDist S π f i ∝ π(i) f(i)` on `S`, variance minimization
  `stepVarObs_oracleDist_le`, and expected quadratic growth maximization `prop_oracle_strategy`.
- **Uniform and `prop-M` sampling without side information**: uniform sampling
  `uniformRemainingDist S`, monetary-weight-proportional sampling
  `propMDist S π i = π(i) / ∑ j ∈ S, π(j)`, bounded observation support
  `stepObs_propMDist_mem_Icc`, and minimax optimality of `propMDist` for the worst-case importance
  weight `max_{i ∈ S} π(i) / q(i)` (`minimax_support_propMDist`).
- **`prop-MS` sampling with accurate side information**: side-information-proportional sampling
  `propMSDist S π side i = (π(i) S(i)) / ∑ j ∈ S, π(j) S(j)`, multiplicative side-information
  accuracy `IsAccurateSideInfo f side a` (`S(i) / f(i) ∈ [1 - a, 1 + a]` for `a ∈ [0, 1)`), sharp
  probability, observation, second-moment, and variance bounds comparing `propMSDist` against
  `oracleDist`, the repaired additive expected-growth lower bound
  `corollary_accurate_side_info_repaired`, the exact necessary and sufficient condition for the
  multiplicative factor `(1 / (1 + a))^2` (`corollary_accurate_side_info_mul_iff`), and a concrete
  2-transaction audit counterexample `counterexample_corollary_accurate_side_info` refuting the
  unguarded multiplicative inequality as printed in the source paper.

## Main declarations

- `Papers.arxiv_2305_06884.IsRemainingDist`, `Papers.arxiv_2305_06884.stepObs`,
  `Papers.arxiv_2305_06884.stepTrueMean`, `Papers.arxiv_2305_06884.stepExpectedObs`,
  `stepExpectedObs_eq_stepTrueMean`, `stepVarObs`,
  `Papers.arxiv_2305_06884.stepVarObs_eq_secondMoment_sub_sq`,
  `stepExpectedQuadBound`: single-step sampling distributions, importance-weighted
  observations, expectation, variance, and expected quadratic growth bound.
- `Papers.arxiv_2305_06884.stepExpectedQuadBound_eq_sub_var_raw`,
  `stepExpectedQuadBound_eq_sub_var`, `oracleDist`,
  `isRemainingDist_oracleDist`, `stepObs_oracleDist_eq`,
  `stepVarObs_oracleDist_eq_zero`, `stepVarObs_oracleDist_le`,
  `Papers.arxiv_2305_06884.stepExpectedQuadBound_oracleDist_eq`,
  `prop_oracle_strategy`: variance decomposition and oracle sampling optimality.
- `Papers.arxiv_2305_06884.uniformRemainingDist`, `Papers.arxiv_2305_06884.propMDist`,
  `isRemainingDist_propMDist`, `stepObs_propMDist_eq`,
  `stepObs_propMDist_mem_Icc`, `minimax_support_propMDist`:
  uniform and `prop-M` sampling strategies and minimax support range optimality.
- `Papers.arxiv_2305_06884.propMSDist`, `Papers.arxiv_2305_06884.IsAccurateSideInfo`,
  `Papers.arxiv_2305_06884.sum_propMS_bounds`, `Papers.arxiv_2305_06884.propMS_prob_bounds`,
  `propMS_stepObs_bounds`, `propMS_secondMoment_le`,
  `Papers.arxiv_2305_06884.corollary_accurate_side_info_repaired`,
  `Papers.arxiv_2305_06884.corollary_accurate_side_info_mul_iff`,
  `Papers.arxiv_2305_06884.counterexampleAuditPop2`,
  `counterexample_corollary_accurate_side_info`: `prop-MS` sampling analysis,
  repaired lower bound, multiplicative equivalence, and counterexample.

## Source correspondence

From `tex/main_arxiv.tex` and
`tex/appendix.tex`:

- `\label{def:sampling-strategy}` and `\label{eq:max-bound}` (Section 2, lines 219–229 and
  Section 3, lines 316–323): `IsRemainingDist`, `stepObs`, `stepTrueMean`, `stepExpectedObs`,
  `stepExpectedObs_eq_stepTrueMean`, `stepVarObs`, `stepVarObs_eq_secondMoment_sub_sq`,
  `stepExpectedQuadBound`.
- `\label{theorem:oracle-strategy}` and `\label{sec:oracle-proof}` (Section 3, lines 324–332 and
  Appendix B.1, lines 54–67): `stepExpectedQuadBound_eq_sub_var_raw`,
  `stepExpectedQuadBound_eq_sub_var`, `oracleDist`, `isRemainingDist_oracleDist`,
  `stepObs_oracleDist_eq`, `stepVarObs_oracleDist_eq_zero`, `stepVarObs_oracleDist_le`,
  `stepExpectedQuadBound_oracleDist_eq`, `prop_oracle_strategy` (including the `- lam ^ 2` factor
  carried from line 62 onto `stepVarObs S π f q` in line 63).
- `\propM` (Section 2, line 224 and Section 3, lines 333–339): `uniformRemainingDist`,
  `isRemainingDist_uniformRemainingDist`, `propMDist`, `isRemainingDist_propMDist`,
  `stepObs_propMDist_eq`, `stepObs_propMDist_mem_Icc`, `minimax_support_propMDist`.
- `\propMS`, and
  `\label{eq:accurate-side-info-assumption}` (Section 3, lines 340–355): `propMSDist`,
  `isRemainingDist_propMSDist`, `IsAccurateSideInfo`, `isAccurateSideInfo_iff_div_mem_Icc`,
  `sum_propMS_bounds`, `propMS_prob_bounds`, `propMS_stepObs_bounds`, `propMS_secondMoment_le`,
  `corollary_accurate_side_info_repaired`, `corollary_accurate_side_info_mul_iff`,
  `counterexampleAuditPop2`, `counterexample_corollary_accurate_side_info`.

## Formalization Notes

- In Section 3 (`\label{corollary:accurate-side-info}`, lines 347–354), the paper claims that under
  `S(i) / f(i) ∈ [1 - a, 1 + a]` (`a ∈ [0, 1)`), the `prop-MS` strategy satisfies the multiplicative
  bound `\expect_{I_t \sim q_t}[B_t(\lambda_t, m)] \geq
  \expect_{I_t \sim q_t^*}[B_t(\lambda_t, m)] (1 / (1 + a))^2`. Because
  `\expect_{I_t \sim q_t}[B_t(\lambda, m)] = \expect_{I_t \sim q_t^*}[B_t(\lambda, m)] -
  \lambda^2 \mathbb{V}_{I_t \sim q_t}[Z_t]` where `\mathbb{V}_{I_t \sim q_t}[Z_t] \leq
  (2 a / (1 - a)) \mu_t(m^*)^2` depends on `\mu_t(m^*)` while
  `\expect_{I_t \sim q_t^*}[B_t(\lambda, m)] = \lambda (m^* - m) - \lambda^2 (m^* - m)^2` vanishes
  as `m \to m^*`, the multiplicative inequality fails whenever `m` is sufficiently close to `m^*`
  and `\mathbb{V}_{I_t \sim q_t}[Z_t] > 0`. We formalize the sharp additive lower bound in
  `corollary_accurate_side_info_repaired`, the exact variance threshold for the multiplicative bound
  in `corollary_accurate_side_info_mul_iff`, and a concrete `N = 2` counterexample in
  `counterexample_corollary_accurate_side_info`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Single-step sampling distributions, importance-weighted observations, and variance -/

/-- A vector `q : Fin N → ℝ` is a probability distribution supported on the remaining index set
`S : Finset (Fin N)` (`q ∈ Δ^S`) if `q` is entrywise nonnegative, vanishes outside `S`, and sums
to `1` over `S`. -/
def IsRemainingDist {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (∀ i ∉ S, q i = 0) ∧ ∑ i ∈ S, q i = 1

/-- Definitional equality for `IsRemainingDist`. -/
lemma isRemainingDist_def {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℝ) :
    IsRemainingDist S q = ((∀ i, 0 ≤ q i) ∧ (∀ i ∉ S, q i = 0) ∧ ∑ i ∈ S, q i = 1) :=
  rfl

@[simp, grind =]
lemma isRemainingDist_iff {N : ℕ} (S : Finset (Fin N)) (q : Fin N → ℝ) :
    IsRemainingDist S q ↔ (∀ i, 0 ≤ q i) ∧ (∀ i ∉ S, q i = 0) ∧ ∑ i ∈ S, q i = 1 :=
  Iff.rfl

/-- Every coordinate of a remaining-set sampling distribution `q` is nonnegative. -/
theorem IsRemainingDist.nonneg {N : ℕ} {S : Finset (Fin N)} {q : Fin N → ℝ}
    (hq : IsRemainingDist S q) (i : Fin N) :
    0 ≤ q i :=
  hq.1 i

/-- A remaining-set sampling distribution `q` assigns probability `0` to every index `i ∉ S`. -/
theorem IsRemainingDist.eq_zero_of_notMem {N : ℕ} {S : Finset (Fin N)} {q : Fin N → ℝ}
    (hq : IsRemainingDist S q) {i : Fin N} (hi : i ∉ S) :
    q i = 0 :=
  hq.2.1 i hi

/-- The probabilities of a remaining-set sampling distribution `q` sum to `1` over `S`. -/
theorem IsRemainingDist.sum_eq_one {N : ℕ} {S : Finset (Fin N)} {q : Fin N → ℝ}
    (hq : IsRemainingDist S q) :
    ∑ i ∈ S, q i = 1 :=
  hq.2.2

/-- Every coordinate of a remaining-set sampling distribution `q` is at most `1`. -/
theorem IsRemainingDist.le_one {N : ℕ} {S : Finset (Fin N)} {q : Fin N → ℝ}
    (hq : IsRemainingDist S q) (i : Fin N) :
    q i ≤ 1 := by
  by_cases hi : i ∈ S
  · calc q i ≤ ∑ j ∈ S, q j := Finset.single_le_sum (fun j _ ↦ hq.nonneg j) hi
      _ = 1 := hq.sum_eq_one
  · rw [hq.eq_zero_of_notMem hi]
    exact zero_le_one

/-- The importance-weighted single-step observation `Z_n(i) = f(i) * (π(i) / q(i))` when index `i`
is sampled under distribution `q`. -/
def stepObs {N : ℕ} (π f q : Fin N → ℝ) (i : Fin N) : ℝ :=
  f i * (π i / q i)

/-- Definitional equality for `stepObs`. -/
@[grind =]
lemma stepObs_def {N : ℕ} (π f q : Fin N → ℝ) (i : Fin N) :
    stepObs π f q i = f i * (π i / q i) :=
  rfl

/-- When `π i`, `f i`, and `q i` are nonnegative, `stepObs π f q i` is nonnegative. -/
theorem stepObs_nonneg {N : ℕ} {π f q : Fin N → ℝ} {i : Fin N}
    (hπ : 0 ≤ π i) (hf : 0 ≤ f i) (hq : 0 ≤ q i) :
    0 ≤ stepObs π f q i := by
  rw [stepObs_def]
  exact mul_nonneg hf (div_nonneg hπ hq)

/-- Whenever `π i * f i ≠ 0 → q i ≠ 0`, weighting `stepObs π f q i` by `q i` recovers
`π i * f i`. -/
theorem mul_stepObs_eq {N : ℕ} {π f q : Fin N → ℝ} {i : Fin N}
    (hq : π i * f i ≠ 0 → q i ≠ 0) :
    q i * stepObs π f q i = π i * f i := by
  by_cases h0 : π i * f i = 0
  · rcases mul_eq_zero.mp h0 with hπ | hf
    · simp [stepObs_def, hπ]
    · simp [stepObs_def, hf]
  · have hqi : q i ≠ 0 := hq h0
    rw [stepObs_def]
    field_simp [hqi]

/-- The remaining true misstated monetary fraction `μ_n(m*) = ∑ i ∈ S, π(i) f(i)` across the
unqueried indices `S : Finset (Fin N)`. -/
def stepTrueMean {N : ℕ} (S : Finset (Fin N)) (π f : Fin N → ℝ) : ℝ :=
  ∑ i ∈ S, π i * f i

/-- Definitional equality for `stepTrueMean`. -/
@[grind =]
lemma stepTrueMean_def {N : ℕ} (S : Finset (Fin N)) (π f : Fin N → ℝ) :
    stepTrueMean S π f = ∑ i ∈ S, π i * f i :=
  rfl

@[simp, grind =]
lemma stepTrueMean_empty {N : ℕ} (π f : Fin N → ℝ) :
    stepTrueMean ∅ π f = 0 := by
  simp [stepTrueMean_def]

@[simp, grind =]
lemma stepTrueMean_univ {N : ℕ} (π f : Fin N → ℝ) :
    stepTrueMean Finset.univ π f = trueMisstatedFrac π f := by
  rw [stepTrueMean_def, trueMisstatedFrac_def]

/-- When `π` and `f` are nonnegative on `S`, `stepTrueMean S π f` is nonnegative. -/
theorem stepTrueMean_nonneg {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ}
    (hπ : ∀ i ∈ S, 0 ≤ π i) (hf : ∀ i ∈ S, 0 ≤ f i) :
    0 ≤ stepTrueMean S π f :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hπ i hi) (hf i hi)

/-- The single-step expectation `E_{I_n ~ q}[Z_n] = ∑ i ∈ S, q(i) Z_n(i)` of the
importance-weighted observation `stepObs π f q` under `q` on `S`. -/
def stepExpectedObs {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ) : ℝ :=
  ∑ i ∈ S, q i * stepObs π f q i

/-- Definitional equality for `stepExpectedObs`. -/
@[grind =]
lemma stepExpectedObs_def {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ) :
    stepExpectedObs S π f q = ∑ i ∈ S, q i * stepObs π f q i :=
  rfl

@[simp, grind =]
lemma stepExpectedObs_empty {N : ℕ} (π f q : Fin N → ℝ) :
    stepExpectedObs ∅ π f q = 0 := by
  simp [stepExpectedObs_def]

/-- **Unbiasedness of the importance-weighted observation**: if `q i ≠ 0` for every `i ∈ S` with
`π i * f i ≠ 0`, then `stepExpectedObs S π f q = stepTrueMean S π f`. -/
theorem stepExpectedObs_eq_stepTrueMean {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hsupp : ∀ i ∈ S, π i * f i ≠ 0 → q i ≠ 0) :
    stepExpectedObs S π f q = stepTrueMean S π f := by
  rw [stepExpectedObs_def, stepTrueMean_def]
  exact Finset.sum_congr rfl fun i hi ↦ mul_stepObs_eq (hsupp i hi)

/-- The single-step variance `V_{I_n ~ q}[Z_n] = ∑ i ∈ S, q(i) (Z_n(i) - μ_n(m*)) ^ 2` of the
importance-weighted observation `stepObs π f q` under `q` on `S`. -/
def stepVarObs {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ) : ℝ :=
  ∑ i ∈ S, q i * (stepObs π f q i - stepTrueMean S π f) ^ 2

/-- Definitional equality for `stepVarObs`. -/
@[grind =]
lemma stepVarObs_def {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ) :
    stepVarObs S π f q = ∑ i ∈ S, q i * (stepObs π f q i - stepTrueMean S π f) ^ 2 :=
  rfl

@[simp, grind =]
lemma stepVarObs_empty {N : ℕ} (π f q : Fin N → ℝ) :
    stepVarObs ∅ π f q = 0 := by
  simp [stepVarObs_def]

/-- When `q` is nonnegative on `S`, the single-step observation variance `stepVarObs S π f q` is
nonnegative. -/
theorem stepVarObs_nonneg {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hq : ∀ i ∈ S, 0 ≤ q i) :
    0 ≤ stepVarObs S π f q :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hq i hi) (sq_nonneg _)

/-- **Second-moment decomposition of `stepVarObs`**: for a probability distribution `q` on `S`
covering the support of `π * f`,
`stepVarObs S π f q = (∑ i ∈ S, q i * (stepObs π f q i) ^ 2) - (stepTrueMean S π f) ^ 2`. -/
theorem stepVarObs_eq_secondMoment_sub_sq {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hq : IsRemainingDist S q) (hsupp : ∀ i ∈ S, π i * f i ≠ 0 → q i ≠ 0) :
    stepVarObs S π f q = (∑ i ∈ S, q i * (stepObs π f q i) ^ 2) - (stepTrueMean S π f) ^ 2 := by
  let μ : ℝ := stepTrueMean S π f
  have hexp : ∑ i ∈ S, q i * stepObs π f q i = μ := by
    rw [← stepExpectedObs_def, stepExpectedObs_eq_stepTrueMean hsupp]
  have hsum : ∑ i ∈ S, q i * (stepObs π f q i - μ) ^ 2 =
      (∑ i ∈ S, q i * (stepObs π f q i) ^ 2) -
        2 * μ * (∑ i ∈ S, q i * stepObs π f q i) + (∑ i ∈ S, q i) * μ ^ 2 := by
    have hpt (i : Fin N) :
        q i * (stepObs π f q i - μ) ^ 2 =
          q i * (stepObs π f q i) ^ 2 - (2 * μ * (q i * stepObs π f q i) - q i * μ ^ 2) := by
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [stepVarObs_def]
  change (∑ i ∈ S, q i * (stepObs π f q i - μ) ^ 2) =
    (∑ i ∈ S, q i * (stepObs π f q i) ^ 2) - μ ^ 2
  rw [hsum, hexp, hq.sum_eq_one]
  ring

/-- The expected one-step quadratic growth bound
`E_{I_n ~ q}[B_n(λ, m)] = ∑ i ∈ S, q(i) B_n(Z_n(i) - μ_n(m), λ)` under sampling distribution `q`
on `S`. -/
def stepExpectedQuadBound {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ) (μ_m lam : ℝ) : ℝ :=
  ∑ i ∈ S, q i * quadGrowthBound (stepObs π f q i - μ_m) lam

/-- Definitional equality for `stepExpectedQuadBound`. -/
@[grind =]
lemma stepExpectedQuadBound_def {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ) (μ_m lam : ℝ) :
    stepExpectedQuadBound S π f q μ_m lam =
      ∑ i ∈ S, q i * quadGrowthBound (stepObs π f q i - μ_m) lam :=
  rfl

@[simp, grind =]
lemma stepExpectedQuadBound_empty {N : ℕ} (π f q : Fin N → ℝ) (μ_m lam : ℝ) :
    stepExpectedQuadBound ∅ π f q μ_m lam = 0 := by
  simp [stepExpectedQuadBound_def]

@[simp, grind =]
lemma stepExpectedQuadBound_zero_right {N : ℕ} (S : Finset (Fin N)) (π f q : Fin N → ℝ)
    (μ_m : ℝ) :
    stepExpectedQuadBound S π f q μ_m 0 = 0 := by
  simp_rw [stepExpectedQuadBound_def, quadGrowthBound_zero_right, mul_zero,
    Finset.sum_const_zero]

/-! ### 2. Variance decomposition and the oracle sampling strategy -/

/-- **Variance decomposition of the expected quadratic growth bound (raw form)**: for any remaining
sampling distribution `q` on `S` covering the support of `π * f`,
`stepExpectedQuadBound S π f q μ_m lam = lam * (stepTrueMean S π f - μ_m) -
lam ^ 2 * (stepTrueMean S π f - μ_m) ^ 2 - lam ^ 2 * stepVarObs S π f q`. -/
theorem stepExpectedQuadBound_eq_sub_var_raw {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hq : IsRemainingDist S q) (hsupp : ∀ i ∈ S, π i * f i ≠ 0 → q i ≠ 0) (μ_m lam : ℝ) :
    stepExpectedQuadBound S π f q μ_m lam =
      lam * (stepTrueMean S π f - μ_m) - lam ^ 2 * (stepTrueMean S π f - μ_m) ^ 2 -
        lam ^ 2 * stepVarObs S π f q := by
  let μ : ℝ := stepTrueMean S π f
  have hexp : ∑ i ∈ S, q i * stepObs π f q i = μ := by
    rw [← stepExpectedObs_def, stepExpectedObs_eq_stepTrueMean hsupp]
  have hpt (i : Fin N) :
      q i * quadGrowthBound (stepObs π f q i - μ_m) lam =
        lam * ((q i * stepObs π f q i) - q i * μ_m) -
          lam ^ 2 * (q i * (stepObs π f q i - μ) ^ 2 +
            (2 * (μ - μ_m) * ((q i * stepObs π f q i) - q i * μ) +
              q i * (μ - μ_m) ^ 2)) := by
    rw [quadGrowthBound_def]
    ring
  rw [stepExpectedQuadBound_def]
  change (∑ i ∈ S, q i * quadGrowthBound (stepObs π f q i - μ_m) lam) =
    lam * (μ - μ_m) - lam ^ 2 * (μ - μ_m) ^ 2 - lam ^ 2 * stepVarObs S π f q
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hexp, hq.sum_eq_one, ← stepVarObs_def]
  ring

/-- **Variance decomposition of the expected quadratic growth bound**: when
`stepTrueMean S π f - μ_m = m_star - m` (as holds for `μ_n(m) = m - ∑_{j < n} π(I_j) f(I_j)`),
`stepExpectedQuadBound S π f q μ_m lam = lam * (m_star - m) - lam ^ 2 * (m_star - m) ^ 2 -
lam ^ 2 * stepVarObs S π f q`. -/
theorem stepExpectedQuadBound_eq_sub_var {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hq : IsRemainingDist S q) (hsupp : ∀ i ∈ S, π i * f i ≠ 0 → q i ≠ 0)
    {μ_m m_star m : ℝ} (hμ : stepTrueMean S π f - μ_m = m_star - m) (lam : ℝ) :
    stepExpectedQuadBound S π f q μ_m lam =
      lam * (m_star - m) - lam ^ 2 * (m_star - m) ^ 2 - lam ^ 2 * stepVarObs S π f q := by
  rw [stepExpectedQuadBound_eq_sub_var_raw hq hsupp, hμ]

/-- The oracle sampling distribution `q_n*(i) = π(i) f(i) / μ_n(m*)` on the remaining index set
`S`, vanishing outside `S`. -/
def oracleDist {N : ℕ} (S : Finset (Fin N)) (π f : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ S then (π i * f i) / stepTrueMean S π f else 0

/-- Definitional equality for `oracleDist`. -/
@[grind =]
lemma oracleDist_def {N : ℕ} (S : Finset (Fin N)) (π f : Fin N → ℝ) (i : Fin N) :
    oracleDist S π f i = if i ∈ S then (π i * f i) / stepTrueMean S π f else 0 :=
  rfl

@[simp, grind =]
lemma oracleDist_of_mem {N : ℕ} {S : Finset (Fin N)} (π f : Fin N → ℝ) {i : Fin N} (hi : i ∈ S) :
    oracleDist S π f i = (π i * f i) / stepTrueMean S π f := by
  simp [oracleDist_def, hi]

@[simp, grind =]
lemma oracleDist_of_notMem {N : ℕ} {S : Finset (Fin N)} (π f : Fin N → ℝ) {i : Fin N}
    (hi : i ∉ S) :
    oracleDist S π f i = 0 := by
  simp [oracleDist_def, hi]

/-- When `π i * f i ≥ 0` on `S` and `0 < stepTrueMean S π f`, `oracleDist S π f` is a valid
probability distribution on `S`. -/
theorem isRemainingDist_oracleDist {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ}
    (hnonneg : ∀ i ∈ S, 0 ≤ π i * f i) (hpos : 0 < stepTrueMean S π f) :
    IsRemainingDist S (oracleDist S π f) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ oracleDist_of_notMem π f hi, ?_⟩
  · by_cases hi : i ∈ S
    · rw [oracleDist_of_mem π f hi]
      exact div_nonneg (hnonneg i hi) hpos.le
    · rw [oracleDist_of_notMem π f hi]
  · calc ∑ i ∈ S, oracleDist S π f i
        = ∑ i ∈ S, (π i * f i) / stepTrueMean S π f :=
          Finset.sum_congr rfl fun i hi ↦ oracleDist_of_mem π f hi
      _ = (∑ i ∈ S, π i * f i) / stepTrueMean S π f := (Finset.sum_div _ _ _).symm
      _ = 1 := by
          rw [← stepTrueMean_def]
          exact div_self hpos.ne'

/-- When `stepTrueMean S π f ≠ 0`, `oracleDist S π f` is nonzero on every `i ∈ S` where
`π i * f i ≠ 0`. -/
theorem oracleDist_ne_zero_of_mul_ne_zero {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ}
    (hμ : stepTrueMean S π f ≠ 0) {i : Fin N} (hi : i ∈ S) (hπf : π i * f i ≠ 0) :
    oracleDist S π f i ≠ 0 := by
  rw [oracleDist_of_mem π f hi]
  exact div_ne_zero hπf hμ

/-- Under `oracleDist S π f`, every index `i ∈ S` with `π i * f i ≠ 0` has deterministic
importance-weighted observation `stepObs π f (oracleDist S π f) i = stepTrueMean S π f`. -/
theorem stepObs_oracleDist_eq {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ S) (hπf : π i * f i ≠ 0) (hμ : stepTrueMean S π f ≠ 0) :
    stepObs π f (oracleDist S π f) i = stepTrueMean S π f := by
  have hπ : π i ≠ 0 := left_ne_zero_of_mul hπf
  have hf : f i ≠ 0 := right_ne_zero_of_mul hπf
  rw [stepObs_def, oracleDist_of_mem π f hi]
  field_simp [hπ, hf, hμ]

/-- When `0 < stepTrueMean S π f`, the oracle sampling distribution `oracleDist S π f` achieves
zero single-step observation variance: `stepVarObs S π f (oracleDist S π f) = 0`. -/
theorem stepVarObs_oracleDist_eq_zero {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ}
    (hμ : 0 < stepTrueMean S π f) :
    stepVarObs S π f (oracleDist S π f) = 0 := by
  rw [stepVarObs_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases hπf : π i * f i = 0
  · simp [oracleDist_of_mem π f hi, hπf]
  · rw [stepObs_oracleDist_eq hi hπf hμ.ne', sub_self, sq, mul_zero, mul_zero]

/-- **Variance minimization by the oracle strategy**: when `0 < stepTrueMean S π f`, the oracle
distribution `oracleDist S π f` minimizes `stepVarObs S π f` over all nonnegative weight vectors
`q` on `S`. -/
theorem stepVarObs_oracleDist_le {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hμ : 0 < stepTrueMean S π f) (hq : ∀ i ∈ S, 0 ≤ q i) :
    stepVarObs S π f (oracleDist S π f) ≤ stepVarObs S π f q := by
  rw [stepVarObs_oracleDist_eq_zero hμ]
  exact stepVarObs_nonneg hq

/-- Under `oracleDist S π f`, the expected one-step quadratic growth bound evaluates to
`lam * (stepTrueMean S π f - μ_m) - lam ^ 2 * (stepTrueMean S π f - μ_m) ^ 2`. -/
theorem stepExpectedQuadBound_oracleDist_eq {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ}
    (hnonneg : ∀ i ∈ S, 0 ≤ π i * f i) (hpos : 0 < stepTrueMean S π f) (μ_m lam : ℝ) :
    stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam =
      lam * (stepTrueMean S π f - μ_m) - lam ^ 2 * (stepTrueMean S π f - μ_m) ^ 2 := by
  rw [stepExpectedQuadBound_eq_sub_var_raw (isRemainingDist_oracleDist hnonneg hpos)
    (fun i hi ↦ oracleDist_ne_zero_of_mul_ne_zero hpos.ne' hi),
    stepVarObs_oracleDist_eq_zero hpos, mul_zero, sub_zero]

/-- **Optimality of the oracle sampling strategy**: for any sampling distribution `q` on `S`
covering the support of `π * f` and any `μ_m, lam : ℝ`, `oracleDist S π f` maximizes the expected
one-step quadratic growth bound `stepExpectedQuadBound`. -/
theorem prop_oracle_strategy {N : ℕ} {S : Finset (Fin N)} {π f q : Fin N → ℝ}
    (hnonneg : ∀ i ∈ S, 0 ≤ π i * f i) (hpos : 0 < stepTrueMean S π f)
    (hq : IsRemainingDist S q) (hsupp : ∀ i ∈ S, π i * f i ≠ 0 → q i ≠ 0) (μ_m lam : ℝ) :
    stepExpectedQuadBound S π f q μ_m lam ≤
      stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam := by
  rw [stepExpectedQuadBound_eq_sub_var_raw hq hsupp,
    stepExpectedQuadBound_oracleDist_eq hnonneg hpos]
  have hvar : 0 ≤ lam ^ 2 * stepVarObs S π f q :=
    mul_nonneg (sq_nonneg lam) (stepVarObs_nonneg fun i _ ↦ hq.nonneg i)
  linarith

/-! ### 3. Uniform and `prop-M` sampling strategies without side information -/

/-- The uniform sampling distribution `q_t(i) = 1 / |S|` on the remaining index set `S`, vanishing
outside `S`. -/
def uniformRemainingDist {N : ℕ} (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ S then 1 / (S.card : ℝ) else 0

/-- Definitional equality for `uniformRemainingDist`. -/
@[grind =]
lemma uniformRemainingDist_def {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    uniformRemainingDist S i = if i ∈ S then 1 / (S.card : ℝ) else 0 :=
  rfl

@[simp, grind =]
lemma uniformRemainingDist_of_mem {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    uniformRemainingDist S i = 1 / (S.card : ℝ) := by
  simp [uniformRemainingDist_def, hi]

@[simp, grind =]
lemma uniformRemainingDist_of_notMem {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) :
    uniformRemainingDist S i = 0 := by
  simp [uniformRemainingDist_def, hi]

/-- For any nonempty remaining set `S`, `uniformRemainingDist S` is a valid probability
distribution on `S`. -/
theorem isRemainingDist_uniformRemainingDist {N : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty) :
    IsRemainingDist S (uniformRemainingDist S) := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  refine ⟨fun i ↦ ?_, fun i hi ↦ uniformRemainingDist_of_notMem hi, ?_⟩
  · by_cases hi : i ∈ S
    · rw [uniformRemainingDist_of_mem hi]
      positivity
    · rw [uniformRemainingDist_of_notMem hi]
  · calc ∑ i ∈ S, uniformRemainingDist S i
        = ∑ _i ∈ S, (1 / (S.card : ℝ)) :=
          Finset.sum_congr rfl fun i hi ↦ uniformRemainingDist_of_mem hi
      _ = (S.card : ℝ) * (1 / (S.card : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hcard.ne'

/-- The `prop-M` (proportional-to-monetary-value) sampling distribution
`q_t(i) = π(i) / ∑ j ∈ S, π(j)` on the remaining index set `S`, vanishing outside `S`. -/
def propMDist {N : ℕ} (S : Finset (Fin N)) (π : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ S then π i / (∑ j ∈ S, π j) else 0

/-- Definitional equality for `propMDist`. -/
@[grind =]
lemma propMDist_def {N : ℕ} (S : Finset (Fin N)) (π : Fin N → ℝ) (i : Fin N) :
    propMDist S π i = if i ∈ S then π i / (∑ j ∈ S, π j) else 0 :=
  rfl

@[simp, grind =]
lemma propMDist_of_mem {N : ℕ} {S : Finset (Fin N)} (π : Fin N → ℝ) {i : Fin N} (hi : i ∈ S) :
    propMDist S π i = π i / (∑ j ∈ S, π j) := by
  simp [propMDist_def, hi]

@[simp, grind =]
lemma propMDist_of_notMem {N : ℕ} {S : Finset (Fin N)} (π : Fin N → ℝ) {i : Fin N} (hi : i ∉ S) :
    propMDist S π i = 0 := by
  simp [propMDist_def, hi]

/-- When `π` is entrywise nonnegative and has positive sum on `S`, `propMDist S π` is a valid
probability distribution on `S`. -/
theorem isRemainingDist_propMDist {N : ℕ} {S : Finset (Fin N)} {π : Fin N → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hsum : 0 < ∑ j ∈ S, π j) :
    IsRemainingDist S (propMDist S π) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ propMDist_of_notMem π hi, ?_⟩
  · by_cases hi : i ∈ S
    · rw [propMDist_of_mem π hi]
      exact div_nonneg (hπ i) hsum.le
    · rw [propMDist_of_notMem π hi]
  · calc ∑ i ∈ S, propMDist S π i
        = ∑ i ∈ S, π i / (∑ j ∈ S, π j) :=
          Finset.sum_congr rfl fun i hi ↦ propMDist_of_mem π hi
      _ = (∑ i ∈ S, π i) / (∑ j ∈ S, π j) := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hsum.ne'

/-- Under `propMDist S π`, the importance-weighted observation at `i ∈ S` with `π i ≠ 0` simplifies
to `f i * (∑ j ∈ S, π j)`. -/
theorem stepObs_propMDist_eq {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ S) (hπi : π i ≠ 0) :
    stepObs π f (propMDist S π) i = f i * (∑ j ∈ S, π j) := by
  rw [stepObs_def, propMDist_of_mem π hi, div_div_eq_mul_div, mul_div_cancel_left₀ _ hπi]

/-- Under `propMDist S π` with `0 < π i` and `f i ∈ Set.Icc 0 1` on `S`, every observation
`stepObs π f (propMDist S π) i` (`i ∈ S`) lies in `Set.Icc 0 (∑ j ∈ S, π j)`. -/
theorem stepObs_propMDist_mem_Icc {N : ℕ} {S : Finset (Fin N)} {π f : Fin N → ℝ}
    (hπ : ∀ i ∈ S, 0 < π i) (hf : ∀ i ∈ S, f i ∈ Set.Icc 0 1) {i : Fin N} (hi : i ∈ S) :
    stepObs π f (propMDist S π) i ∈ Set.Icc 0 (∑ j ∈ S, π j) := by
  have hsum : 0 ≤ ∑ j ∈ S, π j := Finset.sum_nonneg fun j hj ↦ (hπ j hj).le
  rw [stepObs_propMDist_eq hi (hπ i hi).ne']
  refine ⟨mul_nonneg (hf i hi).1 hsum, ?_⟩
  calc f i * (∑ j ∈ S, π j) ≤ 1 * (∑ j ∈ S, π j) :=
      mul_le_mul_of_nonneg_right (hf i hi).2 hsum
    _ = ∑ j ∈ S, π j := one_mul _

/-- **Minimax support range optimality of `prop-M`**: under `propMDist S π`, every importance ratio
`π i / propMDist S π i` on `S` equals `∑ j ∈ S, π j`, whereas for any positive probability
distribution `q` on `S`, there exists an index `i ∈ S` with `∑ j ∈ S, π j ≤ π i / q i`. -/
theorem minimax_support_propMDist {N : ℕ} {S : Finset (Fin N)} {π q : Fin N → ℝ}
    (hS : S.Nonempty) (hπ : ∀ i ∈ S, 0 < π i)
    (hq : IsRemainingDist S q) (hq_pos : ∀ i ∈ S, 0 < q i) :
    (∀ i ∈ S, π i / propMDist S π i = ∑ j ∈ S, π j) ∧
      ∃ i ∈ S, (∑ j ∈ S, π j) ≤ π i / q i := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [propMDist_of_mem π hi, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hπ i hi).ne']
  · by_contra! hlt
    have hpt : ∀ i ∈ S, π i < (∑ j ∈ S, π j) * q i := fun i hi ↦
      (div_lt_iff₀ (hq_pos i hi)).mp (hlt i hi)
    have hsum_lt : ∑ i ∈ S, π i < ∑ i ∈ S, (∑ j ∈ S, π j) * q i :=
      Finset.sum_lt_sum_of_nonempty hS hpt
    rw [← Finset.mul_sum, hq.sum_eq_one, mul_one] at hsum_lt
    exact lt_irrefl _ hsum_lt

/-! ### 4. `prop-MS` sampling with accurate side information and Corollary 1 analysis -/

/-- The `prop-MS` (proportional-to-monetary-value-times-side-information) sampling distribution
`q_t(i) = (π(i) S(i)) / ∑ j ∈ S, π(j) S(j)` on the remaining index set `S`, vanishing outside
`S`. -/
def propMSDist {N : ℕ} (S : Finset (Fin N)) (π side : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ S then (π i * side i) / (∑ j ∈ S, π j * side j) else 0

/-- Definitional equality for `propMSDist`. -/
@[grind =]
lemma propMSDist_def {N : ℕ} (S : Finset (Fin N)) (π side : Fin N → ℝ) (i : Fin N) :
    propMSDist S π side i = if i ∈ S then (π i * side i) / (∑ j ∈ S, π j * side j) else 0 :=
  rfl

@[simp, grind =]
lemma propMSDist_of_mem {N : ℕ} {S : Finset (Fin N)} (π side : Fin N → ℝ) {i : Fin N}
    (hi : i ∈ S) :
    propMSDist S π side i = (π i * side i) / (∑ j ∈ S, π j * side j) := by
  simp [propMSDist_def, hi]

@[simp, grind =]
lemma propMSDist_of_notMem {N : ℕ} {S : Finset (Fin N)} (π side : Fin N → ℝ) {i : Fin N}
    (hi : i ∉ S) :
    propMSDist S π side i = 0 := by
  simp [propMSDist_def, hi]

/-- When `π i * side i ≥ 0` on `S` and `0 < ∑ j ∈ S, π j * side j`, `propMSDist S π side` is a
valid probability distribution on `S`. -/
theorem isRemainingDist_propMSDist {N : ℕ} {S : Finset (Fin N)} {π side : Fin N → ℝ}
    (hnonneg : ∀ i ∈ S, 0 ≤ π i * side i) (hpos : 0 < ∑ j ∈ S, π j * side j) :
    IsRemainingDist S (propMSDist S π side) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ propMSDist_of_notMem π side hi, ?_⟩
  · by_cases hi : i ∈ S
    · rw [propMSDist_of_mem π side hi]
      exact div_nonneg (hnonneg i hi) hpos.le
    · rw [propMSDist_of_notMem π side hi]
  · calc ∑ i ∈ S, propMSDist S π side i
        = ∑ i ∈ S, (π i * side i) / (∑ j ∈ S, π j * side j) :=
          Finset.sum_congr rfl fun i hi ↦ propMSDist_of_mem π side hi
      _ = (∑ i ∈ S, π i * side i) / (∑ j ∈ S, π j * side j) := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hpos.ne'

/-- Side information `side : Fin N → ℝ` is `a`-accurate for the misstated fractions `f : Fin N → ℝ`
if `a ∈ [0, 1)` and `(1 - a) * f i ≤ side i ≤ (1 + a) * f i` for every `i : Fin N`. -/
def IsAccurateSideInfo {N : ℕ} (f side : Fin N → ℝ) (a : ℝ) : Prop :=
  a ∈ Set.Ico 0 1 ∧ ∀ i : Fin N, side i ∈ Set.Icc ((1 - a) * f i) ((1 + a) * f i)

/-- Definitional equality for `IsAccurateSideInfo`. -/
lemma isAccurateSideInfo_def {N : ℕ} (f side : Fin N → ℝ) (a : ℝ) :
    IsAccurateSideInfo f side a =
      (a ∈ Set.Ico 0 1 ∧ ∀ i : Fin N, side i ∈ Set.Icc ((1 - a) * f i) ((1 + a) * f i)) :=
  rfl

@[simp, grind =]
lemma isAccurateSideInfo_iff {N : ℕ} (f side : Fin N → ℝ) (a : ℝ) :
    IsAccurateSideInfo f side a ↔
      a ∈ Set.Ico 0 1 ∧ ∀ i : Fin N, side i ∈ Set.Icc ((1 - a) * f i) ((1 + a) * f i) :=
  Iff.rfl

/-- For strictly positive misstated fractions `f i > 0`, `IsAccurateSideInfo f side a` is
equivalent to `a ∈ Set.Ico 0 1` and `side i / f i ∈ Set.Icc (1 - a) (1 + a)` for all `i`. -/
theorem isAccurateSideInfo_iff_div_mem_Icc {N : ℕ} {f side : Fin N → ℝ} {a : ℝ}
    (hf : ∀ i, 0 < f i) :
    IsAccurateSideInfo f side a ↔
      a ∈ Set.Ico 0 1 ∧ ∀ i : Fin N, side i / f i ∈ Set.Icc (1 - a) (1 + a) := by
  rw [isAccurateSideInfo_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  simp only [Set.mem_Icc, le_div_iff₀ (hf i), div_le_iff₀ (hf i)]

/-- Under `IsAccurateSideInfo f side a` and nonnegative weights `π` on `S`, the normalization
constant `∑ j ∈ S, π j * side j` is sandwiched between `(1 - a) * stepTrueMean S π f` and
`(1 + a) * stepTrueMean S π f`. -/
theorem sum_propMS_bounds {N : ℕ} {S : Finset (Fin N)} {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 ≤ π i) :
    (1 - a) * stepTrueMean S π f ≤ ∑ j ∈ S, π j * side j ∧
      ∑ j ∈ S, π j * side j ≤ (1 + a) * stepTrueMean S π f := by
  rw [stepTrueMean_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j hj ↦ ?_, Finset.sum_le_sum fun j hj ↦ ?_⟩
  · calc (1 - a) * (π j * f j) = π j * ((1 - a) * f j) := by ring
      _ ≤ π j * side j := mul_le_mul_of_nonneg_left (hacc.2 j).1 (hπ j hj)
  · calc π j * side j ≤ π j * ((1 + a) * f j) := mul_le_mul_of_nonneg_left (hacc.2 j).2 (hπ j hj)
      _ = (1 + a) * (π j * f j) := by ring

/-- Under `IsAccurateSideInfo f side a`, nonnegative weights `π` on `S`, and
`0 < stepTrueMean S π f`, the `prop-MS` normalization constant `∑ j ∈ S, π j * side j` is strictly
positive. -/
theorem sum_propMS_pos {N : ℕ} {S : Finset (Fin N)} {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 ≤ π i) (hμ : 0 < stepTrueMean S π f) :
    0 < ∑ j ∈ S, π j * side j := by
  have ha : 0 < 1 - a := sub_pos.mpr hacc.1.2
  exact (mul_pos ha hμ).trans_le (sum_propMS_bounds hacc hπ).1

/-- Under `IsAccurateSideInfo f side a`, every `prop-MS` sampling probability
`propMSDist S π side i` (`i ∈ S`) is within a multiplicative factor of `[(1 - a)/(1 + a),
(1 + a)/(1 - a)]` of the oracle sampling probability `oracleDist S π f i`. -/
theorem propMS_prob_bounds {N : ℕ} {S : Finset (Fin N)} {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 ≤ π i) (hf : ∀ i ∈ S, 0 ≤ f i)
    (hμ : 0 < stepTrueMean S π f) {i : Fin N} (hi : i ∈ S) :
    ((1 - a) / (1 + a)) * oracleDist S π f i ≤ propMSDist S π side i ∧
      propMSDist S π side i ≤ ((1 + a) / (1 - a)) * oracleDist S π f i := by
  have h1sub : 0 < 1 - a := sub_pos.mpr hacc.1.2
  have h1add : 0 < 1 + a := by linarith [hacc.1.1]
  have hbounds := sum_propMS_bounds hacc hπ
  have hsum_pos : 0 < ∑ j ∈ S, π j * side j := sum_propMS_pos hacc hπ hμ
  have hπf_nonneg : 0 ≤ π i * f i := mul_nonneg (hπ i hi) (hf i hi)
  have hside_low : (1 - a) * (π i * f i) ≤ π i * side i := by
    calc (1 - a) * (π i * f i) = π i * ((1 - a) * f i) := by ring
      _ ≤ π i * side i := mul_le_mul_of_nonneg_left (hacc.2 i).1 (hπ i hi)
  have hside_high : π i * side i ≤ (1 + a) * (π i * f i) := by
    calc π i * side i ≤ π i * ((1 + a) * f i) := mul_le_mul_of_nonneg_left (hacc.2 i).2 (hπ i hi)
      _ = (1 + a) * (π i * f i) := by ring
  rw [oracleDist_of_mem π f hi, propMSDist_of_mem π side hi]
  refine ⟨?_, ?_⟩
  · calc ((1 - a) / (1 + a)) * ((π i * f i) / stepTrueMean S π f)
        = ((1 - a) * (π i * f i)) / ((1 + a) * stepTrueMean S π f) := div_mul_div_comm _ _ _ _
      _ ≤ (π i * side i) / ((1 + a) * stepTrueMean S π f) :=
          div_le_div_of_nonneg_right hside_low (mul_pos h1add hμ).le
      _ ≤ (π i * side i) / (∑ j ∈ S, π j * side j) :=
          div_le_div_of_nonneg_left (mul_nonneg h1sub.le hπf_nonneg |>.trans hside_low)
            hsum_pos hbounds.2
  · calc (π i * side i) / (∑ j ∈ S, π j * side j)
        ≤ ((1 + a) * (π i * f i)) / (∑ j ∈ S, π j * side j) :=
          div_le_div_of_nonneg_right hside_high hsum_pos.le
      _ ≤ ((1 + a) * (π i * f i)) / ((1 - a) * stepTrueMean S π f) :=
          div_le_div_of_nonneg_left (mul_nonneg h1add.le hπf_nonneg)
            (mul_pos h1sub hμ) hbounds.1
      _ = ((1 + a) / (1 - a)) * ((π i * f i) / stepTrueMean S π f) :=
          (div_mul_div_comm _ _ _ _).symm

/-- Under `IsAccurateSideInfo f side a`, every importance-weighted observation
`stepObs π f (propMSDist S π side) i` at `i ∈ S` with `0 < π i` and `0 < f i` is sandwiched between
`((1 - a) / (1 + a)) * stepTrueMean S π f` and `((1 + a) / (1 - a)) * stepTrueMean S π f`. -/
theorem propMS_stepObs_bounds {N : ℕ} {S : Finset (Fin N)} {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ j ∈ S, 0 ≤ π j)
    (hμ : 0 < stepTrueMean S π f) {i : Fin N} (hi : i ∈ S) (hπi : 0 < π i) (hfi : 0 < f i) :
    ((1 - a) / (1 + a)) * stepTrueMean S π f ≤ stepObs π f (propMSDist S π side) i ∧
      stepObs π f (propMSDist S π side) i ≤ ((1 + a) / (1 - a)) * stepTrueMean S π f := by
  have h1sub : 0 < 1 - a := sub_pos.mpr hacc.1.2
  have h1add : 0 < 1 + a := by linarith [hacc.1.1]
  have hbounds := sum_propMS_bounds hacc hπ
  have hsum_pos : 0 < ∑ j ∈ S, π j * side j := sum_propMS_pos hacc hπ hμ
  have hside_pos : 0 < side i := (mul_pos h1sub hfi).trans_le (hacc.2 i).1
  have hobs_eq : stepObs π f (propMSDist S π side) i =
      (f i * (∑ j ∈ S, π j * side j)) / side i := by
    rw [stepObs_def, propMSDist_of_mem π side hi]
    field_simp [hπi.ne', hside_pos.ne', hsum_pos.ne']
  rw [hobs_eq]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hside_pos]
    calc ((1 - a) / (1 + a)) * stepTrueMean S π f * side i
        ≤ ((1 - a) / (1 + a)) * stepTrueMean S π f * ((1 + a) * f i) :=
          mul_le_mul_of_nonneg_left (hacc.2 i).2
            (mul_nonneg (div_nonneg h1sub.le h1add.le) hμ.le)
      _ = f i * ((1 - a) * stepTrueMean S π f) := by
          field_simp [h1add.ne']
      _ ≤ f i * (∑ j ∈ S, π j * side j) :=
          mul_le_mul_of_nonneg_left hbounds.1 hfi.le
  · rw [div_le_iff₀ hside_pos]
    calc f i * (∑ j ∈ S, π j * side j)
        ≤ f i * ((1 + a) * stepTrueMean S π f) :=
          mul_le_mul_of_nonneg_left hbounds.2 hfi.le
      _ = ((1 + a) / (1 - a)) * stepTrueMean S π f * ((1 - a) * f i) := by
          field_simp [h1sub.ne']
      _ ≤ ((1 + a) / (1 - a)) * stepTrueMean S π f * side i :=
          mul_le_mul_of_nonneg_left (hacc.2 i).1
            (mul_nonneg (div_nonneg h1add.le h1sub.le) hμ.le)

private lemma isRemainingDist_and_ne_zero_propMSDist {N : ℕ} {S : Finset (Fin N)}
    {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 < π i) (hf : ∀ i ∈ S, 0 < f i)
    (hμ : 0 < stepTrueMean S π f) :
    IsRemainingDist S (propMSDist S π side) ∧
      (∀ i ∈ S, propMSDist S π side i ≠ 0) ∧
      stepExpectedQuadBound S π f (propMSDist S π side) =
        fun μ_m lam ↦ stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam -
          lam ^ 2 * stepVarObs S π f (propMSDist S π side) := by
  have h1sub : 0 < 1 - a := sub_pos.mpr hacc.1.2
  have hπ_nonneg : ∀ i ∈ S, 0 ≤ π i := fun i hi ↦ (hπ i hi).le
  have hsum_pos : 0 < ∑ j ∈ S, π j * side j := sum_propMS_pos hacc hπ_nonneg hμ
  have hside_pos : ∀ i ∈ S, 0 < side i := fun i hi ↦
    (mul_pos h1sub (hf i hi)).trans_le (hacc.2 i).1
  have hq_ne : ∀ i ∈ S, propMSDist S π side i ≠ 0 := fun i hi ↦ by
    rw [propMSDist_of_mem π side hi]
    exact div_ne_zero (mul_pos (hπ i hi) (hside_pos i hi)).ne' hsum_pos.ne'
  have hdist : IsRemainingDist S (propMSDist S π side) :=
    isRemainingDist_propMSDist
      (fun i hi ↦ (mul_pos (hπ i hi) (hside_pos i hi)).le) hsum_pos
  have hπf_nonneg : ∀ i ∈ S, 0 ≤ π i * f i := fun i hi ↦ (mul_pos (hπ i hi) (hf i hi)).le
  refine ⟨hdist, hq_ne, ?_⟩
  ext μ_m lam
  rw [stepExpectedQuadBound_eq_sub_var_raw hdist (fun i hi _ ↦ hq_ne i hi),
    stepExpectedQuadBound_oracleDist_eq hπf_nonneg hμ]

/-- Under `IsAccurateSideInfo f side a` and strictly positive `π` and `f` on `S`, the second moment
of `stepObs π f (propMSDist S π side)` is at most `((1 + a) / (1 - a)) * (stepTrueMean S π f) ^ 2`
and the variance `stepVarObs S π f (propMSDist S π side)` is at most
`(2 * a / (1 - a)) * (stepTrueMean S π f) ^ 2`. -/
theorem propMS_secondMoment_le {N : ℕ} {S : Finset (Fin N)} {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 < π i) (hf : ∀ i ∈ S, 0 < f i)
    (hμ : 0 < stepTrueMean S π f) :
    (∑ i ∈ S, propMSDist S π side i * (stepObs π f (propMSDist S π side) i) ^ 2) ≤
        ((1 + a) / (1 - a)) * (stepTrueMean S π f) ^ 2 ∧
      stepVarObs S π f (propMSDist S π side) ≤ (2 * a / (1 - a)) * (stepTrueMean S π f) ^ 2 := by
  have h1sub : 0 < 1 - a := sub_pos.mpr hacc.1.2
  obtain ⟨hdist, hq_ne, _⟩ := isRemainingDist_and_ne_zero_propMSDist hacc hπ hf hμ
  have h2nd : (∑ i ∈ S, propMSDist S π side i * (stepObs π f (propMSDist S π side) i) ^ 2) ≤
      ((1 + a) / (1 - a)) * (stepTrueMean S π f) ^ 2 := by
    calc (∑ i ∈ S, propMSDist S π side i * (stepObs π f (propMSDist S π side) i) ^ 2)
        = ∑ i ∈ S, (π i * f i) * stepObs π f (propMSDist S π side) i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hmul : propMSDist S π side i * stepObs π f (propMSDist S π side) i = π i * f i :=
            mul_stepObs_eq fun _ ↦ hq_ne i hi
          calc propMSDist S π side i * (stepObs π f (propMSDist S π side) i) ^ 2
              = (propMSDist S π side i * stepObs π f (propMSDist S π side) i) *
                  stepObs π f (propMSDist S π side) i := by ring
            _ = (π i * f i) * stepObs π f (propMSDist S π side) i := by rw [hmul]
      _ ≤ ∑ i ∈ S, (π i * f i) * (((1 + a) / (1 - a)) * stepTrueMean S π f) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (propMS_stepObs_bounds hacc (fun j hj ↦ (hπ j hj).le) hμ hi (hπ i hi) (hf i hi)).2
            (mul_pos (hπ i hi) (hf i hi)).le
      _ = ((1 + a) / (1 - a)) * (stepTrueMean S π f) ^ 2 := by
          rw [← Finset.sum_mul, ← stepTrueMean_def]
          ring
  refine ⟨h2nd, ?_⟩
  rw [stepVarObs_eq_secondMoment_sub_sq hdist (fun i hi _ ↦ hq_ne i hi)]
  calc (∑ i ∈ S, propMSDist S π side i * (stepObs π f (propMSDist S π side) i) ^ 2) -
        (stepTrueMean S π f) ^ 2
      ≤ ((1 + a) / (1 - a)) * (stepTrueMean S π f) ^ 2 - (stepTrueMean S π f) ^ 2 :=
        sub_le_sub_right h2nd _
    _ = (2 * a / (1 - a)) * (stepTrueMean S π f) ^ 2 := by
        field_simp [h1sub.ne']
        ring

/-- **Repaired expected quadratic growth lower bound for `prop-MS` with accurate side information**:
under `IsAccurateSideInfo f side a` and strictly positive `π` and `f` on `S`, the expected quadratic
growth bound under `propMSDist S π side` is within an additive variance penalty of at most
`lam ^ 2 * (2 * a / (1 - a)) * (stepTrueMean S π f) ^ 2` of the oracle expected quadratic growth
bound. -/
theorem corollary_accurate_side_info_repaired {N : ℕ} {S : Finset (Fin N)}
    {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 < π i) (hf : ∀ i ∈ S, 0 < f i)
    (hμ : 0 < stepTrueMean S π f) (μ_m lam : ℝ) :
    stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam -
        lam ^ 2 * (2 * a / (1 - a)) * (stepTrueMean S π f) ^ 2 ≤
      stepExpectedQuadBound S π f (propMSDist S π side) μ_m lam := by
  obtain ⟨_, _, hrel⟩ := isRemainingDist_and_ne_zero_propMSDist hacc hπ hf hμ
  rw [congr_fun₂ hrel μ_m lam]
  have hvar := (propMS_secondMoment_le hacc hπ hf hμ).2
  have hmul : lam ^ 2 * stepVarObs S π f (propMSDist S π side) ≤
      lam ^ 2 * ((2 * a / (1 - a)) * (stepTrueMean S π f) ^ 2) :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)
  linarith

/-- **Necessary and sufficient condition for the multiplicative `(1 / (1 + a)) ^ 2` bound**:
under `IsAccurateSideInfo f side a` and strictly positive `π` and `f` on `S`, the multiplicative
inequality
`stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam * (1 / (1 + a)) ^ 2 ≤
stepExpectedQuadBound S π f (propMSDist S π side) μ_m lam` holds if and only if
`lam ^ 2 * stepVarObs S π f (propMSDist S π side) ≤
(1 - (1 / (1 + a)) ^ 2) * stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam`. -/
theorem corollary_accurate_side_info_mul_iff {N : ℕ} {S : Finset (Fin N)}
    {π f side : Fin N → ℝ} {a : ℝ}
    (hacc : IsAccurateSideInfo f side a) (hπ : ∀ i ∈ S, 0 < π i) (hf : ∀ i ∈ S, 0 < f i)
    (hμ : 0 < stepTrueMean S π f) (μ_m lam : ℝ) :
    stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam * (1 / (1 + a)) ^ 2 ≤
        stepExpectedQuadBound S π f (propMSDist S π side) μ_m lam ↔
      lam ^ 2 * stepVarObs S π f (propMSDist S π side) ≤
        (1 - (1 / (1 + a)) ^ 2) * stepExpectedQuadBound S π f (oracleDist S π f) μ_m lam := by
  obtain ⟨_, _, hrel⟩ := isRemainingDist_and_ne_zero_propMSDist hacc hπ hf hμ
  rw [congr_fun₂ hrel μ_m lam]
  constructor <;> intro h <;> linarith

/-- Concrete 2-transaction financial audit population with reported monetary values `M = ![1, 1]`
and per-transaction misstated fractions `f = ![1/2, 1/2]` (`m* = 1/2`), used to demonstrate the
failure of the unguarded multiplicative bound in `counterexample_corollary_accurate_side_info`. -/
def counterexampleAuditPop2 : AuditPopulation 2 where
  M := ![1, 1]
  f := ![1 / 2, 1 / 2]
  m_pos i := by fin_cases i <;> norm_num
  f_mem i := by fin_cases i <;> simp <;> norm_num

/-- Definitional equality for `counterexampleAuditPop2`. -/
@[grind =]
lemma counterexampleAuditPop2_def :
    counterexampleAuditPop2 =
      ⟨![1, 1], ![1 / 2, 1 / 2],
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> simp <;> norm_num⟩ :=
  rfl

/-- **Counterexample to the unguarded multiplicative inequality for `prop-MS`**: on the concrete
2-transaction population `pop = counterexampleAuditPop2` (`M = ![1, 1]`, `f = ![1/2, 1/2]`,
`pop.mStar = 1/2`), with accuracy parameter `a = 1/2 ∈ [0, 1)`, side information
`side = ![1/4, 3/4]` satisfying `IsAccurateSideInfo pop.f side a`, valid betting stake
`lam = 1/4 > 0`, and candidate `m = 19/40 ∈ [0, 1]` (`m ≠ pop.mStar`, where the oracle expected
quadratic growth bound is strictly positive), the multiplicative inequality fails strictly both at
`m = 19/40` and at `m = pop.mStar = 1/2`. -/
theorem counterexample_corollary_accurate_side_info :
    let pop := counterexampleAuditPop2
    let a : ℝ := 1 / 2
    let side : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let lam : ℝ := 1 / 4
    let m : ℝ := 19 / 40
    IsAccurateSideInfo pop.f side a ∧
      (∀ i : Fin 2, side i / pop.f i ∈ Set.Icc (1 - a) (1 + a)) ∧
      m ∈ Set.Icc 0 1 ∧
      m ≠ pop.mStar ∧
      0 < lam ∧
      (∀ i : Fin 2,
        0 < 1 + lam * (stepObs pop.weight pop.f (propMSDist Finset.univ pop.weight side) i - m)) ∧
      0 < stepExpectedQuadBound Finset.univ pop.weight pop.f
        (oracleDist Finset.univ pop.weight pop.f) m lam ∧
      stepExpectedQuadBound Finset.univ pop.weight pop.f
          (propMSDist Finset.univ pop.weight side) m lam <
        stepExpectedQuadBound Finset.univ pop.weight pop.f
          (oracleDist Finset.univ pop.weight pop.f) m lam * (1 / (1 + a)) ^ 2 ∧
      stepExpectedQuadBound Finset.univ pop.weight pop.f
          (propMSDist Finset.univ pop.weight side) pop.mStar lam <
        stepExpectedQuadBound Finset.univ pop.weight pop.f
          (oracleDist Finset.univ pop.weight pop.f) pop.mStar lam * (1 / (1 + a)) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isAccurateSideInfo_iff]
    refine ⟨by simp; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [counterexampleAuditPop2_def] <;> norm_num
  · intro i
    fin_cases i <;> simp [counterexampleAuditPop2_def] <;> norm_num
  · simp; norm_num
  · simp [AuditPopulation.mStar_def, AuditPopulation.weight_def, trueMisstatedFrac_def,
      txWeight_def, totalMonetaryValue_def, counterexampleAuditPop2_def, Fin.sum_univ_two]
    norm_num
  · intro i
    fin_cases i <;>
      simp [stepObs_def, AuditPopulation.weight_def, txWeight_def,
        totalMonetaryValue_def, counterexampleAuditPop2_def, Fin.sum_univ_two] <;>
      norm_num
  · simp [stepExpectedQuadBound_def, quadGrowthBound_def, stepObs_def,
      stepTrueMean_def, AuditPopulation.weight_def, txWeight_def, totalMonetaryValue_def,
      counterexampleAuditPop2_def, Fin.sum_univ_two]
    norm_num
  · simp [stepExpectedQuadBound_def, quadGrowthBound_def, stepObs_def,
      stepTrueMean_def, AuditPopulation.weight_def, txWeight_def,
      totalMonetaryValue_def, counterexampleAuditPop2_def, Fin.sum_univ_two]
    norm_num
  · simp [stepExpectedQuadBound_def, quadGrowthBound_def, stepObs_def,
      stepTrueMean_def, AuditPopulation.mStar_def, AuditPopulation.weight_def,
      trueMisstatedFrac_def, txWeight_def, totalMonetaryValue_def, counterexampleAuditPop2_def,
      Fin.sum_univ_two]
    norm_num

end

end Papers.arxiv_2305_06884
