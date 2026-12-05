module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16715.AlgorithmReconstruction
public import Papers.arxiv_2310_16715.FirstMomentThreshold
public import Papers.arxiv_2310_16715.SignatureCollision

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analysis of the Reconstruction Algorithm and Full Reconstructibility Threshold

Asymptotic analysis of the two-step shredded-matrix reconstruction algorithm and the global
unique reconstructibility threshold of Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to
Recover Shredded Random Matrices"*, `arXiv:2310.16715`):

* **Duplicate columns bound**:
  `bernoulliMatrixMeasure_real_not_injective_colVec_le`.
* **Theorem `\label{alg}`, Part 1 (high-probability step-one termination)**: for `ε > 0` and
  `16 * (1 + ε) * (log n)^2 / (n * (log (log n))^2) ≤ p n ≤ 1 / 2` eventually,
  `P(stepTwoPermCount n (p n) M = 1) → 1`, `P(TerminatesAtStepOne n (p n) M) → 1`,
  `P(∀ ρ γ, IsShreddingOf M ρ γ → (partOneReconstruct n (p n) ρ γ).isSome) → 1`, and
  `P(IsUniquelyReconstructible M) → 1`.
* **Theorem `\label{alg}`, Part 2 (divergence of `E[P]`)**: whenever `16 ≤ n * p n` and
  `p n ≤ 1 / 2` eventually (in particular at the `36 * (1 + ε)` threshold),
  `E[stepTwoPermCount n (p n) M] ≥ binomialLowerTailConst ^ n * n! → +∞`, refuting `E[P] → 1`.
* **Theorem `\label{thresh}` (global reconstructibility threshold)**: for `ε > 0` and
  `(2 + ε) * log n / n ≤ p n ≤ 1 / 2` (or `2 * (1 + ε) * log n / n ≤ p n ≤ 1 / 2`) eventually,
  `P(IsUniquelyReconstructible M) → 1`, obtained by gluing the intermediate first-moment bound
  (`FirstMomentThreshold`) with the algorithmic step-one bound (`tendsto_terminatesAtStepOne`).

## Main declarations

* `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_not_injective_colVec_le`.
* `Papers.arxiv_2310_16715.tendsto_prob_stepTwoPermCount_eq_one`,
  `Papers.arxiv_2310_16715.tendsto_terminatesAtStepOne`,
  `Papers.arxiv_2310_16715.tendsto_prob_forall_shredding_partOneReconstruct_isSome`,
  `Papers.arxiv_2310_16715.tendsto_isUniquelyReconstructible_of_algThreshold`.
* `Papers.arxiv_2310_16715.expected_stepTwoPermCount_ge`,
  `Papers.arxiv_2310_16715.tendsto_expected_stepTwoPermCount_atTop_of_eventually_ge`,
  `Papers.arxiv_2310_16715.tendsto_expected_stepTwoPermCount_atTop`,
  `Papers.arxiv_2310_16715.not_tendsto_expected_stepTwoPermCount_one`.
* `Papers.arxiv_2310_16715.tendsto_not_isUniquelyReconstructible`,
  `Papers.arxiv_2310_16715.tendsto_isUniquelyReconstructible`,
  `Papers.arxiv_2310_16715.tendsto_isUniquelyReconstructible_two_mul`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Theorem `\label{alg}`, Part 1 (Section 4, lines 526–529, 548–595, under standing assumption
    `p ≤ 1 / 2`): `tendsto_prob_stepTwoPermCount_eq_one`, `tendsto_terminatesAtStepOne`,
    `tendsto_prob_forall_shredding_partOneReconstruct_isSome`,
    `tendsto_isUniquelyReconstructible_of_algThreshold`.
  * Theorem `\label{alg}`, Part 2 (Section 4, lines 529–530, 596–620): refuted by
    `expected_stepTwoPermCount_ge`, `tendsto_expected_stepTwoPermCount_atTop_of_eventually_ge`,
    `tendsto_expected_stepTwoPermCount_atTop`, `not_tendsto_expected_stepTwoPermCount_one`;
    repaired convergence in probability is `tendsto_prob_stepTwoPermCount_eq_one`.
  * Theorem `\label{thresh}` (Section 5, lines 628–630, 641–668, under standing assumption
    `p ≤ 1 / 2`): `tendsto_not_isUniquelyReconstructible`, `tendsto_isUniquelyReconstructible`,
    `tendsto_isUniquelyReconstructible_two_mul`.

## Formalization Notes

* Section 4 (Theorem `\label{alg}`, Part 2, lines 529–530 and proof lines 596–620) asserts that
  `E[P] → 1` for `p ≥ 36 * (1 + ε) * (log n)^2 / (n * (log (log n))^2)` (under `p ≤ 1 / 2`).
  In fact, the all-columns-below-mean event has probability at least `binomialLowerTailConst ^ n`
  and forces `P = n!`, so `E[P] ≥ binomialLowerTailConst ^ n * n! → +∞` whenever `p n ≤ 1 / 2`
  and `16 ≤ n * p n` eventually (`expected_stepTwoPermCount_ge`,
  `not_tendsto_expected_stepTwoPermCount_one`). The line-602 inequality bounding joint
  `n_i`-row signature equality by `P(T_1 = T_2) ^ (n_i - 1)` fails under positive dependence
  across column-weight buckets. Convergence in probability `P(P = 1) → 1` holds from the
  `16 * (1 + ε)` threshold (`tendsto_prob_stepTwoPermCount_eq_one`).
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat ProbabilityTheory

/-! ### Duplicate columns bound -/

section DuplicateColumns

/-- Non-asymptotic upper bound on the probability that an i.i.d. Bernoulli random binary matrix has
two identical columns: `P(¬ Injective (colVec M)) ≤ n ^ 2 * exp (-2 * n * p * (1 - p))`. -/
theorem bernoulliMatrixMeasure_real_not_injective_colVec_le (n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure n p).real {M | ¬ Function.Injective (colVec M)} ≤
      (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  have hsub : {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ Function.Injective (colVec M)} ⊆
      {M | ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} :=
    fun _ h ↦ Or.inr h
  have hnn : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_not_injective_rowVec_or_colVec_le_exp_sub n p).trans
      (mul_le_mul_of_nonneg_right hnn (Real.exp_pos _).le))

end DuplicateColumns

/-! ### Asymptotic step-one termination (Theorem `\label{alg}`, Part 1) -/

section StepOneTermination

private lemma tendsto_log_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_log_pow_div_self_zero (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ k / x) Filter.atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) k one_ne_zero

private lemma tendsto_log_div_log_log_sq_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)
      Filter.atTop Filter.atTop := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := (tendsto_log_pow_div_self_zero 2).comp tendsto_log_nat_atTop
  have hpos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) := by
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 1,
      tendsto_log_log_nat_atTop.eventually_gt_atTop 0] with n h1 h2
    positivity
  exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_iff.mpr ⟨hdiv, hpos⟩)).congr fun n ↦ by simp [inv_div]

private lemma tendsto_log_sq_div_mul_log_log_sq_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2))
      Filter.atTop (nhds 0) := by
  have hdiv := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  have hsq : Filter.Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by simpa using hdiv.pow 2
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsq.comp tendsto_natCast_atTop_atTop) (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [Function.comp_apply, div_pow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hn_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [tendsto_log_log_nat_atTop.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 2] with n hll hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_left (by positivity) hn_pos
    (le_mul_of_one_le_right hn_pos.le (by nlinarith))

private lemma eventually_mul_ge_algThreshold {ε : ℝ} {p : ℕ → unitInterval}
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / (Real.log (Real.log n)) ^ 2 ≤ (n : ℝ) * (p n : ℝ) := by
  filter_upwards [hp_lb, Filter.eventually_gt_atTop (1 : ℕ)] with n hlb hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlb hn_pos.le)
  field_simp [hn_pos.ne']
  exact le_rfl

private lemma tendsto_mul_div_log_atTop_of_algThreshold {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 16 * (1 + ε))
      tendsto_log_div_log_log_sq_atTop)
  filter_upwards [eventually_mul_ge_algThreshold hp_lb,
    tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hmul hlog
  rw [le_div_iff₀ hlog]
  exact le_trans (by ring_nf; exact le_rfl) hmul

private lemma tendsto_mul_atTop_of_algThreshold {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (tendsto_mul_div_log_atTop_of_algThreshold hε hp_lb)
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hlog
  exact div_le_self (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg (p n))) hlog

private lemma tendsto_collision_main_term_zero {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ 2 *
        (algCollisionConst / ((n : ℝ) * (p n : ℝ)) ^ (1 / 4 : ℝ)) ^
          (Real.sqrt ((n : ℝ) * (p n : ℝ))))
      Filter.atTop (nhds 0) := by
  set r : ℝ := Real.sqrt (1 + ε)
  have hr_gt : 1 < r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  set c : ℝ := (1 + r) / 2
  have hc_gt : 1 < c := by dsimp only [c]; linarith
  have hc_lt : c < r := by dsimp only [c]; linarith
  set θ : ℝ := c / r
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr hc_lt
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθr : θ * r = c := div_mul_cancel₀ c (by linarith)
  have hll_ratio :
      Filter.Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (Real.log (Real.log (n : ℝ))) /
            Real.log (Real.log (n : ℝ))) +
          Real.log algCollisionConst / Real.log (Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, pow_one] using
        (tendsto_log_pow_div_self_zero 1).comp tendsto_log_log_nat_atTop
    simpa using (h1.const_mul (1 / 2 : ℝ)).add
      (tendsto_const_nhds.div_atTop tendsto_log_log_nat_atTop)
  have hexp_zero : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-2 * (c - 1) * Real.log (n : ℝ)))
      Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_log_nat_atTop)
  refine squeeze_zero' ?_ ?_ hexp_zero
  · filter_upwards [(tendsto_mul_atTop_of_algThreshold hε hp_lb).eventually_gt_atTop 0] with n hu
    exact mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (div_nonneg algCollisionConst_pos.le (Real.rpow_nonneg hu.le _)) _)
  · filter_upwards [eventually_mul_ge_algThreshold hp_lb, Filter.eventually_gt_atTop (1 : ℕ),
      tendsto_log_nat_atTop.eventually_gt_atTop 1, tendsto_log_log_nat_atTop.eventually_gt_atTop 1,
      hll_ratio.eventually (gt_mem_nhds (show 0 < (1 - θ) / 2 by linarith))]
      with n hu_lb hn1 hlog hloglog hsmall
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    set u : ℝ := (n : ℝ) * (p n : ℝ)
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lb
    have hsqrt_u_lb : 4 * r * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ Real.sqrt u := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hu_lb)
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + ε)]
      ring_nf
      exact le_rfl
    have hu_ge_sq : (Real.log (n : ℝ)) ^ 2 / (Real.log (Real.log (n : ℝ))) ^ 2 ≤ u := by
      refine le_trans ?_ hu_lb
      have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 16 * (1 + ε) by linarith)
        (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (Real.log (Real.log (n : ℝ))) ^ 2)
      simpa [mul_div_assoc] using hmul
    have hlog_u_lb :
        2 * Real.log (Real.log (n : ℝ)) - 2 * Real.log (Real.log (Real.log (n : ℝ))) ≤
          Real.log u := by
      have h1 := Real.log_le_log (by positivity) hu_ge_sq
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hbracket_lb :
        (θ / 2) * Real.log (Real.log (n : ℝ)) ≤
          (1 / 4 : ℝ) * Real.log u - Real.log algCollisionConst := by
      have hmul := mul_lt_mul_of_pos_right hsmall hll_pos
      have hsimp :
          ((1 / 2 : ℝ) * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) +
              Real.log algCollisionConst / Real.log (Real.log (n : ℝ))) *
            Real.log (Real.log (n : ℝ)) =
            (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) + Real.log algCollisionConst := by
        field_simp [hll_pos.ne']
      rw [hsimp] at hmul
      linarith
    have hprod_lb :
        2 * c * Real.log (n : ℝ) ≤
          Real.sqrt u * ((1 / 4 : ℝ) * Real.log u - Real.log algCollisionConst) := calc
      2 * c * Real.log (n : ℝ)
        = (4 * r * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
            ((θ / 2) * Real.log (Real.log (n : ℝ))) := by
            field_simp [hll_pos.ne']
            rw [← hθr]
            ring
      _ ≤ Real.sqrt u * ((1 / 4 : ℝ) * Real.log u - Real.log algCollisionConst) :=
          mul_le_mul hsqrt_u_lb hbracket_lb (by positivity) (Real.sqrt_nonneg _)
    have hlhs_eq :
        (n : ℝ) ^ 2 * (algCollisionConst / u ^ (1 / 4 : ℝ)) ^ (Real.sqrt u) =
          Real.exp (2 * Real.log (n : ℝ) +
            Real.sqrt u * (Real.log algCollisionConst - (1 / 4 : ℝ) * Real.log u)) := by
      rw [Real.rpow_def_of_pos (div_pos algCollisionConst_pos (Real.rpow_pos_of_pos hu_pos _)),
        Real.log_div algCollisionConst_pos.ne' (Real.rpow_pos_of_pos hu_pos _).ne',
        Real.log_rpow hu_pos, Real.exp_add,
        show Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 by
          rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos]]
      ring_nf
    rw [hlhs_eq]
    exact Real.exp_le_exp.mpr (by linarith)

private lemma tendsto_collision_chernoff_term_zero {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.sqrt ((n : ℝ) * (p n : ℝ)) + 1) *
        Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / (p n : ℝ))))
      Filter.atTop (nhds 0) := by
  set a : ℝ := (1 / 6 : ℝ) * chernoffGamma
  have ha_pos : 0 < a := mul_pos (by norm_num) chernoffGamma_pos
  have hcomp := Filter.Tendsto.const_mul_atTop ha_pos
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound : Filter.Tendsto (fun n : ℕ ↦ (2 / a ^ 6) * ((a * Real.sqrt (n : ℝ)) ^ 6 *
      Real.exp (-(a * Real.sqrt (n : ℝ))))) Filter.atTop (nhds 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hcomp).const_mul (2 / a ^ 6)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hbound
  filter_upwards [hp_ub, Filter.eventually_ge_atTop (1 : ℕ),
    (tendsto_mul_atTop_of_algThreshold hε hp_lb).eventually_gt_atTop 0] with n hub hn1 hnp_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h]
  have hsqrt_le : Real.sqrt ((n : ℝ) * (p n : ℝ)) ≤ (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith [unitInterval.le_one (p n)])).trans_eq
      (Real.sqrt_sq (by linarith))
  have hexp_le :
      Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / (p n : ℝ))) ≤
        Real.exp (-(a * Real.sqrt (n : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) / (p n : ℝ) by
      rw [le_div_iff₀ hp_pos]
      nlinarith)
    rw [show -(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / (p n : ℝ)) =
      -(a * Real.sqrt ((n : ℝ) / (p n : ℝ))) by dsimp only [a]; ring]
    nlinarith
  have hpow_eq : (2 / a ^ 6) * (a * Real.sqrt (n : ℝ)) ^ 6 = 2 * (n : ℝ) ^ 3 := by
    rw [mul_pow a (Real.sqrt (n : ℝ)) 6,
      show (Real.sqrt (n : ℝ)) ^ 6 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by linarith)]
    field_simp [ha_pos.ne']
  calc
    (n : ℝ) ^ 2 * (Real.sqrt ((n : ℝ) * (p n : ℝ)) + 1) *
        Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / (p n : ℝ)))
      ≤ (2 * (n : ℝ) ^ 3) * Real.exp (-(a * Real.sqrt (n : ℝ))) :=
        mul_le_mul (by nlinarith [sq_nonneg (n : ℝ)]) hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (2 / a ^ 6) * ((a * Real.sqrt (n : ℝ)) ^ 6 * Real.exp (-(a * Real.sqrt (n : ℝ)))) := by
        rw [← mul_assoc, hpow_eq]

private lemma tendsto_not_injective_posSubWeightVec_zero {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
        {M | ¬ Function.Injective (posSubWeightVec n (p n : ℝ) (colVec M))})
      Filter.atTop (nhds 0) := by
  have hsum := (tendsto_collision_main_term_zero hε hp_lb).add
    (tendsto_collision_chernoff_term_zero hε hp_lb hp_ub)
  rw [add_zero] at hsum
  have hsqrt_top := Filter.Tendsto.const_mul_atTop chernoffGamma_pos
    (Real.tendsto_sqrt_atTop.comp (tendsto_mul_atTop_of_algThreshold hε hp_lb))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hp_ub, hsqrt_top.eventually_ge_atTop 32] with n hub h32
  exact bernoulliMatrixMeasure_real_not_injective_posSubWeightVec_le hub h32

private lemma tendsto_not_injective_colVec_zero {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
        {M | ¬ Function.Injective (colVec M)})
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hp_ub, Filter.eventually_gt_atTop (1 : ℕ),
    tendsto_log_nat_atTop.eventually_gt_atTop 0,
    (tendsto_mul_div_log_atTop_of_algThreshold hε hp_lb).eventually_ge_atTop 3]
    with n hub hn1 hlog h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnp_ge : 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := (le_div_iff₀ hlog).mp h3
  have hexp_le :
      Real.exp (-2 * (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ))) ≤ Real.exp (-3 * Real.log (n : ℝ)) :=
    Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg hn_pos.le (unitInterval.nonneg (p n))])
  calc
    (bernoulliMatrixMeasure n (p n)).real {M | ¬ Function.Injective (colVec M)}
      ≤ (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ))) :=
        bernoulliMatrixMeasure_real_not_injective_colVec_le n (p n)
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    _ = ((n : ℝ))⁻¹ := by
        rw [show -3 * Real.log (n : ℝ) = -(((3 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
        field_simp [hn_pos.ne']

/-- High-probability uniqueness of the signature-compatible row permutation: for any `ε > 0` and
any sequence `p : ℕ → unitInterval` eventually satisfying `p n ≤ 1 / 2` and
`16 * (1 + ε) * (log n) ^ 2 / (n * (log (log n)) ^ 2) ≤ p n`, the probability that
`stepTwoPermCount n (p n) M = 1` converges to `1` as `n → ∞`. -/
theorem tendsto_prob_stepTwoPermCount_eq_one {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
        {M | stepTwoPermCount n (p n : ℝ) M = 1})
      Filter.atTop (nhds 1) := by
  have hcompl : ∀ n : ℕ,
      (bernoulliMatrixMeasure n (p n)).real {M | stepTwoPermCount n (p n : ℝ) M = 1} =
        1 - (bernoulliMatrixMeasure n (p n)).real
          {M | ¬ Function.Injective (posSubWeightVec n (p n : ℝ) (colVec M))} :=
    fun n ↦ by
      rw [show {M : Matrix (Fin n) (Fin n) (Fin 2) | stepTwoPermCount n (p n : ℝ) M = 1} =
          ({M | ¬ Function.Injective (posSubWeightVec n (p n : ℝ) (colVec M))})ᶜ by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, stepTwoPermCount_eq_one_iff],
        probReal_compl_eq_one_sub .of_discrete]
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub (tendsto_not_injective_posSubWeightVec_zero hε hp_lb hp_ub)

/-- Step-one termination with high probability (Theorem `\label{alg}`, Part 1): for any `ε > 0` and
any sequence `p : ℕ → unitInterval` eventually satisfying `p n ≤ 1 / 2` and
`16 * (1 + ε) * (log n) ^ 2 / (n * (log (log n)) ^ 2) ≤ p n`, the probability that the algorithm
terminates at step one converges to `1` as `n → ∞`. -/
theorem tendsto_terminatesAtStepOne {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
        {M | TerminatesAtStepOne n (p n : ℝ) M})
      Filter.atTop (nhds 1) := by
  have hfail :
      Filter.Tendsto
        (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
          {M | ¬ TerminatesAtStepOne n (p n : ℝ) M})
        Filter.atTop (nhds 0) := by
    have hsum := (tendsto_not_injective_posSubWeightVec_zero hε hp_lb hp_ub).add
      (tendsto_not_injective_colVec_zero hε hp_lb hp_ub)
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
    have hsub :
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ TerminatesAtStepOne n (p n : ℝ) M} ⊆
          {M | ¬ Function.Injective (posSubWeightVec n (p n : ℝ) (colVec M))} ∪
            {M | ¬ Function.Injective (colVec M)} := fun M hM ↦ by
      simp only [Set.mem_ofPred_eq, terminatesAtStepOne_iff, not_and_or, Set.mem_union] at hM ⊢
      exact hM
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hcompl : ∀ n : ℕ,
      (bernoulliMatrixMeasure n (p n)).real {M | TerminatesAtStepOne n (p n : ℝ) M} =
        1 - (bernoulliMatrixMeasure n (p n)).real
          {M | ¬ TerminatesAtStepOne n (p n : ℝ) M} := fun n ↦ by
    rw [show {M : Matrix (Fin n) (Fin n) (Fin 2) | TerminatesAtStepOne n (p n : ℝ) M} =
        ({M | ¬ TerminatesAtStepOne n (p n : ℝ) M})ᶜ by ext M; simp,
      probReal_compl_eq_one_sub .of_discrete]
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hfail

/-- High-probability step-one success of the explicit algorithm `partOneReconstruct` uniformly over
every shredding `(ρ, γ)` of `M` (Theorem `\label{alg}`, Part 1). -/
theorem tendsto_prob_forall_shredding_partOneReconstruct_isSome {ε : ℝ}
    {p : ℕ → unitInterval} (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real
        {M | ∀ ρ γ, IsShreddingOf M ρ γ → (partOneReconstruct n (p n : ℝ) ρ γ).isSome})
      Filter.atTop (nhds 1) := by
  have heq : ∀ n : ℕ,
      {M : Matrix (Fin n) (Fin n) (Fin 2) |
        ∀ ρ γ, IsShreddingOf M ρ γ → (partOneReconstruct n (p n : ℝ) ρ γ).isSome} =
        {M | TerminatesAtStepOne n (p n : ℝ) M} := fun n ↦ by
    ext M
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ (partOneReconstruct_isSome_iff (p n : ℝ) (isShreddingOf_self M)).mp
        (h _ _ (isShreddingOf_self M)),
      fun ht _ _ hs ↦ (partOneReconstruct_isSome_iff (p n : ℝ) hs).mpr ht⟩
  simp_rw [heq]
  exact tendsto_terminatesAtStepOne hε hp_lb hp_ub

/-- High-probability unique reconstructibility at the algorithm's threshold
`16 * (1 + ε) * (log n)^2 / (n * (log (log n))^2) ≤ p n ≤ 1 / 2`. -/
theorem tendsto_isUniquelyReconstructible_of_algThreshold {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (bernoulliMatrixMeasure n (p n)).real {M | IsUniquelyReconstructible M})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_terminatesAtStepOne hε hp_lb hp_ub)
    tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  exact measureReal_mono (fun _ h ↦ isUniquelyReconstructible_of_terminatesAtStepOne h)
    (measure_ne_top _ _)

end StepOneTermination

/-! ### Divergence of expected step-two permutation count (Theorem `\label{alg}`, Part 2) -/

section ExpectedPermCountRefutation

/-- Non-asymptotic lower bound on the expected number of step-two candidate permutations: whenever
`p ≤ 1 / 2` and `16 ≤ n * p`, the all-columns-below-mean event yields
`binomialLowerTailConst ^ n * n! ≤ E[stepTwoPermCount n p M]`. -/
theorem expected_stepTwoPermCount_ge {n : ℕ} {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) :
    binomialLowerTailConst ^ n * (n ! : ℝ) ≤
      ∫ M, (stepTwoPermCount n (p : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n p) := by
  let μ := bernoulliMatrixMeasure n p
  let E : Set (Matrix (Fin n) (Fin n) (Fin 2)) :=
    {M | ∀ c : Fin n, binaryWeight (colVec M c) < ⌊(n : ℝ) * p⌋₊}
  have hpt : ∀ M : Matrix (Fin n) (Fin n) (Fin 2),
      E.indicator (fun _ ↦ (n ! : ℝ)) M ≤ (stepTwoPermCount n (p : ℝ) M : ℝ) := fun M ↦ by
    by_cases hM : M ∈ E
    · rw [Set.indicator_of_mem hM]
      have hempty : ∀ c : Fin n, binaryWeight (colVec M c) ∉ weightWindow n (p : ℝ) :=
        fun c hc ↦ by
          rw [mem_weightWindow_iff] at hc
          exact absurd (hM c) (not_lt.mpr hc.1)
      rw [stepTwoPermCount_eq_factorial_of_empty_window hempty]
    · rw [Set.indicator_of_notMem hM]
      exact Nat.cast_nonneg _
  have hint : μ.real E * (n ! : ℝ) ≤ ∫ M, (stepTwoPermCount n (p : ℝ) M : ℝ) ∂μ := by
    have h1 := integral_mono (Integrable.of_finite (μ := μ)) (Integrable.of_finite (μ := μ)) hpt
    rw [integral_indicator_const _ .of_discrete, smul_eq_mul] at h1
    exact h1
  have hE_eq : μ.real E = (Bin(n, p).real {k : ℕ | k < ⌊(n : ℝ) * p⌋₊}) ^ n := by
    let s : Set ℕ := {k : ℕ | k < ⌊(n : ℝ) * p⌋₊}
    have hset : E = ⋂ c ∈ (Finset.univ : Finset (Fin n)),
        (fun M : Matrix (Fin n) (Fin n) (Fin 2) ↦ binaryWeight (colVec M c)) ⁻¹' s := by
      ext M
      simp [E, s]
    rw [hset, measureReal_def,
      (iIndepFun_colWeight_bernoulliMatrixMeasure n p).measure_inter_preimage_eq_mul Finset.univ
        (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod]
    trans ∏ _c : Fin n, Bin(n, p).real s
    · exact Finset.prod_congr rfl fun c _ ↦ by
        rw [← measureReal_def, ← map_measureReal_apply .of_discrete .of_discrete,
          (hasLaw_colWeight_bernoulliMatrixMeasure n p c).map_eq]
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprob_ge : binomialLowerTailConst ^ n ≤ μ.real E := by
    rw [hE_eq]
    exact pow_le_pow_left₀ binomialLowerTailConst_pos.le (binomial_real_lt_floor_ge hp hnp) n
  exact (mul_le_mul_of_nonneg_right hprob_ge (Nat.cast_nonneg _)).trans hint

/-- Divergence of the expected step-two permutation count under minimal growth: for any sequence
`p : ℕ → unitInterval` eventually satisfying `p n ≤ 1 / 2` and `16 ≤ n * p n`,
`E[stepTwoPermCount n (p n) M] → +∞` as `n → ∞`. -/
theorem tendsto_expected_stepTwoPermCount_atTop_of_eventually_ge {p : ℕ → unitInterval}
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2)
    (hnp : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ (n : ℝ) * (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ M, (stepTwoPermCount n (p n : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n (p n)))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  let N₀ : ℕ := ⌈2 * Real.exp 1 / binomialLowerTailConst⌉₊ + 1
  filter_upwards [hp_ub, hnp, Filter.eventually_ge_atTop N₀] with n hub h16 hn
  have hN₀ : 2 * Real.exp 1 / binomialLowerTailConst ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (show ⌈2 * Real.exp 1 / binomialLowerTailConst⌉₊ ≤ n by omega))
  have hbase_ge : (2 : ℝ) ≤ binomialLowerTailConst * ((n : ℝ) / Real.exp 1) := by
    have hmul := (div_le_iff₀ binomialLowerTailConst_pos).mp hN₀
    rw [mul_div_assoc', le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hfac_ge : ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hsq : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [Real.two_le_pi])
    exact (one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans (Stirling.le_factorial_stirling n))
  calc
    (2 : ℝ) ^ n ≤ (binomialLowerTailConst * ((n : ℝ) / Real.exp 1)) ^ n :=
      pow_le_pow_left₀ (by norm_num) hbase_ge n
    _ = binomialLowerTailConst ^ n * ((n : ℝ) / Real.exp 1) ^ n := mul_pow _ _ n
    _ ≤ binomialLowerTailConst ^ n * (n ! : ℝ) :=
      mul_le_mul_of_nonneg_left hfac_ge (pow_nonneg binomialLowerTailConst_pos.le n)
    _ ≤ ∫ M, (stepTwoPermCount n (p n : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n (p n)) :=
      expected_stepTwoPermCount_ge hub h16

/-- Divergence of the expected step-two permutation count at the threshold of Theorem `\label{alg}`,
Part 2: for any `ε > 0` and any sequence `p : ℕ → unitInterval` eventually satisfying `p n ≤ 1 / 2`
and `36 * (1 + ε) * (log n)^2 / (n * (log (log n))^2) ≤ p n`,
`E[stepTwoPermCount n (p n) M] → +∞` as `n → ∞`. -/
theorem tendsto_expected_stepTwoPermCount_atTop {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      36 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫ M, (stepTwoPermCount n (p n : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n (p n)))
      Filter.atTop Filter.atTop := by
  have hp_lb16 : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ) := by
    filter_upwards [hp_lb] with n hlb
    refine le_trans ?_ hlb
    have hmul := mul_le_mul_of_nonneg_right (show 16 * (1 + ε) ≤ 36 * (1 + ε) by linarith)
      (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2))
    simpa [mul_div_assoc] using hmul
  exact tendsto_expected_stepTwoPermCount_atTop_of_eventually_ge hp_ub
    ((tendsto_mul_atTop_of_algThreshold hε hp_lb16).eventually_ge_atTop 16)

/-- Refutation of Theorem `\label{alg}`, Part 2: for every `ε > 0` and every sequence
`p : ℕ → unitInterval` eventually satisfying `p n ≤ 1 / 2` and
`36 * (1 + ε) * (log n)^2 / (n * (log (log n))^2) ≤ p n`, the expected step-two permutation count
fails to converge to `1`. -/
theorem not_tendsto_expected_stepTwoPermCount_one {ε : ℝ} {p : ℕ → unitInterval}
    (hε : 0 < ε)
    (hp_lb : ∀ᶠ n : ℕ in Filter.atTop,
      36 * (1 + ε) * (Real.log n) ^ 2 / ((n : ℝ) * (Real.log (Real.log n)) ^ 2) ≤ (p n : ℝ))
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    ¬ Filter.Tendsto
        (fun n : ℕ ↦
          ∫ M, (stepTwoPermCount n (p n : ℝ) M : ℝ) ∂(bernoulliMatrixMeasure n (p n)))
        Filter.atTop (nhds 1) :=
  not_tendsto_nhds_of_tendsto_atTop (tendsto_expected_stepTwoPermCount_atTop hε hp_lb hp_ub) 1

end ExpectedPermCountRefutation

/-! ### Global unique reconstructibility threshold (Theorem `\label{thresh}`) -/

section UniqueReconstructibilityThreshold

/-- Theorem `\label{thresh}` (failure-probability form): whenever `ε > 0` and eventually
`(2 + ε) * log n / n ≤ p n ≤ 1 / 2`, the probability that a random binary matrix fails to be
uniquely reconstructible converges to `0`. -/
theorem tendsto_not_isUniquelyReconstructible {ε : ℝ} (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M})
      Filter.atTop (nhds 0) := by
  let l (n : ℕ) : ℝ :=
    (33 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)
  let u (n : ℕ) : ℝ :=
    17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)
  let p₁ (n : ℕ) : unitInterval :=
    if h : 0 ≤ u n ∧ u n ≤ 1 then
      if (p n : ℝ) ≤ u n then p n else ⟨u n, h.1, h.2⟩
    else p n
  let p₂ (n : ℕ) : unitInterval :=
    if h : 0 ≤ l n ∧ l n ≤ 1 then
      if l n ≤ (p n : ℝ) then p n else ⟨l n, h.1, h.2⟩
    else p n
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u, mul_div_assoc] using tendsto_log_sq_div_mul_log_log_sq_zero.const_mul (17 : ℝ)
  have hlow_l : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ l n := by
    filter_upwards [Filter.eventually_ge_atTop 2, tendsto_log_nat_atTop.eventually_ge_atTop 0,
      tendsto_log_div_log_log_sq_atTop.eventually_ge_atTop ((2 + ε) / (33 / 2 : ℝ))] with
        n hn2 hlog hratio
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (2 + ε) ≤ (33 / 2 : ℝ) *
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) := by
      rwa [div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 2), mul_comm] at hratio
    calc
      (2 + ε) * Real.log (n : ℝ) / (n : ℝ)
        = (2 + ε) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      _ ≤ (33 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) *
            (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg hlog hn_pos.le)
      _ = l n := by simp only [l]; ring
  have hlu : ∀ n : ℕ, l n ≤ u n := fun n ↦ by
    have hbase : 0 ≤ (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) := by
      positivity
    simpa [l, u, mul_div_assoc] using
      mul_le_mul_of_nonneg_right (by norm_num : (33 / 2 : ℝ) ≤ 17) hbase
  have hp₁_low : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p₁ n : ℝ) := by
    filter_upwards [hp_low, hlow_l,
      hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 2] with n hpl hll hu1 hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hu_nn : 0 ≤ u n := by simp only [u]; positivity
    have hcond : 0 ≤ u n ∧ u n ≤ 1 := ⟨hu_nn, hu1.le⟩
    dsimp only [p₁]
    rw [dite_eq_left hcond]
    split_ifs
    · exact hpl
    · exact hll.trans (hlu n)
  have hp₁_high : ∀ᶠ n : ℕ in Filter.atTop, (p₁ n : ℝ) ≤ u n := by
    filter_upwards [hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hu1
    have hu_nn : 0 ≤ u n := by simp only [u]; positivity
    dsimp only [p₁]
    rw [dite_eq_left ⟨hu_nn, hu1.le⟩]
    split_ifs with hp
    · exact hp
    · exact le_rfl
  have hp₂_low : ∀ᶠ n : ℕ in Filter.atTop,
      16 * (1 + (1 / 32 : ℝ)) * (Real.log (n : ℝ)) ^ 2 /
          ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ (p₂ n : ℝ) := by
    filter_upwards [hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hu1
    have hl_nn : 0 ≤ l n := by simp only [l]; positivity
    have hl_le : l n ≤ 1 := (hlu n).trans hu1.le
    have h33 : 16 * (1 + (1 / 32 : ℝ)) * (Real.log (n : ℝ)) ^ 2 /
        ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2) = l n := by
      simp only [l]; ring
    rw [h33]
    dsimp only [p₂]
    rw [dite_eq_left ⟨hl_nn, hl_le⟩]
    split_ifs with hp
    · exact hp
    · exact le_rfl
  have hp₂_high : ∀ᶠ n : ℕ in Filter.atTop, (p₂ n : ℝ) ≤ 1 / 2 := by
    filter_upwards [hp_high,
      hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hph hu2
    have hl_nn : 0 ≤ l n := by simp only [l]; positivity
    have hl_le : l n ≤ 1 := (hlu n).trans (hu2.le.trans (by norm_num))
    dsimp only [p₂]
    rw [dite_eq_left ⟨hl_nn, hl_le⟩]
    split_ifs
    · exact hph
    · exact (hlu n).trans hu2.le
  have hF₁ : Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p₁ n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M})
      Filter.atTop (nhds 0) :=
    tendsto_not_isUniquelyReconstructible_of_le_upper hε p₁ hp₁_low hp₁_high
  have hF₂ : Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p₂ n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M})
      Filter.atTop (nhds 0) := by
    have hcompl : ∀ n : ℕ,
        (bernoulliMatrixMeasure n (p₂ n)).real
            {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} =
          1 - (bernoulliMatrixMeasure n (p₂ n)).real
            {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M} := fun n ↦ by
      have h := probReal_compl_eq_one_sub (μ := bernoulliMatrixMeasure n (p₂ n))
        (s := {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M}) .of_discrete
      have hset : ({M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M})ᶜ =
          {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} := rfl
      rw [hset] at h
      exact h
    simp_rw [hcompl]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_isUniquelyReconstructible_of_algThreshold (by norm_num : (0 : ℝ) < 1 / 32)
        hp₂_low hp₂_high)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hF₁.max hF₂)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hu_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hu1
  have hu_nn : 0 ≤ u n := by simp only [u]; positivity
  have hl_nn : 0 ≤ l n := by simp only [l]; positivity
  have hl_le : l n ≤ 1 := (hlu n).trans hu1.le
  rcases le_or_gt (p n : ℝ) (u n) with hpu | hup
  · have hp₁_eq : p₁ n = p n := by
      dsimp only [p₁]
      rw [dite_eq_left ⟨hu_nn, hu1.le⟩, ite_eq_left hpu]
    rw [← hp₁_eq]
    exact le_max_left _ _
  · have hp₂_eq : p₂ n = p n := by
      dsimp only [p₂]
      rw [dite_eq_left ⟨hl_nn, hl_le⟩, ite_eq_left ((hlu n).trans hup.le)]
    rw [← hp₂_eq]
    exact le_max_right _ _

/-- Theorem `\label{thresh}`: for every `ε > 0` and every sequence `p : ℕ → unitInterval`
eventually satisfying `(2 + ε) * log n / n ≤ p n ≤ 1 / 2`, a random `n × n` binary matrix is
uniquely reconstructible with probability converging to `1` as `n → ∞`. -/
theorem tendsto_isUniquelyReconstructible {ε : ℝ} (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M})
      Filter.atTop (nhds 1) := by
  have hcompl : ∀ n : ℕ,
      (bernoulliMatrixMeasure n (p n)).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M} =
        1 - (bernoulliMatrixMeasure n (p n)).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} := fun n ↦ by
    have h := probReal_compl_eq_one_sub (μ := bernoulliMatrixMeasure n (p n))
      (s := {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M}) .of_discrete
    have hset : ({M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M})ᶜ =
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} := rfl
    rw [hset] at h
    linarith
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub (tendsto_not_isUniquelyReconstructible hε p hp_low hp_high)

/-- Theorem `\label{thresh}` in the exact `2 * (1 + ε) * log n / n` parameterization of the
statement: for every `ε > 0` and every sequence `p : ℕ → unitInterval` eventually satisfying
`2 * (1 + ε) * log n / n ≤ p n ≤ 1 / 2`, `P(IsUniquelyReconstructible M) → 1`. -/
theorem tendsto_isUniquelyReconstructible_two_mul {ε : ℝ} (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (1 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2) :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M})
      Filter.atTop (nhds 1) := by
  refine tendsto_isUniquelyReconstructible (show 0 < 2 * ε by positivity) p ?_ hp_high
  filter_upwards [hp_low] with n hn
  simpa only [show (2 + 2 * ε : ℝ) = 2 * (1 + ε) by ring] using hn

end UniqueReconstructibilityThreshold

end Papers.arxiv_2310_16715
