module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import Papers.arxiv_2311_08102.MultiIndexMoments
public import Papers.arxiv_2311_08102.TimePowerSeries

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul

/-!
# Mixed Moments of the Three-Dimensional Symmetric Markov Random Flight

Coordinate moment integrability, multi-index mixed-moment function `μ_q(t)` and characteristic
differentiation formula, vanishing of odd-total-order and first three-dimensional mixed moments,
sixth-order operator `𝒟`, explicit three-dimensional `γ_1..γ_8` and `𝒟 γ_1..𝒟 γ_8` evaluations,
exact power series and `o(t^7)` asymptotics for `μ_{(2,2,2)}(t)`, quantitative numerical bounds at
`(c, λ, t) = (3, 5, 0.3)`, and an intended-domain witness for A. D. Kolesnik (`arXiv:2311.08102v1`).

## Main declarations

* `integrable_abs_coord_pow_markovRandomFlight`, `integrable_abs_coord_pow_markovRandomFlightLaw`,
  `markovFlightMixedMoment`, `markovFlightMixedMoment_eq_integral_law`,
  `ofReal_markovFlightMixedMoment_eq`, `markovFlightMixedMoment_eq_of_sum_eq_two_mul`.
* `iteratedPartialDeriv_one_fin3_timeSeriesCoeff`,
  `iteratedPartialDeriv_one_fin3_markovFlightCharFun`,
  `markovFlightMixedMoment_eq_zero_of_odd_sum`, `markovFlightMixedMoment_three_first`.
* `secondMixedMomentOp`, `timeSeriesCoeff_fin3_one`..`timeSeriesCoeff_fin3_eight`,
  `coeff_three_timeSeriesPoly_eq_zero_of_le_six`, `coeff_three_timeSeriesPoly_fin3_seven`,
  `coeff_three_timeSeriesPoly_fin3_eight`, `secondMixedMomentOp_timeSeriesCoeff_eq_zero_of_le_six`,
  `secondMixedMomentOp_timeSeriesCoeff_seven`, `secondMixedMomentOp_timeSeriesCoeff_eight`,
  `markovFlightCharFun_fin3_eight_term_expansion`, `markovFlightCharFun_fin3_eight_term_isLittleO`.
* `secondMixedMomentOp_markovFlightCharFun`, `markovFlightMixedMoment_three_second_eq_tsum`,
  `secondMixedMomentApprox`, `abs_markovFlightMixedMoment_three_second_sub_approx_le`,
  `markovFlightMixedMoment_three_second_isLittleO`,
  `exp_mul_markovFlightMixedMoment_three_second_isLittleO`,
  `abs_secondMixedMomentApprox_remark7_lt`, `exp_neg_mul_pow_eight_remark7_lt`,
  `abs_markovFlightMixedMoment_three_second_remark7_le`,
  `intended_domain_markovFlight_mixedMoments_fin3`.

## Source correspondence

* `main.tex` (`arXiv:2311.08102v1`), Section 5:
  * Finite moments & `\label{eq019}` (L811–823): `integrable_abs_coord_pow_markovRandomFlight`,
    `markovFlightMixedMoment`, `ofReal_markovFlightMixedMoment_eq`,
    `markovFlightMixedMoment_eq_of_sum_eq_two_mul`.
  * Operator `𝒟` & norm powers (`\label{eq28}`, `\label{eq29}`, `\label{eq31}`):
    `secondMixedMomentOp`, `secondMixedMomentOp_sum_sq_pow`, `secondMixedMomentOp_norm_pow_two_mul`,
    `secondMixedMomentOp_eval_norm_sq` (with `MultiIndexMoments.lean`).
  * First mixed moment (`\label{eq30}`, Theorem 3 `\label{eq35}`):
    `iteratedPartialDeriv_one_fin3_timeSeriesCoeff`,
    `iteratedPartialDeriv_one_fin3_markovFlightCharFun`, `markovFlightMixedMoment_three_first`.
  * Eight-term expansion (`\label{eq32}`), 3D `γ_1..γ_8` (`\label{eq33}`), and `𝒟 γ_n` (L885–918):
    `markovFlightCharFun_fin3_eight_term_isLittleO`,
    `timeSeriesCoeff_fin3_one`..`timeSeriesCoeff_fin3_eight`,
    `secondMixedMomentOp_timeSeriesCoeff_eq_zero_of_le_six`,
    `secondMixedMomentOp_timeSeriesCoeff_seven`, `secondMixedMomentOp_timeSeriesCoeff_eight`.
  * Second mixed moment (`\label{eq34}`, Theorem 3 `\label{eq36}`, Remark 7, L920–955):
    `secondMixedMomentOp_markovFlightCharFun_isLittleO`,
    `markovFlightMixedMoment_three_second_isLittleO`, `abs_secondMixedMomentApprox_remark7_lt`,
    `abs_markovFlightMixedMoment_three_second_remark7_le`,
    `intended_domain_markovFlight_mixedMoments_fin3`.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_08102

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Nat Polynomial Real RealInnerProductSpace Topology

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### 1. Finite coordinate moments, mixed-moment function, and characteristic-function formula -/
section FiniteMomentsAndCharFun

private lemma law_compl_closedBall_eq_zero {m : ℕ} (hm : 1 ≤ m) {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    markovRandomFlightLaw m c lam t (Metric.closedBall 0 (c * t))ᶜ = 0 := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  rw [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top _ _),
    markovRandomFlightLaw_closedBall hm hc hlam ht, measure_univ, tsub_self]
/-- Coordinate moments `|x j| ^ k` are integrable under `markovRandomFlightLaw m c lam t` (`1 ≤ m`,
`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem integrable_abs_coord_pow_markovRandomFlightLaw {m : ℕ} (hm : 1 ≤ m) {c lam t : ℝ}
    (hc : 0 ≤ c) (hlam : 0 < lam) (ht : 0 ≤ t) (j : Fin m) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ |x j| ^ k)
      (markovRandomFlightLaw m c lam t) := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  exact integrable_abs_coord_pow_of_measure_compl_closedBall_eq_zero
    (law_compl_closedBall_eq_zero hm hc hlam ht) j k
/-- Sample-space coordinate moments `|markovRandomFlight m c t ω j| ^ k` are integrable (`1 ≤ m`,
`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem integrable_abs_coord_pow_markovRandomFlight {m : ℕ} (hm : 1 ≤ m) {c lam t : ℝ}
    (hc : 0 ≤ c) (hlam : 0 < lam) (ht : 0 ≤ t) (j : Fin m) (k : ℕ) :
    Integrable (fun ω : MarkovFlightSampleSpace m ↦ |markovRandomFlight m c t ω j| ^ k)
      (markovFlightSampleMeasure m lam) := by
  have hlaw := integrable_abs_coord_pow_markovRandomFlightLaw hm hc hlam ht j k
  have hcont : Continuous (fun x : Euc m ↦ |x j| ^ k) := by
    change Continuous (fun x ↦ |EuclideanSpace.proj j x| ^ k); fun_prop
  rw [markovRandomFlightLaw_def] at hlaw
  exact (integrable_map_measure hcont.aestronglyMeasurable
    (measurable_markovRandomFlight m c t).aemeasurable).mp hlaw

/-- Mixed-moment function `μ_q(t) = ∫ ω, (∏ j, X_j(t)(ω) ^ (q j)) ∂P` of the `m`-dimensional
symmetric Markov random flight with speed `c` and switching rate `lam` at time `t`. -/
def markovFlightMixedMoment (m : ℕ) (c lam : ℝ) (q : Fin m → ℕ) (t : ℝ) : ℝ :=
  ∫ ω : MarkovFlightSampleSpace m,
    (∏ j : Fin m, (markovRandomFlight m c t ω j) ^ q j) ∂markovFlightSampleMeasure m lam
/-- Definitional equation for `markovFlightMixedMoment`. -/
theorem markovFlightMixedMoment_def (m : ℕ) (c lam : ℝ) (q : Fin m → ℕ) (t : ℝ) :
    markovFlightMixedMoment m c lam q t = ∫ ω : MarkovFlightSampleSpace m,
      (∏ j : Fin m, (markovRandomFlight m c t ω j) ^ q j) ∂markovFlightSampleMeasure m lam := by
  rfl
/-- Law-integral representation of `markovFlightMixedMoment`. -/
theorem markovFlightMixedMoment_eq_integral_law (m : ℕ) (c lam : ℝ) (q : Fin m → ℕ) (t : ℝ) :
    markovFlightMixedMoment m c lam q t = ∫ x : EuclideanSpace ℝ (Fin m), (∏ j : Fin m, (x j) ^ q j)
      ∂markovRandomFlightLaw m c lam t := by
  have hcont : Continuous (fun x : Euc m ↦ ∏ j : Fin m, (x j) ^ q j) := by
    change Continuous (fun x ↦ ∏ j ∈ Finset.univ, (EuclideanSpace.proj j x) ^ q j); fun_prop
  rw [markovFlightMixedMoment_def, markovRandomFlightLaw_def,
    integral_map (measurable_markovRandomFlight m c t).aemeasurable hcont.aestronglyMeasurable]

private lemma contDiff_markovFlightCharFun_freq {m : ℕ} (hm : 1 ≤ m) {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α : Euc m ↦ markovFlightCharFun m c lam α t) := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  rw [funext fun α ↦ markovFlightCharFun_def m c lam α t]
  exact Complex.reCLM.contDiff.comp (contDiff_charFun_of_measure_compl_closedBall_eq_zero
    (law_compl_closedBall_eq_zero hm hc hlam ht))
private lemma ofReal_mixedMoment_eq_ofReal_deriv {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (q : Fin m → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((markovFlightMixedMoment m c lam q t : ℝ) : ℂ) = (-Complex.I) ^ (∑ j : Fin m, q j) *
      Complex.ofReal (iteratedPartialDeriv q (fun α ↦ markovFlightCharFun m c lam α t) 0) := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  rw [markovFlightMixedMoment_eq_integral_law]
  exact ofReal_integral_prod_pow_eq_of_real_charFun (law_compl_closedBall_eq_zero hm hc hlam ht)
    (fun α ↦ ofReal_markovFlightCharFun m c lam α t) q
/-- Complex-valued characteristic-function partial-derivative formula for `markovFlightMixedMoment`
(`1 ≤ m`, `0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem ofReal_markovFlightMixedMoment_eq {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (q : Fin m → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((markovFlightMixedMoment m c lam q t : ℝ) : ℂ) = (-Complex.I) ^ (∑ j : Fin m, q j) *
      iteratedPartialDeriv q (fun α ↦ (markovFlightCharFun m c lam α t : ℂ)) 0 := by
  have hle : ((∑ j : Fin m, q j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)).le
  rw [ofReal_mixedMoment_eq_ofReal_deriv hm hc hlam q ht,
    ← iteratedPartialDeriv_ofReal (contDiff_markovFlightCharFun_freq hm hc hlam ht) hle 0]
/-- Real-valued characteristic-function partial-derivative formula for `markovFlightMixedMoment`
when `∑ j, q j = 2 * k` is even (`1 ≤ m`, `0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightMixedMoment_eq_of_sum_eq_two_mul {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 < lam) {q : Fin m → ℕ} {k : ℕ} (hq : ∑ j : Fin m, q j = 2 * k)
    {t : ℝ} (ht : 0 ≤ t) : markovFlightMixedMoment m c lam q t =
      (-1 : ℝ) ^ k * iteratedPartialDeriv q (fun α ↦ markovFlightCharFun m c lam α t) 0 := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  rw [markovFlightMixedMoment_eq_integral_law]
  exact integral_prod_pow_eq_of_real_charFun (law_compl_closedBall_eq_zero hm hc hlam ht)
    (fun α ↦ ofReal_markovFlightCharFun m c lam α t) hq

end FiniteMomentsAndCharFun

/-! ### 2. Vanishing of odd-total-order and first three-dimensional mixed moments -/
section FirstMixedMoment

/-- Vanishing of `∂^3 / (∂α_1 ∂α_2 ∂α_3)` at `0` on `timeSeriesCoeff 3 c lam · n`. -/
theorem iteratedPartialDeriv_one_fin3_timeSeriesCoeff (c lam : ℝ) (n : ℕ) :
    iteratedPartialDeriv (fun _ : Fin 3 ↦ 1)
      (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α n) 0 = 0 := by
  simp_rw [← eval_timeSeriesPoly]; exact iteratedPartialDeriv_one_fin3_eval_norm_sq _
private lemma mixedMoment_and_deriv_eq_zero_of_odd_sum {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 < lam) {q : Fin m → ℕ} (hq : Odd (∑ j : Fin m, q j)) {t : ℝ}
    (ht : 0 ≤ t) : markovFlightMixedMoment m c lam q t = 0 ∧
      iteratedPartialDeriv q (fun α ↦ markovFlightCharFun m c lam α t) 0 = 0 := by
  obtain ⟨k, hk⟩ := hq
  set d : ℝ := iteratedPartialDeriv q (fun α ↦ markovFlightCharFun m c lam α t) 0
  have hrel := ofReal_mixedMoment_eq_ofReal_deriv hm hc hlam q ht
  have hI : (-Complex.I) ^ (∑ j : Fin m, q j) * Complex.ofReal d =
      Complex.ofReal ((-1 : ℝ) ^ (k + 1) * d) * Complex.I := by
    rw [hk, pow_add, pow_one, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp [sq], pow_succ]
    push_cast; ring
  rw [hI] at hrel; have h0 := congrArg Complex.im hrel
  rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, zero_mul, add_zero] at h0
  have hd : d = 0 := (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ (by norm_num))
  rw [hd, mul_zero, Complex.ofReal_zero, zero_mul] at hrel; exact ⟨Complex.ofReal_inj.mp hrel, hd⟩
/-- Every mixed moment of odd total order `∑ j, q j` vanishes (`1 ≤ m`, `0 ≤ c`, `0 < lam`,
`0 ≤ t`). -/
theorem markovFlightMixedMoment_eq_zero_of_odd_sum {m : ℕ} (hm : 1 ≤ m) {c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 < lam) {q : Fin m → ℕ} (hq : Odd (∑ j : Fin m, q j)) {t : ℝ}
    (ht : 0 ≤ t) : markovFlightMixedMoment m c lam q t = 0 :=
  (mixedMoment_and_deriv_eq_zero_of_odd_sum hm hc hlam hq ht).1
/-- Vanishing of `∂^3 / (∂α_1 ∂α_2 ∂α_3)` at `0` of `markovFlightCharFun 3 c lam · t` (`0 ≤ c`,
`0 < lam`, `0 ≤ t`). -/
theorem iteratedPartialDeriv_one_fin3_markovFlightCharFun {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    iteratedPartialDeriv (fun _ : Fin 3 ↦ 1)
      (fun α : EuclideanSpace ℝ (Fin 3) ↦ markovFlightCharFun 3 c lam α t) 0 = 0 :=
  (mixedMoment_and_deriv_eq_zero_of_odd_sum (by omega) hc hlam (by decide) ht).2
/-- Exact vanishing `μ_{(1,1,1)}(t) = 0` of the first mixed moment of the three-dimensional
symmetric Markov random flight (`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightMixedMoment_three_first {c lam t : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (ht : 0 ≤ t) : markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 1) t = 0 :=
  markovFlightMixedMoment_eq_zero_of_odd_sum (by omega) hc hlam (by decide) ht

end FirstMixedMoment

/-! ### 3. Three-dimensional operator `𝒟`, explicit `γ_1..γ_8`, and eight-term expansion -/
section ThreeDimCoefficients

/-- Sixth-order differential evaluation operator `𝒟 f = (∂^6 f / ∂α_1^2 ∂α_2^2 ∂α_3^2)(0)` on
`EuclideanSpace ℝ (Fin 3)`. -/
def secondMixedMomentOp (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  iteratedPartialDeriv (fun _ : Fin 3 ↦ 2) f 0
/-- Definitional equation for `secondMixedMomentOp`. -/
theorem secondMixedMomentOp_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    secondMixedMomentOp f = iteratedPartialDeriv (fun _ : Fin 3 ↦ 2) f 0 := by rfl
/-- Action of `secondMixedMomentOp` on `(∑ i : Fin 3, (α i) ^ 2) ^ n`, giving `(6‼ : ℝ)` at `n = 3`
and `0` otherwise. -/
theorem secondMixedMomentOp_sum_sq_pow (n : ℕ) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ (∑ i : Fin 3, (α i) ^ 2) ^ n) =
      if n = 3 then ((6‼ : ℕ) : ℝ) else 0 := iteratedPartialDeriv_two_fin3_sum_sq_pow n
/-- Action of `secondMixedMomentOp` on `‖α‖ ^ (2 * n)`, giving `48` at `n = 3` and `0` otherwise. -/
theorem secondMixedMomentOp_norm_pow_two_mul (n : ℕ) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ ‖α‖ ^ (2 * n)) =
      if n = 3 then 48 else 0 := iteratedPartialDeriv_two_fin3_norm_pow_two_mul n
/-- Applying `secondMixedMomentOp` to `P.eval (‖α‖ ^ 2)` yields `48 * P.coeff 3`. -/
theorem secondMixedMomentOp_eval_norm_sq (P : Polynomial ℝ) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ P.eval (‖α‖ ^ 2)) = 48 * P.coeff 3 :=
  iteratedPartialDeriv_two_fin3_eval_norm_sq P
/-- Expresses `μ_{(2,2,2)}(t)` in three dimensions as
`-secondMixedMomentOp (markovFlightCharFun 3 c lam · t)` (`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightMixedMoment_three_second_eq_neg_secondMixedMomentOp {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) : markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t =
      -secondMixedMomentOp (fun α ↦ markovFlightCharFun 3 c lam α t) := by
  rw [markovFlightMixedMoment_eq_of_sum_eq_two_mul (by omega) hc hlam
    (k := 3) (by decide : ∑ _ : Fin 3, 2 = 2 * 3) ht, secondMixedMomentOp_def]; ring

/-- Three-dimensional evaluation `γ_1(α) = 1`. -/
theorem timeSeriesCoeff_fin3_one (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 1 = 1 := timeSeriesCoeff_one 3 c lam α
/-- Three-dimensional evaluation `γ_2(α) = lam`. -/
theorem timeSeriesCoeff_fin3_two (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 2 = lam := timeSeriesCoeff_two 3 c lam α
/-- Three-dimensional evaluation `γ_3(α) = lam ^ 2 - (1 / 3) * (c * ‖α‖) ^ 2`. -/
theorem timeSeriesCoeff_fin3_three (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 3 = lam ^ 2 - 1 / 3 * (c * ‖α‖) ^ 2 := by
  rw [timeSeriesCoeff_three (by omega : 1 ≤ 3)]; norm_num
/-- Three-dimensional evaluation `γ_4(α) = lam ^ 3 - lam * (2 / 3) * (c * ‖α‖) ^ 2`. -/
theorem timeSeriesCoeff_fin3_four (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 4 = lam ^ 3 - lam * (2 / 3) * (c * ‖α‖) ^ 2 := by
  rw [timeSeriesCoeff_four (by omega : 1 ≤ 3)]; norm_num
/-- Three-dimensional evaluation `γ_5(α) = lam ^ 4 - lam ^ 2 * (c * ‖α‖) ^ 2 + 1 / 5 * (c * ‖α‖)^4`.
-/
theorem timeSeriesCoeff_fin3_five (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 5 = lam ^ 4 - lam ^ 2 * (c * ‖α‖) ^ 2 + 1 / 5 * (c * ‖α‖) ^ 4 := by
  rw [timeSeriesCoeff_five (by omega : 1 ≤ 3)]; push_cast; ring
/-- Three-dimensional evaluation `γ_6(α)`. -/
theorem timeSeriesCoeff_fin3_six (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 6 =
      lam ^ 5 - lam ^ 3 * (4 / 3) * (c * ‖α‖) ^ 2 + lam * (23 / 45) * (c * ‖α‖) ^ 4 := by
  rw [timeSeriesCoeff_six (by omega : 1 ≤ 3)]; push_cast; ring
/-- Three-dimensional evaluation `γ_7(α)`. -/
theorem timeSeriesCoeff_fin3_seven (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 7 = lam ^ 6 - lam ^ 4 * (5 / 3) * (c * ‖α‖) ^ 2 +
      lam ^ 2 * (14 / 15) * (c * ‖α‖) ^ 4 - 1 / 7 * (c * ‖α‖) ^ 6 := by
  rw [timeSeriesCoeff_seven (by omega : 1 ≤ 3)]; push_cast; ring
/-- Three-dimensional evaluation `γ_8(α)`. -/
theorem timeSeriesCoeff_fin3_eight (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    timeSeriesCoeff 3 c lam α 8 = lam ^ 7 - 2 * lam ^ 5 * (c * ‖α‖) ^ 2 +
      lam ^ 3 * (22 / 15) * (c * ‖α‖) ^ 4 - lam * (44 / 105) * (c * ‖α‖) ^ 6 := by
  rw [timeSeriesCoeff_eight (by omega : 1 ≤ 3)]; push_cast; ring

/-- Cubic coefficient `(timeSeriesPoly m c lam n).coeff 3` vanishes for all `n ≤ 6`. -/
theorem coeff_three_timeSeriesPoly_eq_zero_of_le_six (m : ℕ) (c lam : ℝ) {n : ℕ} (hn : n ≤ 6) :
    (timeSeriesPoly m c lam n).coeff 3 = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [timeSeriesPoly_def]
  exact coeff_quotientRecurrencePoly_eq_zero_of_lt lam (timeBaseWeight m c) (by omega) (by omega)
private lemma ascPochhammer_two_eval' (x : ℝ) : (ascPochhammer ℝ 2).eval x = x * (x + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
private lemma ascPochhammer_three_eval' (x : ℝ) :
    (ascPochhammer ℝ 3).eval x = x * (x + 1) * (x + 2) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_two_eval']
  push_cast; ring
private lemma timeBaseWeight_fin3_eval (c : ℝ) :
    timeBaseWeight 3 c 1 = -(1 / 3) * c ^ 2 ∧ timeBaseWeight 3 c 2 = 1 / 5 * c ^ 4 ∧
      timeBaseWeight 3 c 3 = -(1 / 7) * c ^ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [timeBaseWeight_def, ascPochhammer_one, Polynomial.eval_X, Polynomial.eval_X]; norm_num
  · rw [timeBaseWeight_def, ascPochhammer_two_eval', ascPochhammer_two_eval']; norm_num
  · rw [timeBaseWeight_def, ascPochhammer_three_eval', ascPochhammer_three_eval']; norm_num
/-- Cubic coefficient `(timeSeriesPoly 3 c lam 7).coeff 3 = -c ^ 6 / 7`. -/
theorem coeff_three_timeSeriesPoly_fin3_seven (c lam : ℝ) :
    (timeSeriesPoly 3 c lam 7).coeff 3 = -c ^ 6 / 7 := by
  rw [timeSeriesPoly_def, show (7 : ℕ) = 2 * 3 + 1 by rfl,
    coeff_quotientRecurrencePoly_two_mul_add_one lam (timeBaseWeight 3 c) (by omega),
    (timeBaseWeight_fin3_eval c).2.2]; ring
/-- Cubic coefficient `(timeSeriesPoly 3 c lam 8).coeff 3 = -lam * (44 / 105) * c ^ 6`. -/
theorem coeff_three_timeSeriesPoly_fin3_eight (c lam : ℝ) :
    (timeSeriesPoly 3 c lam 8).coeff 3 = -lam * (44 / 105) * c ^ 6 := by
  obtain ⟨hw1, hw2, hw3⟩ := timeBaseWeight_fin3_eval c
  rw [timeSeriesPoly_def, show (8 : ℕ) = 2 * 4 by rfl,
    coeff_quotientRecurrencePoly_two_mul_of_eq_one lam (timeBaseWeight_zero 3 c) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show 4 - 1 - 0 = 3 by rfl,
    show 4 - 1 - 1 = 2 by rfl, show 4 - 1 - 2 = 1 by rfl, show 4 - 1 - 3 = 0 by rfl,
    timeBaseWeight_zero, hw1, hw2, hw3]; ring

/-- Action of `secondMixedMomentOp` on `timeSeriesCoeff 3 c lam · n` equals
`48 * (timeSeriesPoly 3 c lam n).coeff 3`. -/
theorem secondMixedMomentOp_timeSeriesCoeff (c lam : ℝ) (n : ℕ) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α n) =
      48 * (timeSeriesPoly 3 c lam n).coeff 3 := by
  simp_rw [← eval_timeSeriesPoly]; exact secondMixedMomentOp_eval_norm_sq _
/-- Vanishing `𝒟 γ_n = 0` for all `n ≤ 6` (in particular `n = 1..6`). -/
theorem secondMixedMomentOp_timeSeriesCoeff_eq_zero_of_le_six (c lam : ℝ) {n : ℕ} (hn : n ≤ 6) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α n) = 0 := by
  rw [secondMixedMomentOp_timeSeriesCoeff, coeff_three_timeSeriesPoly_eq_zero_of_le_six 3 c lam hn,
    mul_zero]
/-- Explicit evaluation `𝒟 γ_7 = -(48 / 7) * c ^ 6`. -/
theorem secondMixedMomentOp_timeSeriesCoeff_seven (c lam : ℝ) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α 7) =
      -(48 / 7) * c ^ 6 := by
  rw [secondMixedMomentOp_timeSeriesCoeff, coeff_three_timeSeriesPoly_fin3_seven]; ring
/-- Explicit evaluation `𝒟 γ_8 = -lam * (704 / 35) * c ^ 6`. -/
theorem secondMixedMomentOp_timeSeriesCoeff_eight (c lam : ℝ) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α 8) =
      -lam * (704 / 35) * c ^ 6 := by
  rw [secondMixedMomentOp_timeSeriesCoeff, coeff_three_timeSeriesPoly_fin3_eight]; ring

/-- Eight-term time-series decomposition of `markovFlightCharFun 3 c lam α t` with explicit
infinite tail (`0 < lam`, `0 ≤ t`). -/
theorem markovFlightCharFun_fin3_eight_term_expansion (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    markovFlightCharFun 3 c lam α t = Real.exp (-lam * t) *
      (timeSeriesCoeff 3 c lam α 1 + timeSeriesCoeff 3 c lam α 2 * (t / (1! : ℝ)) +
        timeSeriesCoeff 3 c lam α 3 * (t ^ 2 / (2! : ℝ)) +
        timeSeriesCoeff 3 c lam α 4 * (t ^ 3 / (3! : ℝ)) +
        timeSeriesCoeff 3 c lam α 5 * (t ^ 4 / (4! : ℝ)) +
        timeSeriesCoeff 3 c lam α 6 * (t ^ 5 / (5! : ℝ)) +
        timeSeriesCoeff 3 c lam α 7 * (t ^ 6 / (6! : ℝ)) +
        timeSeriesCoeff 3 c lam α 8 * (t ^ 7 / (7! : ℝ)) +
        ∑' k : ℕ, timeSeriesCoeff 3 c lam α (k + 9) / ((k + 8)! : ℝ) * t ^ (k + 8)) := by
  rw [markovFlightCharFun_eq_exp_mul_sum_range_add_tsum (by omega) c hlam α ht 8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, pow_zero, pow_one, div_one, mul_one]; ring
/-- Eight-term small-time `o(t ^ 7)` asymptotic expansion of `markovFlightCharFun 3 c lam α t`
(`0 < lam`). -/
theorem markovFlightCharFun_fin3_eight_term_isLittleO (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin 3)) :
    (fun t : ℝ ↦ markovFlightCharFun 3 c lam α t - Real.exp (-lam * t) *
      (timeSeriesCoeff 3 c lam α 1 + timeSeriesCoeff 3 c lam α 2 * (t / (1! : ℝ)) +
        timeSeriesCoeff 3 c lam α 3 * (t ^ 2 / (2! : ℝ)) +
        timeSeriesCoeff 3 c lam α 4 * (t ^ 3 / (3! : ℝ)) +
        timeSeriesCoeff 3 c lam α 5 * (t ^ 4 / (4! : ℝ)) +
        timeSeriesCoeff 3 c lam α 6 * (t ^ 5 / (5! : ℝ)) +
        timeSeriesCoeff 3 c lam α 7 * (t ^ 6 / (6! : ℝ)) +
        timeSeriesCoeff 3 c lam α 8 * (t ^ 7 / (7! : ℝ))))
      =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 7) :=
  (markovFlightCharFun_sub_exp_mul_sum_range_isLittleO (by omega) c hlam α 7).congr_left fun _ ↦ by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, pow_one, div_one, mul_one]; ring

end ThreeDimCoefficients

/-! ### 4. Exact series, `o(t^7)` asymptotics, and quantitative error bounds for `μ_{(2,2,2)}(t)` -/
section SecondMixedMomentAsymptotics

private lemma tsum_pow_div_fac (x : ℝ) : ∑' n : ℕ, x ^ n / (n ! : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
private def radialSeriesCoeff (c lam t : ℝ) (r : ℕ) : ℝ :=
  ∑' n : ℕ, (timeSeriesPoly 3 c lam (n + 1)).coeff r / (n ! : ℝ) * t ^ n
private lemma norm_radialCoeffTerm_le (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (n r : ℕ) :
    ‖(timeSeriesPoly 3 c lam (n + 1)).coeff r / (n ! : ℝ) * t ^ n‖ ≤
      |c| ^ (2 * r) * (((1 + lam) * |t|) ^ n / (n ! : ℝ)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n !), abs_pow]
  have hc := abs_coeff_timeSeriesPoly_le (by omega : 1 ≤ 3) c hlam (Nat.le_add_left 1 n) r
  rw [Nat.add_sub_cancel] at hc
  calc |(timeSeriesPoly 3 c lam (n + 1)).coeff r| / (n ! : ℝ) * |t| ^ n
      ≤ (|c| ^ (2 * r) * (1 + lam) ^ n) / (n ! : ℝ) * |t| ^ n := by gcongr
    _ = |c| ^ (2 * r) * (((1 + lam) * |t|) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring
private lemma summable_radialCoeffTerm (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (r : ℕ) :
    Summable (fun n : ℕ ↦ (timeSeriesPoly 3 c lam (n + 1)).coeff r / (n ! : ℝ) * t ^ n) :=
  Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ((1 + lam) * |t|)).mul_left (|c| ^ (2 * r)))
    fun n ↦ norm_radialCoeffTerm_le c hlam t n r
private lemma abs_radialSeriesCoeff_le (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (r : ℕ) :
    |radialSeriesCoeff c lam t r| ≤ Real.exp ((1 + lam) * |t|) * (c ^ 2 + 1) ^ r := by
  have hsum := (summable_radialCoeffTerm c hlam t r).norm
  have htsum := (norm_tsum_le_tsum_norm hsum).trans <|
    (hsum.tsum_le_tsum (fun n ↦ norm_radialCoeffTerm_le c hlam t n r)
      ((Real.summable_pow_div_factorial _).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_pow_div_fac])
  rw [Real.norm_eq_abs] at htsum; refine htsum.trans ?_; rw [mul_comm, pow_mul, sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg c) (by linarith) r)
    (Real.exp_pos _).le
private lemma summable_radialSeriesCoeff_mul_pow {c lam t : ℝ} (hlam : 0 ≤ lam) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : (c ^ 2 + 1) * u ≤ 1 / 2) :
    Summable (fun r : ℕ ↦ radialSeriesCoeff c lam t r * u ^ r) :=
  Summable.of_norm_bounded (summable_geometric_two.mul_left (Real.exp ((1 + lam) * |t|))) fun r ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 r)]
    exact (mul_le_mul_of_nonneg_right (abs_radialSeriesCoeff_le c hlam t r)
      (pow_nonneg hu0 r)).trans <|
      (by rw [mul_pow]; ring : _ = Real.exp ((1 + lam) * |t|) * ((c ^ 2 + 1) * u) ^ r).le.trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu r) (Real.exp_pos _).le
private lemma markovFlightCharFun_eq_radial_tsum_of_small {c lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) {α : Euc 3} (hα : (c ^ 2 + 1) * ‖α‖ ^ 2 ≤ 1 / 2) :
    markovFlightCharFun 3 c lam α t =
      Real.exp (-lam * t) * ∑' r : ℕ, radialSeriesCoeff c lam t r * (‖α‖ ^ 2) ^ r := by
  set u : ℝ := ‖α‖ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg ‖α‖
  have hcu : |c| ^ 2 * u ≤ 1 / 2 := by
    rw [sq_abs]; exact (mul_le_mul_of_nonneg_right (by linarith : c ^ 2 ≤ c ^ 2 + 1) hu0).trans hα
  let F : ℕ → ℕ → ℝ := fun n r ↦
    ((timeSeriesPoly 3 c lam (n + 1)).coeff r / (n ! : ℝ) * t ^ n) * u ^ r
  have hprod_sum : Summable (Function.uncurry F) := Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ((1 + lam) * |t|)).mul_of_nonneg summable_geometric_two
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun ⟨n, r⟩ ↦ by
    dsimp only [Function.uncurry, F]; rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hu0 r)]
    exact (mul_le_mul_of_nonneg_right (norm_radialCoeffTerm_le c hlam.le t n r)
      (pow_nonneg hu0 r)).trans <| (by rw [pow_mul, mul_pow]; ring : _ =
        (((1 + lam) * |t|) ^ n / (n ! : ℝ)) * (|c| ^ 2 * u) ^ r).le.trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcu r) (by positivity)
  rw [markovFlightCharFun_eq_tsum_timeSeries (by omega) c hlam α ht]; congr 1
  have hrow : ∀ n : ℕ, timeSeriesCoeff 3 c lam α (n + 1) / (n ! : ℝ) * t ^ n = ∑' r : ℕ, F n r :=
    fun n ↦ by
      have heval : (timeSeriesPoly 3 c lam (n + 1)).eval u =
          ∑' r : ℕ, (timeSeriesPoly 3 c lam (n + 1)).coeff r * u ^ r := by
        rw [Polynomial.eval_eq_sum_range, tsum_eq_sum (s := Finset.range (_ + 1))]
        intro r hr; rw [Finset.mem_range, not_lt] at hr
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr, zero_mul]
      rw [← eval_timeSeriesPoly, heval, div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right]
      exact tsum_congr fun r ↦ by dsimp [F]; ring
  simp_rw [hrow]; rw [hprod_sum.tsum_comm.symm]
  exact tsum_congr fun r ↦ by dsimp [F, radialSeriesCoeff]; rw [tsum_mul_right]

private lemma contDiffAt_tail_ofScalarsSum (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (FormalMultilinearSeries.ofScalarsSum fun k ↦ radialSeriesCoeff c lam t (k + 4)) (0 : ℝ) := by
  let b : ℕ → ℝ := fun k ↦ radialSeriesCoeff c lam t (k + 4)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  set C₀ : ℝ := Real.exp ((1 + lam) * |t|) * (c ^ 2 + 1) ^ 4
  let r₀ : ℝ≥0 := ⟨(c ^ 2 + 1)⁻¹, by positivity⟩
  have hr₀_pos : (0 : ENNReal) < r₀ := ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr (by positivity))
  have hrad : (r₀ : ENNReal) ≤ p.radius := p.le_radius_of_bound C₀ fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      show (r₀ : ℝ) = (c ^ 2 + 1)⁻¹ from rfl]
    calc |b k| * ((c ^ 2 + 1)⁻¹) ^ k
        ≤ (Real.exp ((1 + lam) * |t|) * (c ^ 2 + 1) ^ (k + 4)) * ((c ^ 2 + 1)⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right (abs_radialSeriesCoeff_le c hlam t (k + 4)) (by positivity)
      _ = C₀ * ((c ^ 2 + 1) * (c ^ 2 + 1)⁻¹) ^ k := by dsimp [C₀]; rw [pow_add, mul_pow]; ring
      _ = C₀ := by rw [mul_inv_cancel₀ (by positivity), one_pow, mul_one]
  exact (p.hasFPowerSeriesOnBall (hr₀_pos.trans_le hrad)).hasFPowerSeriesAt.analyticAt.contDiffAt
private lemma contDiff_norm_sq_fin3 : ContDiff ℝ (⊤ : ℕ∞) (fun α : Euc 3 ↦ ‖α‖ ^ 2) := by
  simpa using contDiff_eval_norm_sq (m := 3) Polynomial.X
private lemma iteratedFDeriv_norm_sq_pow_four_zero :
    ∀ i < 8, iteratedFDeriv ℝ i (fun α : Euc 3 ↦ (‖α‖ ^ 2) ^ 4) 0 = 0 := by
  let s : Euc 3 → ℝ := fun α ↦ ‖α‖ ^ 2
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s := contDiff_norm_sq_fin3
  have hs_fderiv : HasFDerivAt s (0 : Euc 3 →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 3) hε] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [show s (0 + h) - s 0 - (0 : Euc 3 →L[ℝ] ℝ) h = ‖h‖ ^ 2 by simp [s],
      Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hs2 : ∀ i < 2, iteratedFDeriv ℝ i s 0 = 0 := fun i hi ↦ by
    interval_cases i; · ext m; simp [s]
    · ext m; simp [iteratedFDeriv_one_apply, hs_fderiv.fderiv]
  have hs4 : ∀ i < 4, iteratedFDeriv ℝ i (fun α : Euc 3 ↦ s α * s α) 0 = 0 := fun i hi ↦
    TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add hs_cd.contDiffAt hs_cd.contDiffAt hs2 hs2
      (show i < 2 + 2 by omega) (WithTop.coe_le_coe.mpr le_top)
  intro i hi
  rw [show (fun α : Euc 3 ↦ (‖α‖ ^ 2) ^ 4) = fun α ↦ (s α * s α) * (s α * s α) from
    funext fun _ ↦ by dsimp [s]; ring]
  exact TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add (hs_cd.mul hs_cd).contDiffAt
    (hs_cd.mul hs_cd).contDiffAt hs4 hs4 (show i < 4 + 4 by omega) (WithTop.coe_le_coe.mpr le_top)

/-- Exact term-by-term differentiation formula for `secondMixedMomentOp` applied to
`markovFlightCharFun 3 c lam · t` (`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem secondMixedMomentOp_markovFlightCharFun {c lam t : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ markovFlightCharFun 3 c lam α t) =
      Real.exp (-lam * t) * ∑' n : ℕ,
        secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α (n + 1)) /
          (n ! : ℝ) * t ^ n := by
  let P₃ : Polynomial ℝ := Polynomial.C (Real.exp (-lam * t)) *
    ∑ r ∈ Finset.range 4, Polynomial.C (radialSeriesCoeff c lam t r) * Polynomial.X ^ r
  let H : Euc 3 → ℝ := fun α ↦ markovFlightCharFun 3 c lam α t
  let Q : Euc 3 → ℝ := fun α ↦ P₃.eval (‖α‖ ^ 2)
  have hH_cd := contDiff_markovFlightCharFun_freq (m := 3) (by omega) hc hlam ht
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_eval_norm_sq P₃
  let b : ℕ → ℝ := fun k ↦ radialSeriesCoeff c lam t (k + 4)
  let ψ : Euc 3 → ℝ := fun α ↦ Real.exp (-lam * t) *
    FormalMultilinearSeries.ofScalarsSum b (‖α‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := contDiffAt_const.mul <|
    (show ContDiffAt ℝ (⊤ : ℕ∞) (FormalMultilinearSeries.ofScalarsSum b) (‖(0 : Euc 3)‖ ^ 2)
      by simpa using contDiffAt_tail_ofScalarsSum c hlam.le t).comp 0
      contDiff_norm_sq_fin3.contDiffAt
  have hev : (fun α ↦ H α - Q α) =ᶠ[𝓝 (0 : Euc 3)] fun α ↦ (‖α‖ ^ 2) ^ 4 * ψ α := by
    set δ : ℝ := Real.sqrt ((2 * (c ^ 2 + 1))⁻¹)
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 3) (Real.sqrt_pos.mpr (by positivity) : 0 < δ)]
      with α hα
    rw [mem_ball_zero_iff] at hα
    have hsq_lt : ‖α‖ ^ 2 < (2 * (c ^ 2 + 1))⁻¹ :=
      (sq_lt_sq' (by linarith [norm_nonneg α]) hα).trans_eq (Real.sq_sqrt (by positivity))
    have hsmall : (c ^ 2 + 1) * ‖α‖ ^ 2 ≤ 1 / 2 := by
      have hmul := (mul_lt_mul_of_pos_left hsq_lt (by positivity : (0 : ℝ) < 2 * (c ^ 2 + 1))).le
      rw [mul_inv_cancel₀ (by positivity)] at hmul; linarith
    dsimp only [H, Q, P₃, ψ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [markovFlightCharFun_eq_radial_tsum_of_small hlam ht hsmall,
      ← (summable_radialSeriesCoeff_mul_pow hlam.le (sq_nonneg ‖α‖) hsmall).sum_add_tsum_nat_add 4,
      FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul, b]
    rw [show ∑' k : ℕ, radialSeriesCoeff c lam t (k + 4) * (‖α‖ ^ 2) ^ (k + 4) =
      (‖α‖ ^ 2) ^ 4 * ∑' k : ℕ, radialSeriesCoeff c lam t (k + 4) * (‖α‖ ^ 2) ^ k by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring]; ring
  let L := multiIndexDirections (fun _ : Fin 3 ↦ 2)
  have hlen : L.length = 6 := by simp [L, length_multiIndexDirections]
  have hR_zero : secondMixedMomentOp (fun α ↦ H α - Q α) = 0 := by
    have hcdR : ContDiff ℝ (L.length : WithTop ℕ∞) (fun α ↦ H α - Q α) :=
      (hH_cd.sub hQ_cd).of_le (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)).le
    rw [secondMixedMomentOp_def, iteratedPartialDeriv_def,
      show multiIndexDirections (fun _ : Fin 3 ↦ 2) = List.ofFn L.get from (List.ofFn_get L).symm,
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcdR L.get 0,
      (hev.iteratedFDeriv ℝ L.length).eq_of_nhds,
      TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add (contDiff_norm_sq_fin3.pow 4).contDiffAt hψ_cd
        iteratedFDeriv_norm_sq_pow_four_zero (fun _ hi ↦ by omega) (by omega : L.length < 8 + 0)
        (WithTop.coe_le_coe.mpr le_top)]; simp
  have hle6 : ((∑ _ : Fin 3, 2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)).le
  have hHQ : secondMixedMomentOp H = secondMixedMomentOp Q := sub_eq_zero.mp <| by
    rwa [secondMixedMomentOp_def, iteratedPartialDeriv_sub hH_cd hQ_cd hle6 0] at hR_zero
  rw [hHQ, secondMixedMomentOp_eval_norm_sq P₃]
  have hP3 : P₃.coeff 3 = Real.exp (-lam * t) * radialSeriesCoeff c lam t 3 := by
    simp [P₃, Finset.sum_range_succ]
  rw [hP3, show 48 * (Real.exp (-lam * t) * radialSeriesCoeff c lam t 3) =
    Real.exp (-lam * t) * (48 * radialSeriesCoeff c lam t 3) by ring]; congr 1
  dsimp only [radialSeriesCoeff]; rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [secondMixedMomentOp_timeSeriesCoeff]; ring

/-- Exact power-series formula for the three-dimensional second mixed moment `μ_{(2,2,2)}(t)`
(`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightMixedMoment_three_second_eq_tsum {c lam t : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (ht : 0 ≤ t) : markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t = -Real.exp (-lam * t) *
      ∑' n : ℕ, secondMixedMomentOp
        (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α (n + 1)) /
        (n ! : ℝ) * t ^ n := by
  rw [markovFlightMixedMoment_three_second_eq_neg_secondMixedMomentOp hc hlam ht,
    secondMixedMomentOp_markovFlightCharFun hc hlam ht]; ring
/-- Leading two-term small-time approximation
`exp (-lam * t) * ((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7)` for `μ_{(2,2,2)}(t)`. -/
def secondMixedMomentApprox (c lam t : ℝ) : ℝ :=
  Real.exp (-lam * t) * ((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7)
/-- Definitional equation for `secondMixedMomentApprox`. -/
theorem secondMixedMomentApprox_def (c lam t : ℝ) :
    secondMixedMomentApprox c lam t =
      Real.exp (-lam * t) * ((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7) := by rfl

private lemma summable_secondMixedMomentOp_term (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    Summable (fun n : ℕ ↦ secondMixedMomentOp
      (fun α : Euc 3 ↦ timeSeriesCoeff 3 c lam α (n + 1)) / (n ! : ℝ) * t ^ n) :=
  ((summable_radialCoeffTerm c hlam t 3).mul_left 48).congr fun n ↦ by
    rw [secondMixedMomentOp_timeSeriesCoeff]; ring
private lemma sum_range_eight_secondMixedMomentOp (c lam t : ℝ) :
    ∑ n ∈ Finset.range 8, secondMixedMomentOp
      (fun α : Euc 3 ↦ timeSeriesCoeff 3 c lam α (n + 1)) / (n ! : ℝ) * t ^ n =
      -((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7) := by
  have hsum6 : ∑ n ∈ Finset.range 6, secondMixedMomentOp
      (fun α : Euc 3 ↦ timeSeriesCoeff 3 c lam α (n + 1)) / (n ! : ℝ) * t ^ n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [secondMixedMomentOp_timeSeriesCoeff_eq_zero_of_le_six c lam
        (by rw [Finset.mem_range] at hn; omega)]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum6, zero_add,
    secondMixedMomentOp_timeSeriesCoeff_seven, secondMixedMomentOp_timeSeriesCoeff_eight]
  norm_num [Nat.factorial]; ring
/-- Decomposition of `μ_{(2,2,2)}(t)` into `secondMixedMomentApprox c lam t` and an explicit
infinite tail starting at `t ^ 8` (`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem markovFlightMixedMoment_three_second_eq_approx_add_tsum {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t =
      secondMixedMomentApprox c lam t - Real.exp (-lam * t) *
        ∑' k : ℕ, secondMixedMomentOp
          (fun α : EuclideanSpace ℝ (Fin 3) ↦ timeSeriesCoeff 3 c lam α (k + 9)) /
          ((k + 8)! : ℝ) * t ^ (k + 8) := by
  rw [markovFlightMixedMoment_three_second_eq_tsum hc hlam ht,
    ← (summable_secondMixedMomentOp_term c hlam.le t).sum_add_tsum_nat_add 8,
    sum_range_eight_secondMixedMomentOp, secondMixedMomentApprox_def]; ring

private lemma abs_tail_secondMixedMomentOp_le {c lam t : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) :
    |∑' k : ℕ, secondMixedMomentOp (fun α : Euc 3 ↦ timeSeriesCoeff 3 c lam α (k + 9)) /
        ((k + 8)! : ℝ) * t ^ (k + 8)| ≤
      (48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * Real.exp ((1 + lam) * t)) * t ^ 8 := by
  let g : ℕ → ℝ := fun k ↦ secondMixedMomentOp (fun α : Euc 3 ↦ timeSeriesCoeff 3 c lam α (k + 9)) /
    ((k + 8)! : ℝ) * t ^ (k + 8)
  set K : ℝ := 48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * t ^ 8
  have hg_le : ∀ k : ℕ, ‖g k‖ ≤ K * (((1 + lam) * t) ^ k / (k ! : ℝ)) := fun k ↦ by
    dsimp only [g]
    rw [Real.norm_eq_abs, secondMixedMomentOp_timeSeriesCoeff, abs_mul, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_of_pos (by positivity : (0 : ℝ) < (k + 8)!),
      abs_of_nonneg (pow_nonneg ht (k + 8))]
    have hcoeff := abs_coeff_timeSeriesPoly_le (by omega : 1 ≤ 3) c hlam (by omega : 1 ≤ k + 9) 3
    rw [show 2 * 3 = 6 by rfl, show k + 9 - 1 = k + 8 by omega, abs_of_nonneg hc] at hcoeff
    have hfac : ((k ! : ℝ) * (8! : ℝ)) ≤ ((k + 8)! : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add k 8)
    refine (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num))
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac))
      (pow_nonneg ht _)).trans_eq ?_
    dsimp only [K]; rw [pow_add (1 + lam) k 8, pow_add t k 8, mul_pow]; ring
  have hg_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_le
    ((Real.summable_pow_div_factorial ((1 + lam) * t)).mul_left K)
  have htsum := (norm_tsum_le_tsum_norm hg_sum).trans <|
    (hg_sum.tsum_le_tsum hg_le ((Real.summable_pow_div_factorial _).mul_left K)).trans_eq
      (by rw [tsum_mul_left, tsum_pow_div_fac])
  rw [Real.norm_eq_abs] at htsum; exact htsum.trans_eq (by dsimp [K]; ring)

/-- Global quantitative error bound for `secondMixedMomentApprox c lam t` valid for all `t ≥ 0`
(`0 ≤ c`, `0 < lam`, `0 ≤ t`). -/
theorem abs_markovFlightMixedMoment_three_second_sub_approx_le {c lam t : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    |markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t - secondMixedMomentApprox c lam t| ≤
      (48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * Real.exp ((1 + lam) * t)) *
        (Real.exp (-lam * t) * t ^ 8) := by
  rw [markovFlightMixedMoment_three_second_eq_approx_add_tsum hc hlam ht, sub_sub_cancel_left,
    abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (abs_tail_secondMixedMomentOp_le hc hlam.le ht)
    (Real.exp_pos _).le).trans_eq (by ring)
/-- Small-time `O(t ^ 8)` remainder bound for `μ_{(2,2,2)}(t) - secondMixedMomentApprox c lam t`
(`0 ≤ c`, `0 < lam`). -/
theorem markovFlightMixedMoment_three_second_isBigO {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) :
    (fun t : ℝ ↦ markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t -
        secondMixedMomentApprox c lam t) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ 8) := by
  refine Asymptotics.IsBigO.of_bound (48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * Real.exp 1) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht0 8)]
  calc |markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t - secondMixedMomentApprox c lam t|
      ≤ (48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * Real.exp ((1 + lam) * t)) *
          (Real.exp (-lam * t) * t ^ 8) :=
        abs_markovFlightMixedMoment_three_second_sub_approx_le hc hlam ht0.le
    _ = 48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * Real.exp t * t ^ 8 := by
        rw [mul_assoc, ← mul_assoc (Real.exp ((1 + lam) * t)), ← Real.exp_add,
          show (1 + lam) * t + -lam * t = t by ring]; ring
    _ ≤ 48 * c ^ 6 * (1 + lam) ^ 8 / (8! : ℝ) * Real.exp 1 * t ^ 8 := by gcongr
private lemma pow_eight_isLittleO_pow_seven :
    (fun t : ℝ ↦ t ^ 8) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 7) := by
  rw [isLittleO_iff]; intro ε hε; filter_upwards [Ioo_mem_nhdsGT hε] with t ⟨ht0, htε⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht0 8), abs_of_pos (pow_pos ht0 7),
    show t ^ 8 = t * t ^ 7 by ring]
  exact mul_le_mul_of_nonneg_right htε.le (pow_nonneg ht0.le 7)
/-- Small-time `o(t ^ 7)` asymptotic formula for `𝒟 H(α, t)` in three dimensions (`0 ≤ c`,
`0 < lam`). -/
theorem secondMixedMomentOp_markovFlightCharFun_isLittleO {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) :
    (fun t : ℝ ↦
        secondMixedMomentOp (fun α : EuclideanSpace ℝ (Fin 3) ↦ markovFlightCharFun 3 c lam α t) -
          (-Real.exp (-lam * t) * ((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7)))
      =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 7) := by
  refine (((markovFlightMixedMoment_three_second_isBigO hc hlam).trans_isLittleO
    pow_eight_isLittleO_pow_seven).neg_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [markovFlightMixedMoment_three_second_eq_neg_secondMixedMomentOp hc hlam ht.le,
    secondMixedMomentApprox_def]; ring
/-- Small-time `o(t ^ 7)` asymptotic expansion of the second mixed moment `μ_{(2,2,2)}(t)` of the
three-dimensional symmetric Markov random flight (`0 ≤ c`, `0 < lam`). -/
theorem markovFlightMixedMoment_three_second_isLittleO {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) :
    (fun t : ℝ ↦ markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t -
        Real.exp (-lam * t) * ((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7))
      =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 7) :=
  (markovFlightMixedMoment_three_second_isBigO hc hlam).trans_isLittleO
    pow_eight_isLittleO_pow_seven
/-- Bracketed `exp (lam * t) * μ_{(2,2,2)}(t)` form of the small-time `o(t ^ 7)` asymptotic for the
three-dimensional second mixed moment (`0 ≤ c`, `0 < lam`). -/
theorem exp_mul_markovFlightMixedMoment_three_second_isLittleO {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : 0 < lam) :
    (fun t : ℝ ↦ Real.exp (lam * t) * markovFlightMixedMoment 3 c lam (fun _ : Fin 3 ↦ 2) t -
        ((c * t) ^ 6 / 105 + lam * (44 / 11025) * c ^ 6 * t ^ 7))
      =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ 7) := by
  have hexp_big : (fun t : ℝ ↦ Real.exp (lam * t)) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (Real.exp lam) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨_, ht1⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine (hexp_big.mul_isLittleO (markovFlightMixedMoment_three_second_isLittleO hc hlam)).congr'
    (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ one_mul _)
  dsimp only
  have h1 : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
  rw [mul_sub, ← mul_assoc, h1, one_mul]

/-! ### 5. Numerical benchmark at `(c, λ, t) = (3, 5, 0.3)` and intended-domain witness -/

private lemma exp_neg_three_halves_bounds :
    ((∑ m ∈ Finset.range 7, (1 / 2 : ℝ) ^ m / (m ! : ℝ) +
        (1 / 2 : ℝ) ^ 7 * 8 / ((7! : ℝ) * 7)) ^ 3)⁻¹ ≤ Real.exp (-3 / 2) ∧
      Real.exp (-3 / 2) ≤ ((∑ m ∈ Finset.range 7, (1 / 2 : ℝ) ^ m / (m ! : ℝ)) ^ 3)⁻¹ := by
  set S : ℝ := ∑ m ∈ Finset.range 7, (1 / 2 : ℝ) ^ m / (m ! : ℝ)
  set U : ℝ := S + (1 / 2 : ℝ) ^ 7 * 8 / ((7! : ℝ) * 7)
  have hS_pos : 0 < S := by
    dsimp only [S]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; positivity
  have hlo : S ≤ Real.exp (1 / 2) := Real.sum_le_exp_of_nonneg (by norm_num) 7
  have hhi : Real.exp (1 / 2) ≤ U :=
    (Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by omega)).trans_eq
      (by dsimp [S, U]; norm_num)
  rw [show Real.exp (-3 / 2) = ((Real.exp (1 / 2)) ^ 3)⁻¹ by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num]
  exact ⟨inv_anti₀ (pow_pos (Real.exp_pos _) 3) (pow_le_pow_left₀ (Real.exp_pos _).le hhi 3),
    inv_anti₀ (pow_pos hS_pos 3) (pow_le_pow_left₀ hS_pos.le hlo 3)⟩
/-- Eight-decimal accuracy of `secondMixedMomentApprox 3 5 (3 / 10)` around `0.00183921`. -/
theorem abs_secondMixedMomentApprox_remark7_lt :
    |secondMixedMomentApprox 3 5 (3 / 10) - 0.00183921| < 5 * (10 : ℝ)⁻¹ ^ 9 := by
  obtain ⟨hlo, hhi⟩ := exp_neg_three_halves_bounds
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hlo hhi
  rw [secondMixedMomentApprox_def, show (-5 : ℝ) * (3 / 10) = -3 / 2 by ring, abs_lt]
  constructor <;> nlinarith
/-- Numerical error-scale bound `Real.exp (-5 * (3 / 10)) * (3 / 10) ^ 8 < 0.00001464`. -/
theorem exp_neg_mul_pow_eight_remark7_lt :
    Real.exp (-5 * (3 / 10)) * (3 / 10 : ℝ) ^ 8 < 0.00001464 := by
  obtain ⟨_, hhi⟩ := exp_neg_three_halves_bounds
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hhi
  rw [show (-5 : ℝ) * (3 / 10) = -3 / 2 by ring]; nlinarith
/-- Quantitative error bound on `μ_{(2,2,2)}(0.3)` at `c = 3`, `lam = 5` bounded by `0.00001464`
times the explicit positive constant `48 * 3 ^ 6 * 6 ^ 8 / (8! : ℝ) * Real.exp (9 / 5)`. -/
theorem abs_markovFlightMixedMoment_three_second_remark7_le :
    |markovFlightMixedMoment 3 3 5 (fun _ : Fin 3 ↦ 2) (3 / 10) -
        secondMixedMomentApprox 3 5 (3 / 10)| ≤
      (48 * (3 : ℝ) ^ 6 * 6 ^ 8 / (8! : ℝ) * Real.exp (9 / 5)) * 0.00001464 := by
  have hgen := abs_markovFlightMixedMoment_three_second_sub_approx_le
    (c := 3) (lam := 5) (t := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
  have hconst : (1 + (5 : ℝ)) ^ 8 = 6 ^ 8 ∧ (1 + (5 : ℝ)) * (3 / 10) = 9 / 5 := by norm_num
  rw [hconst.1, hconst.2] at hgen
  exact hgen.trans (mul_le_mul_of_nonneg_left exp_neg_mul_pow_eight_remark7_lt.le (by positivity))

/-- Concrete non-degenerate three-dimensional witness at `m = 3`, `c = 3`, `lam = 5`, `t = 3 / 10`,
and nonzero frequency vector `α = !₂[1, 2, -2]` (`‖α‖ = 3`) simultaneously instantiating the
probability law confinement, the time power series representation of `markovFlightCharFun`,
vanishing of `μ_{(1,1,1)}(3 / 10)`, and the eight-decimal approximation and error bound for
`μ_{(2,2,2)}(3 / 10)`. -/
theorem intended_domain_markovFlight_mixedMoments_fin3 :
    let α : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), 2, -2]
    ‖α‖ = 3 ∧
      IsProbabilityMeasure (markovRandomFlightLaw 3 3 5 (3 / 10)) ∧
      markovRandomFlightLaw 3 3 5 (3 / 10) (Metric.closedBall 0 (9 / 10)) = 1 ∧
      markovFlightCharFun 3 3 5 α (3 / 10) = Real.exp (-3 / 2) *
        ∑' n : ℕ, timeSeriesCoeff 3 3 5 α (n + 1) / (n ! : ℝ) * (3 / 10) ^ n ∧
      markovFlightMixedMoment 3 3 5 (fun _ : Fin 3 ↦ 1) (3 / 10) = 0 ∧
      |secondMixedMomentApprox 3 5 (3 / 10) - 0.00183921| < (10 : ℝ)⁻¹ ^ 8 ∧
      |markovFlightMixedMoment 3 3 5 (fun _ : Fin 3 ↦ 2) (3 / 10) -
          secondMixedMomentApprox 3 5 (3 / 10)| ≤
        (48 * (3 : ℝ) ^ 6 * 6 ^ 8 / (8! : ℝ) * Real.exp (9 / 5)) * 0.00001464 := by
  intro α
  have hnorm : ‖α‖ = 3 := (sq_eq_sq₀ (norm_nonneg α) (by norm_num)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [α, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  refine ⟨hnorm, isProbabilityMeasure_markovRandomFlightLaw (by omega) 3 (by norm_num) (3 / 10),
    ?_, ?_, markovFlightMixedMoment_three_first (by norm_num) (by norm_num) (by norm_num),
    abs_secondMixedMomentApprox_remark7_lt.trans (by norm_num),
    abs_markovFlightMixedMoment_three_second_remark7_le⟩
  · simpa [show (3 : ℝ) * (3 / 10) = 9 / 10 by ring] using
      markovRandomFlightLaw_closedBall (m := 3) (c := 3) (lam := 5) (t := 3 / 10)
        (by omega) (by norm_num) (by norm_num) (by norm_num)
  · simpa [show (-5 : ℝ) * (3 / 10) = -3 / 2 by ring] using
      markovFlightCharFun_eq_tsum_timeSeries (m := 3) (by omega) 3
        (hlam := (by norm_num : (0 : ℝ) < 5)) α (ht := (by norm_num : (0 : ℝ) ≤ 3 / 10))

end SecondMixedMomentAsymptotics
end Papers.arxiv_2311_08102
end
