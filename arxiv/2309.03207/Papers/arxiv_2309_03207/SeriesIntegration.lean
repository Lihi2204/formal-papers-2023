module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Yaremko, Andrey Yachmenev, "Fractional
   integration and differentiation", arXiv:2309.03207 (v1), https://arxiv.org/abs/2309.03207.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_03207.Defs

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Series Integration by Parts and Repeated Integrals for `arXiv:2309.03207`

Formalizes Sections 2 and 3 of Yaremko–Yachmenev (`arXiv:2309.03207v1`) on infinite integration by
parts, analytic series expansions of definite and repeated integrals, and illustrative examples.

## Main declarations

- `Papers.«arxiv-2309.03207».integral_zero_eq_mul_sub_integral_deriv`: single-step integration by
  parts from `0` to `x`.
- `Papers.«arxiv-2309.03207».integral_zero_eq_sum_add_remainder`: finite `n`-step repeated
  integration-by-parts expansion with integral remainder.
- `Papers.«arxiv-2309.03207».tendsto_sum_ibpIntTerm_of_tendsto_remainder`,
  `Papers.«arxiv-2309.03207».hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall`,
  `Papers.«arxiv-2309.03207».tendsto_remainder_zero_of_hasFPowerSeriesOnBall`: infinite series
  representation of `∫ t in 0..x, f t` and vanishing of the remainder for analytic functions.
- `Papers.«arxiv-2309.03207».tendsto_sum_sub_ibpIntTerm_of_tendsto_remainder`,
  `Papers.«arxiv-2309.03207».hasSum_integral_sub_ibpIntTerm`: series representation of
  `∫ t in α..x, f t`.
- `Papers.«arxiv-2309.03207».sum_neg_one_pow_factorial_div_eq`,
  `Papers.«arxiv-2309.03207».hasSum_ibpIntTerm_pow`,
  `Papers.«arxiv-2309.03207».hasSum_ibpIntTerm_exp`,
  `Papers.«arxiv-2309.03207».iteratedDeriv_succ_log_real`,
  `Papers.«arxiv-2309.03207».hasSum_telescoping_inv_mul_succ`,
  `Papers.«arxiv-2309.03207».hasSum_ibpIntTerm_sub_log`: Examples 1, 2, and 3 for powers,
  exponential, and natural logarithm.
- `Papers.«arxiv-2309.03207».hasSum_double_integral_zero`,
  `Papers.«arxiv-2309.03207».hasSum_iteratedIntSeriesTerm`,
  `Papers.«arxiv-2309.03207».iteratedIntSeries_succ_step`: double and `n`-fold repeated integral
  series representations and explicit induction step.

## Source correspondence

* `main.tex` (`arXiv:2309.03207v1`, Sections 2–3):
  - `\eqref{1.5}`: `integral_zero_eq_mul_sub_integral_deriv`.
  - `\eqref{1.6}`: `integral_zero_eq_sum_add_remainder`.
  - `\eqref{1.7}`: `tendsto_sum_ibpIntTerm_of_tendsto_remainder`,
    `hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall`,
    `tendsto_remainder_zero_of_hasFPowerSeriesOnBall`.
  - `\eqref{1.8}`: `tendsto_sum_sub_ibpIntTerm_of_tendsto_remainder`,
    `hasSum_integral_sub_ibpIntTerm`.
  - Example 1: `sum_neg_one_pow_factorial_div_eq`, `hasSum_ibpIntTerm_pow`,
    `hasSum_ibpIntTerm_pow_integral`.
  - Example 2: `hasSum_ibpIntTerm_exp`, `hasSum_ibpIntTerm_exp_integral`.
  - Example 3: `iteratedDeriv_succ_log_real`, `hasSum_telescoping_inv_mul_succ`,
    `hasSum_ibpIntTerm_sub_log`, `hasSum_ibpIntTerm_sub_log_integral`.
  - `\eqref{1.9}`: `hasSum_double_integral_zero`, `double_integral_zero_eq_riemannLiouville`,
    `hasSum_double_integral_zero_riemannLiouville`.
  - `\eqref{1.10}`: `hasSum_iteratedIntSeriesTerm`, `iteratedIntSeries_succ_step`.
-/

public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2309_03207

/-! ### Private Helpers for Smoothness, Power Series, and Termwise Integration -/

private lemma continuousOn_iteratedDeriv_of_isOpen {n k : ℕ} {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n : ℕ) f U) (hkn : k ≤ n) :
    ContinuousOn (iteratedDeriv k f) U :=
  (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hkn) hU.uniqueDiffOn).congr
    fun _ ht ↦ (iteratedDerivWithin_of_isOpen hU ht).symm

private lemma hasDerivAt_iteratedDeriv_of_isOpen {n k : ℕ} {f : ℝ → ℝ} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n : ℕ) f U) (hkn : k < n) (ht : t ∈ U) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f U) U :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hkn) hU.uniqueDiffOn
  have hdat : DifferentiableAt ℝ (iteratedDerivWithin k f U) t :=
    (hdiff t ht).differentiableAt (hU.mem_nhds ht)
  have heq : iteratedDerivWithin k f U =ᶠ[𝓝 t] iteratedDeriv k f := by
    filter_upwards [hU.mem_nhds ht] with y hy
    exact iteratedDerivWithin_of_isOpen hU hy
  rw [iteratedDeriv_succ]
  exact (hdat.congr_of_eventuallyEq heq.symm).hasDerivAt

private lemma ibp_iteratedDeriv_step (k : ℕ) {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (hxU : uIcc 0 x ⊆ U) (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) :
    ∫ t in (0 : ℝ)..x, iteratedDeriv k f t * t ^ k / (k.factorial : ℝ) =
      iteratedDeriv k f x * x ^ (k + 1) / ((k + 1).factorial : ℝ) -
        ∫ t in (0 : ℝ)..x,
          iteratedDeriv (k + 1) f t * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hcont_u' : ContinuousOn (iteratedDeriv (k + 1) f) U :=
    continuousOn_iteratedDeriv_of_isOpen hU hf le_rfl
  have hu' : IntervalIntegrable (iteratedDeriv (k + 1) f) volume 0 x :=
    (hcont_u'.mono hxU).intervalIntegrable
  have hv' : IntervalIntegrable (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ)) volume 0 x :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hu : ∀ t ∈ uIcc 0 x, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t :=
    fun t ht ↦ hasDerivAt_iteratedDeriv_of_isOpen hU hf (Nat.lt_succ_self k) (hxU ht)
  have hv : ∀ t ∈ uIcc 0 x,
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / ((k + 1).factorial : ℝ))
        (t ^ k / (k.factorial : ℝ)) t := by
    intro t _
    have hpow := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
    convert hpow using 1
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _
      (by exact_mod_cast Nat.succ_ne_zero k)]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp_rw [mul_div_assoc'] at hibp ⊢
  simpa only [zero_pow (Nat.succ_ne_zero k), zero_div, mul_zero, sub_zero] using hibp

private lemma norm_sub_le_norm_of_mem_uIcc_zero {x t : ℝ} (ht : t ∈ uIcc 0 x) :
    ‖t - x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  rcases le_total 0 x with hx0 | hx0
  · rw [uIcc_of_le hx0] at ht
    rw [abs_of_nonneg hx0]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [uIcc_of_ge hx0] at ht
    rw [abs_of_nonpos hx0]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma mem_eball_of_mem_uIcc_zero {x t : ℝ} {r : ENNReal} (hx : ‖x‖ₑ < r)
    (ht : t ∈ uIcc 0 x) : t ∈ Metric.eball x r := by
  rw [Metric.mem_eball, eDist_eq_eNorm_sub]
  exact (eNorm_le_iff_norm_le.mpr (norm_sub_le_norm_of_mem_uIcc_zero ht)).trans_lt hx

private lemma mem_eball_of_mem_uIcc {x a b z : ℝ} {r : ENNReal}
    (ha : a ∈ Metric.eball x r) (hb : b ∈ Metric.eball x r) (hz : z ∈ uIcc a b) :
    z ∈ Metric.eball x r := by
  rw [Metric.mem_eball, eDist_eq_eNorm_sub] at ha hb ⊢
  have hle : ‖z - x‖ ≤ max ‖a - x‖ ‖b - x‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hz
      exact abs_le.mpr ⟨by linarith [hz.1, neg_abs_le (a - x), le_max_left |a - x| |b - x|],
        by linarith [hz.2, le_abs_self (b - x), le_max_right |a - x| |b - x|]⟩
    · rw [uIcc_of_ge hab] at hz
      exact abs_le.mpr ⟨by linarith [hz.1, neg_abs_le (b - x), le_max_right |a - x| |b - x|],
        by linarith [hz.2, le_abs_self (a - x), le_max_left |a - x| |b - x|]⟩
  rcases le_max_iff.mp hle with hza | hzb
  · exact (eNorm_le_iff_norm_le.mpr hza).trans_lt ha
  · exact (eNorm_le_iff_norm_le.mpr hzb).trans_lt hb

private lemma coeff_hasFPowerSeriesOnBall {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) (k : ℕ) :
    p.coeff k = iteratedDeriv k f x / (k.factorial : ℝ) := by
  have hsmul := hf.factorial_smul 1 k
  rw [nsmul_eq_mul] at hsmul
  change (k.factorial : ℝ) * p.coeff k = iteratedFDeriv ℝ k f x (fun _ ↦ 1) at hsmul
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hsmul
  rw [← hsmul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private lemma term_hasFPowerSeriesOnBall {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) (k : ℕ) (t : ℝ) :
    p k (fun _ ↦ t - x) = (t - x) ^ k * (iteratedDeriv k f x / (k.factorial : ℝ)) := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
    coeff_hasFPowerSeriesOnBall hf]

private lemma summable_norm_mul_pow_of_enorm_lt {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {x : ℝ} {r : ENNReal} (hr : r ≤ p.radius) (hx : ‖x‖ₑ < r) :
    Summable fun k : ℕ ↦ ‖p k‖ * ‖x‖ ^ k := by
  have hx' : (‖x‖₊ : ENNReal) < p.radius := by
    simpa only [eNorm_eq_nnNorm] using hx.trans_le hr
  simpa only [coe_nnNorm] using p.summable_norm_mul_pow hx'

private lemma hasSum_intervalIntegral_mul_fpowerSeries {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x y : ℝ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) (hy : y ∈ uIcc 0 x)
    (w : C(ℝ, ℝ)) :
    HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..y, w t * p k (fun _ ↦ t - x))
      (∫ t in (0 : ℝ)..y, w t * f t) := by
  let g : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun t ↦ w t * p k (fun _ ↦ t - x), by
      have hp : Continuous fun t : ℝ ↦ p k (fun _ ↦ t - x) := by
        simp_rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
        fun_prop
      exact w.continuous.mul hp⟩
  let Ky : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 y, isCompact_uIcc⟩
  let Kx : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 x, isCompact_uIcc⟩
  let W : ℝ := ‖w.restrict Kx‖
  have hy_sub : uIcc 0 y ⊆ uIcc 0 x := uIcc_subset_uIcc left_mem_uIcc hy
  have hg_bound : ∀ k : ℕ, ‖(g k).restrict Ky‖ ≤ W * (‖p k‖ * ‖x‖ ^ k) := fun k ↦ by
    refine ContinuousMap.norm_le _ (by positivity) |>.2 fun t ↦ ?_
    have hw_le : ‖w t‖ ≤ W := by
      simpa only [ContinuousMap.restrict_apply] using
        ContinuousMap.norm_coe_le_norm (w.restrict Kx) ⟨(t : ℝ), hy_sub t.2⟩
    have hp_le := (p k).le_opNorm (fun _ : Fin k ↦ (t : ℝ) - x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp_le
    have hp_bound : ‖p k (fun _ ↦ (t : ℝ) - x)‖ ≤ ‖p k‖ * ‖x‖ ^ k :=
      hp_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_of_mem_uIcc_zero (hy_sub t.2)) k)
        (norm_nonneg _))
    change ‖w t * p k (fun _ ↦ (t : ℝ) - x)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hw_le hp_bound (norm_nonneg _) (norm_nonneg _)
  have hg_sum : Summable fun k : ℕ ↦ ‖(g k).restrict Ky‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_bound
      ((summable_norm_mul_pow_of_enorm_lt hf.r_le hx).mul_left W)
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hg_sum
  have htsum : ∫ t in (0 : ℝ)..y, ∑' k : ℕ, g k t = ∫ t in (0 : ℝ)..y, w t * f t :=
    intervalIntegral.integral_congr fun t ht ↦
      ((hf.hasSum_sub (mem_eball_of_mem_uIcc_zero hx (hy_sub ht))).mul_left (w t)).tsum_eq
  rw [htsum] at hint
  exact hint

private lemma integral_zero_sub_pow (x : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..x, (t - x) ^ k = (-1 : ℝ) ^ k * x ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) x, zero_sub, sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero k), zero_sub, neg_pow,
    show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ]; ring]
  ring

/-! ### Finite Integration by Parts: Equations (1.5) and (1.6) -/

/-- Single-step integration by parts from `0` to `x`: for `f` of class `C^1` on an open set `U`
containing `uIcc 0 x`, `∫ t in 0..x, f t = f x * x - ∫ t in 0..x, deriv f t * t`. -/
theorem integral_zero_eq_mul_sub_integral_deriv {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (hxU : uIcc 0 x ⊆ U) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ∫ t in (0 : ℝ)..x, f t = f x * x - ∫ t in (0 : ℝ)..x, deriv f t * t := by
  have hstep := ibp_iteratedDeriv_step 0 hxU hU (by simpa using hf)
  simpa using hstep

/-- Finite `n`-step repeated integration by parts from `0` to `x`: for `f` of class `C^(n+1)` on
an open set `U` containing `uIcc 0 x`,
`∫ t in 0..x, f t = (∑ k ∈ Finset.range (n + 1), ibpIntTerm f x k) + (-1)^(n+1) *
∫ t in 0..x, iteratedDeriv (n + 1) f t * t^(n+1) / (n+1)!`. -/
theorem integral_zero_eq_sum_add_remainder (n : ℕ) {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (hxU : uIcc 0 x ⊆ U) (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ∫ t in (0 : ℝ)..x, f t =
      (∑ k ∈ Finset.range (n + 1), ibpIntTerm f x k) +
        (-1 : ℝ) ^ (n + 1) *
          ∫ t in (0 : ℝ)..x,
            iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  induction n with
  | zero =>
    have h0 := integral_zero_eq_mul_sub_integral_deriv hxU hU (by simpa using hf)
    simp only [Finset.range_one, Finset.sum_singleton, ibpIntTerm_def, iteratedDeriv_zero,
      pow_zero, one_mul, pow_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one,
      iteratedDeriv_one, neg_one_mul]
    exact h0
  | succ n ih =>
    have hf_le : ContDiffOn ℝ (n + 1 : ℕ) f U := hf.of_le (by norm_cast; omega)
    rw [ih hf_le, ibp_iteratedDeriv_step (n + 1) hxU hU hf,
      Finset.sum_range_succ (n := n + 1), mul_sub, ibpIntTerm_def, pow_succ (-1 : ℝ) (n + 1)]
    ring

/-! ### Infinite Integration by Parts Series: Equations (1.7) and (1.8) -/

/-- If `f` is `C^∞` on an open set containing `uIcc 0 x` and the repeated integration-by-parts
integral remainder tends to `0`, then the finite partial sums of `ibpIntTerm f x` converge to
`∫ t in 0..x, f t`. -/
theorem tendsto_sum_ibpIntTerm_of_tendsto_remainder {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (hxU : uIcc 0 x ⊆ U) (hU : IsOpen U) (hf : ∀ n : ℕ, ContDiffOn ℝ n f U)
    (hrem : Tendsto
      (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..x, iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), ibpIntTerm f x k) atTop
      (𝓝 (∫ t in (0 : ℝ)..x, f t)) := by
  have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), ibpIntTerm f x k) =
      fun n : ℕ ↦ (∫ t in (0 : ℝ)..x, f t) - (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..x,
          iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    ext n
    exact eq_sub_of_add_eq (integral_zero_eq_sum_add_remainder n hxU hU (hf (n + 1))).symm
  rw [heq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..x, f t)).sub hrem

/-- Analytic series representation of `∫ t in 0..x, f t`: if `f` has a power series expansion
centered at `x` with `‖x‖ₑ < r`, then `∑ k, ibpIntTerm f x k` converges unconditionally to
`∫ t in 0..x, f t`. -/
theorem hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) :
    HasSum (ibpIntTerm f x) (∫ t in (0 : ℝ)..x, f t) := by
  have hint : HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..x, p k (fun _ ↦ t - x))
      (∫ t in (0 : ℝ)..x, f t) := by
    simpa only [ContinuousMap.coe_one, Pi.one_apply, one_mul] using
      hasSum_intervalIntegral_mul_fpowerSeries hf hx right_mem_uIcc 1
  have hterm : ∀ k : ℕ, ∫ t in (0 : ℝ)..x, p k (fun _ ↦ t - x) = ibpIntTerm f x k := fun k ↦ by
    have hfun : (fun t ↦ p k (fun _ ↦ t - x)) =
        fun t ↦ (t - x) ^ k * (iteratedDeriv k f x / (k.factorial : ℝ)) := by
      ext t
      exact term_hasFPowerSeriesOnBall hf k t
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfun, intervalIntegral.integral_mul_const, integral_zero_sub_pow, ibpIntTerm_def,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hk1, hkf]
  simpa only [hterm] using hint

/-- For an analytic function with `HasFPowerSeriesOnBall f p x r` and `‖x‖ₑ < r`, the repeated
integration-by-parts integral remainder tends to `0`. -/
theorem tendsto_remainder_zero_of_hasFPowerSeriesOnBall {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) :
    Tendsto
      (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..x, iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ))
      atTop (𝓝 0) := by
  have hsum_succ : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), ibpIntTerm f x k) atTop
      (𝓝 (∫ t in (0 : ℝ)..x, f t)) :=
    (hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall hf hx).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have hxU : uIcc 0 x ⊆ Metric.eball x r := fun _ ht ↦ mem_eball_of_mem_uIcc_zero hx ht
  have hcd : ∀ n : ℕ, ContDiffOn ℝ n f (Metric.eball x r) := fun _ ↦
    hf.analyticOnNhd.contDiffOn Metric.isOpen_eball.uniqueDiffOn
  have heq :
      (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..x, iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      fun n : ℕ ↦ (∫ t in (0 : ℝ)..x, f t) - ∑ k ∈ Finset.range (n + 1), ibpIntTerm f x k := by
    ext n
    exact eq_sub_of_add_eq'
      (integral_zero_eq_sum_add_remainder n hxU Metric.isOpen_eball (hcd (n + 1))).symm
  rw [heq]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..x, f t)).sub hsum_succ

/-- Difference of repeated integration-by-parts partial sums converges to `∫ t in α..x, f t` when
the remainder terms vanish at both `x` and `α`. -/
theorem tendsto_sum_sub_ibpIntTerm_of_tendsto_remainder {f : ℝ → ℝ} {U₁ U₂ : Set ℝ} {α x : ℝ}
    (hxU : uIcc 0 x ⊆ U₁) (hU₁ : IsOpen U₁) (hf₁ : ∀ n : ℕ, ContDiffOn ℝ n f U₁)
    (hrem₁ : Tendsto
      (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..x, iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ))
      atTop (𝓝 0))
    (hαU : uIcc 0 α ⊆ U₂) (hU₂ : IsOpen U₂) (hf₂ : ∀ n : ℕ, ContDiffOn ℝ n f U₂)
    (hrem₂ : Tendsto
      (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..α, iteratedDeriv (n + 1) f t * t ^ (n + 1) / ((n + 1).factorial : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (ibpIntTerm f x k - ibpIntTerm f α k))
      atTop (𝓝 (∫ t in α..x, f t)) := by
  have hx_tend := tendsto_sum_ibpIntTerm_of_tendsto_remainder hxU hU₁ hf₁ hrem₁
  have hα_tend := tendsto_sum_ibpIntTerm_of_tendsto_remainder hαU hU₂ hf₂ hrem₂
  have h0x : IntervalIntegrable f volume 0 x :=
    ((hf₁ 0).continuousOn.mono hxU).intervalIntegrable
  have h0α : IntervalIntegrable f volume 0 α :=
    ((hf₂ 0).continuousOn.mono hαU).intervalIntegrable
  have hint_eq : (∫ t in (0 : ℝ)..x, f t) - ∫ t in (0 : ℝ)..α, f t = ∫ t in α..x, f t :=
    sub_eq_of_eq_add'
      (intervalIntegral.integral_add_adjacent_intervals h0α (h0α.symm.trans h0x)).symm
  simpa only [Finset.sum_sub_distrib, hint_eq] using hx_tend.sub hα_tend

/-- Analytic series representation of `∫ t in α..x, f t`: if `f` has power series expansions at
`x` with `‖x‖ₑ < r₁` and at `α` with `‖α‖ₑ < r₂`, then
`HasSum (fun k ↦ ibpIntTerm f x k - ibpIntTerm f α k) (∫ t in α..x, f t)`. -/
theorem hasSum_integral_sub_ibpIntTerm {f : ℝ → ℝ}
    {p₁ p₂ : FormalMultilinearSeries ℝ ℝ ℝ} {α x : ℝ} {r₁ r₂ : ENNReal}
    (hf₁ : HasFPowerSeriesOnBall f p₁ x r₁) (hx : ‖x‖ₑ < r₁)
    (hf₂ : HasFPowerSeriesOnBall f p₂ α r₂) (hα : ‖α‖ₑ < r₂) :
    HasSum (fun k ↦ ibpIntTerm f x k - ibpIntTerm f α k) (∫ t in α..x, f t) := by
  have h0x : IntervalIntegrable f volume 0 x :=
    (hf₁.continuousOn.mono fun _ ht ↦ mem_eball_of_mem_uIcc_zero hx ht).intervalIntegrable
  have h0α : IntervalIntegrable f volume 0 α :=
    (hf₂.continuousOn.mono fun _ ht ↦ mem_eball_of_mem_uIcc_zero hα ht).intervalIntegrable
  have hint_eq : (∫ t in (0 : ℝ)..x, f t) - ∫ t in (0 : ℝ)..α, f t = ∫ t in α..x, f t :=
    sub_eq_of_eq_add'
      (intervalIntegral.integral_add_adjacent_intervals h0α (h0α.symm.trans h0x)).symm
  rw [← hint_eq]
  exact (hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall hf₁ hx).sub
    (hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall hf₂ hα)

/-! ### Illustrative Examples: Power, Exponential, and Natural Logarithm -/

/-- Binomial sum identity:
`∑ k ∈ Finset.range (m + 1), (-1)^k * m! / ((k+1)! * (m-k)!) = 1 / (m + 1)`. -/
theorem sum_neg_one_pow_factorial_div_eq (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.factorial : ℝ) / (((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ)) =
      1 / ((m : ℝ) + 1) := by
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hm_ne, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (m.factorial : ℝ) / (((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ)) *
        ((m : ℝ) + 1) =
      (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) := fun k hk ↦ by
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk_le)
    rw [Nat.succ_sub_succ] at hch
    have hchR : (((m + 1).choose (k + 1) : ℕ) : ℝ) *
        (((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ)) = ((m + 1).factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using hch)
    have hden_ne : ((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ) ≠ 0 := by positivity
    have hchR' : (((m + 1).choose (k + 1) : ℕ) : ℝ) =
        ((m + 1).factorial : ℝ) / (((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ)) :=
      (eq_div_iff hden_ne).mpr hchR
    rw [hchR', div_mul_eq_mul_div, mul_assoc, ← Nat.cast_add_one, mul_comm (m.factorial : ℝ),
      ← Nat.cast_mul, ← Nat.factorial_succ]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hbin := add_pow (-1 : ℝ) 1 (m + 1)
  rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow] at hbin
  have hshift :
      ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) * (((m + 1).choose (k + 1) : ℕ) : ℝ) = -1 := by
    linarith [hbin]
  have hneg :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) =
        - ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) * (((m + 1).choose (k + 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hneg, hshift, neg_neg]

/-- Power-rule integration series: `ibpIntTerm (fun t ↦ t ^ m) x` has sum `x ^ (m + 1) / (m + 1)`.
-/
theorem hasSum_ibpIntTerm_pow (m : ℕ) (x : ℝ) :
    HasSum (ibpIntTerm (fun t : ℝ ↦ t ^ m) x) (x ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hsupp : ∀ k ∉ Finset.range (m + 1), ibpIntTerm (fun t : ℝ ↦ t ^ m) x k = 0 := fun k hk ↦ by
    have hlt : m < k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [ibpIntTerm_def, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), ibpIntTerm (fun t : ℝ ↦ t ^ m) x k =
      x ^ (m + 1) / ((m : ℝ) + 1) := by
    have hterm : ∀ k ∈ Finset.range (m + 1), ibpIntTerm (fun t : ℝ ↦ t ^ m) x k =
        x ^ (m + 1) *
          ((-1 : ℝ) ^ k * (m.factorial : ℝ) /
            (((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ))) := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdesc : (m.descFactorial k : ℝ) = (m.factorial : ℝ) / ((m - k).factorial : ℝ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
        exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial hk_le)
      have hpow : x ^ (m - k) * x ^ (k + 1) = x ^ (m + 1) := by
        rw [← pow_add, show m - k + (k + 1) = m + 1 by omega]
      rw [ibpIntTerm_def, iteratedDeriv_pow, hdesc]
      calc (-1 : ℝ) ^ k * ((m.factorial : ℝ) / ((m - k).factorial : ℝ) * x ^ (m - k)) *
            x ^ (k + 1) / ((k + 1).factorial : ℝ)
          = (x ^ (m - k) * x ^ (k + 1)) *
              ((-1 : ℝ) ^ k * (m.factorial : ℝ) /
                (((k + 1).factorial : ℝ) * ((m - k).factorial : ℝ))) := by ring
        _ = _ := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_neg_one_pow_factorial_div_eq,
      mul_one_div]
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hsupp

/-- Power-rule integration series converges to `∫ t in 0..x, t ^ m`. -/
theorem hasSum_ibpIntTerm_pow_integral (m : ℕ) (x : ℝ) :
    HasSum (ibpIntTerm (fun t : ℝ ↦ t ^ m) x) (∫ t in (0 : ℝ)..x, t ^ m) := by
  simpa [integral_pow, zero_pow (Nat.succ_ne_zero m)] using hasSum_ibpIntTerm_pow m x

/-- Exponential integration series: `ibpIntTerm Real.exp x` has sum `Real.exp x - 1`. -/
theorem hasSum_ibpIntTerm_exp (x : ℝ) :
    HasSum (ibpIntTerm Real.exp x) (Real.exp x - 1) := by
  have hexp_sum : HasSum (fun j : ℕ ↦ (-x) ^ j / (j.factorial : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have hshift :
      HasSum (fun k : ℕ ↦ (-x) ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp (-x) - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ (-x) ^ j / (j.factorial : ℝ)) 1).mpr hexp_sum
    simpa using h
  have hneg :
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1).factorial : ℝ))
        (1 - Real.exp (-x)) := by
    have hcongr : (fun k : ℕ ↦ -((-x) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
        fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext k
      rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ) k]
      ring
    simpa only [hcongr, neg_sub] using hshift.neg
  have hmul : HasSum (ibpIntTerm Real.exp x) (Real.exp x * (1 - Real.exp (-x))) := by
    have hterm : ibpIntTerm Real.exp x =
        fun k : ℕ ↦ Real.exp x * ((-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      ext k
      have hder : iteratedDeriv k Real.exp x = Real.exp x := by
        simpa using congrFun (iteratedDeriv_exp_const_mul k 1) x
      rw [ibpIntTerm_def, hder]
      ring
    rw [hterm]
    exact hneg.mul_left (Real.exp x)
  have hval : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rwa [hval] at hmul

/-- Exponential integration series converges to `∫ t in 0..x, Real.exp t`. -/
theorem hasSum_ibpIntTerm_exp_integral (x : ℝ) :
    HasSum (ibpIntTerm Real.exp x) (∫ t in (0 : ℝ)..x, Real.exp t) := by
  simpa [integral_exp, Real.exp_zero] using hasSum_ibpIntTerm_exp x

/-- Higher derivatives of `Real.log` on `(0, ∞)`:
`iteratedDeriv (k + 1) Real.log x = (-1)^k * k! * x ^ (-(k : ℤ) - 1)`. -/
theorem iteratedDeriv_succ_log_real {k : ℕ} {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) Real.log x = (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-(k : ℤ) - 1) := by
  have heq : deriv Real.log =ᶠ[𝓝 x] Inv.inv := by
    filter_upwards [Ioi_mem_nhds hx] with y _
    exact Real.deriv_log y
  rw [iteratedDeriv_succ', heq.iteratedDeriv_eq, iteratedDeriv_eq_iterate, iter_deriv_inv]
  rw [show (-1 - (k : ℤ)) = -(k : ℤ) - 1 by ring]

/-- Telescoping series `∑ k : ℕ, 1 / ((k + 1) * (k + 2)) = 1`. -/
theorem hasSum_telescoping_inv_mul_succ :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hsplit : ∀ k : ℕ,
        (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    simp_rw [hsplit]
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) n
    simpa [Nat.cast_add_one, add_assoc, one_add_one_eq_two] using htel
  simp_rw [hsum]
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub h0

private lemma ibpIntTerm_log_succ {k : ℕ} {x : ℝ} (hx : 0 < x) :
    ibpIntTerm Real.log x (k + 1) =
      -x * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  rw [ibpIntTerm_def, iteratedDeriv_succ_log_real hx]
  have hpow : x ^ (-(k : ℤ) - 1) * x ^ (k + 2) = x := by
    rw [← zpow_natCast x (k + 2), ← zpow_add₀ hx.ne',
      show -(k : ℤ) - 1 + ((k + 2 : ℕ) : ℤ) = (1 : ℤ) by omega, zpow_one]
  have hfact : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul]
    norm_num
  have hk_fact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  calc (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-(k : ℤ) - 1)) *
        x ^ (k + 2) / ((k + 2).factorial : ℝ)
      = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (k.factorial : ℝ) *
          (x ^ (-(k : ℤ) - 1) * x ^ (k + 2)) / ((k + 2).factorial : ℝ) := by ring
    _ = -x * (k.factorial : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ)) := by
        rw [hsign, hpow, hfact]; ring
    _ = -x * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        field_simp [hk_fact_ne, hk1_ne, hk2_ne]

/-- Logarithm integration series: for `0 < x`,
`HasSum (fun k ↦ ibpIntTerm Real.log x k - ibpIntTerm Real.log 1 k) (x * Real.log x - x + 1)`. -/
theorem hasSum_ibpIntTerm_sub_log {x : ℝ} (hx : 0 < x) :
    HasSum (fun k ↦ ibpIntTerm Real.log x k - ibpIntTerm Real.log 1 k)
      (x * Real.log x - x + 1) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have h0 : ibpIntTerm Real.log x 0 - ibpIntTerm Real.log 1 0 = x * Real.log x := by
    simp [ibpIntTerm_def, Real.log_one]
    ring
  have hshift : (fun k : ℕ ↦ ibpIntTerm Real.log x (k + 1) - ibpIntTerm Real.log 1 (k + 1)) =
      fun k : ℕ ↦ -(x - 1) * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    ext k
    rw [ibpIntTerm_log_succ hx, ibpIntTerm_log_succ one_pos]
    ring
  rw [h0, hshift]
  have hval : x * Real.log x - x + 1 - x * Real.log x = -(x - 1) * 1 := by ring
  rw [hval]
  exact hasSum_telescoping_inv_mul_succ.mul_left (-(x - 1))

/-- Logarithm integration series converges to `∫ t in 1..x, Real.log t` for `0 < x`. -/
theorem hasSum_ibpIntTerm_sub_log_integral {x : ℝ} (hx : 0 < x) :
    HasSum (fun k ↦ ibpIntTerm Real.log x k - ibpIntTerm Real.log 1 k)
      (∫ t in (1 : ℝ)..x, Real.log t) := by
  simpa [integral_log, Real.log_one] using hasSum_ibpIntTerm_sub_log hx

/-! ### Double and `n`-Fold Repeated Integrals: Equations (1.9) and (1.10) -/

/-- Double integral series representation: for `HasFPowerSeriesOnBall f p x r` with `‖x‖ₑ < r`,
`HasSum (fun k ↦ (-1)^k * (k + 1) / (k + 2)! * x^(k + 2) * iteratedDeriv k f x)`
`(∫ y in 0..x, ∫ t in 0..y, f t)`. -/
theorem hasSum_double_integral_zero {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ k * ((k : ℝ) + 1) / ((k + 2).factorial : ℝ) * x ^ (k + 2) *
          iteratedDeriv k f x)
      (∫ y in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, f t) := by
  let G : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun y ↦ ∫ t in (0 : ℝ)..y, p k (fun _ ↦ t - x), by
      have hcont : Continuous fun y : ℝ ↦
          (((y - x) ^ (k + 1) - (-x) ^ (k + 1)) / ((k : ℝ) + 1)) *
            (iteratedDeriv k f x / (k.factorial : ℝ)) := by fun_prop
      refine hcont.congr fun y ↦ ?_
      have hfun : (fun t ↦ p k (fun _ ↦ t - x)) =
          fun t ↦ (t - x) ^ k * (iteratedDeriv k f x / (k.factorial : ℝ)) := by
        ext t
        exact term_hasFPowerSeriesOnBall hf k t
      rw [hfun, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) x, zero_sub, integral_pow]⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 x, isCompact_uIcc⟩
  have hsumm : Summable fun k : ℕ ↦ ‖p k‖ * ‖x‖ ^ k :=
    summable_norm_mul_pow_of_enorm_lt hf.r_le hx
  have hG_bound : ∀ k : ℕ, ‖(G k).restrict K‖ ≤ (‖p k‖ * ‖x‖ ^ k) * ‖x‖ := fun k ↦ by
    refine ContinuousMap.norm_le _ (by positivity) |>.2 fun y ↦ ?_
    change ‖∫ t in (0 : ℝ)..y, p k (fun _ ↦ t - x)‖ ≤ (‖p k‖ * ‖x‖ ^ k) * ‖x‖
    have hy_sub : uIcc 0 (y : ℝ) ⊆ uIcc 0 x := uIcc_subset_uIcc left_mem_uIcc y.2
    have hpt : ∀ t ∈ uIoc 0 (y : ℝ), ‖p k (fun _ ↦ t - x)‖ ≤ ‖p k‖ * ‖x‖ ^ k := fun t ht ↦ by
      have hle := (p k).le_opNorm (fun _ : Fin k ↦ t - x)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_norm_of_mem_uIcc_zero (hy_sub (uIoc_subset_uIcc ht))) k)
        (norm_nonneg _))
    have hnorm_y := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hyx : |(y : ℝ) - 0| ≤ ‖x‖ := by
      rw [sub_zero, Real.norm_eq_abs]
      have hy_mem : (y : ℝ) ∈ uIcc 0 x := y.2
      rcases le_total 0 x with hx0 | hx0
      · rw [uIcc_of_le hx0] at hy_mem
        rw [abs_of_nonneg hy_mem.1, abs_of_nonneg hx0]
        exact hy_mem.2
      · rw [uIcc_of_ge hx0] at hy_mem
        rw [abs_of_nonpos hy_mem.2, abs_of_nonpos hx0]
        linarith [hy_mem.1]
    exact hnorm_y.trans (mul_le_mul_of_nonneg_left hyx (by positivity))
  have hG_sum : Summable fun k : ℕ ↦ ‖(G k).restrict K‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hG_bound (hsumm.mul_right ‖x‖)
  have hint_outer := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hG_sum
  have hinner_tsum : ∀ y ∈ uIcc 0 x, ∑' k : ℕ, G k y = ∫ t in (0 : ℝ)..y, f t := fun y hy ↦ by
    change ∑' k : ℕ, ∫ t in (0 : ℝ)..y, p k (fun _ ↦ t - x) = ∫ t in (0 : ℝ)..y, f t
    simpa only [ContinuousMap.coe_one, Pi.one_apply, one_mul] using
      (hasSum_intervalIntegral_mul_fpowerSeries hf hx hy 1).tsum_eq
  have hrhs : ∫ y in (0 : ℝ)..x, ∑' k : ℕ, G k y = ∫ y in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, f t :=
    intervalIntegral.integral_congr hinner_tsum
  have hterm : ∀ k : ℕ, ∫ y in (0 : ℝ)..x, G k y =
      (-1 : ℝ) ^ k * ((k : ℝ) + 1) / ((k + 2).factorial : ℝ) * x ^ (k + 2) *
        iteratedDeriv k f x := fun k ↦ by
    have hG_eq : (fun y : ℝ ↦ G k y) = fun y : ℝ ↦
        (((y - x) ^ (k + 1) - (-x) ^ (k + 1)) / ((k : ℝ) + 1)) *
          (iteratedDeriv k f x / (k.factorial : ℝ)) := by
      ext y
      have hfun : (fun t ↦ p k (fun _ ↦ t - x)) =
          fun t ↦ (t - x) ^ k * (iteratedDeriv k f x / (k.factorial : ℝ)) := by
        ext t
        exact term_hasFPowerSeriesOnBall hf k t
      change ∫ t in (0 : ℝ)..y, p k (fun _ ↦ t - x) = _
      rw [hfun, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) x, zero_sub, integral_pow]
    rw [hG_eq, intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    have hsub_int :
        ∫ y in (0 : ℝ)..x, ((y - x) ^ (k + 1) - (-x) ^ (k + 1)) =
          (-1 : ℝ) ^ k * ((k : ℝ) + 1) / ((k : ℝ) + 2) * x ^ (k + 2) := by
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ (y - x) ^ (k + 1)) volume 0 x :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (-x) ^ (k + 1)) volume 0 x :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub hi1 hi2, integral_zero_sub_pow,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, neg_pow,
        show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by rw [pow_succ]; ring]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp [hk2]
      ring
    rw [hsub_int]
    have hfact : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfact]
    field_simp [hk1, hk2, hkf]
  simpa only [hterm, hrhs] using hint_outer

/-- For `0 ≤ x` and `f` continuous on `Icc 0 x`, the order-`2` Riemann–Liouville integral anchored
at `0` equals the iterated integral `∫ y in 0..x, ∫ t in 0..y, f t`. -/
theorem double_integral_zero_eq_riemannLiouville {f : ℝ → ℝ} {x : ℝ}
    (hx0 : 0 ≤ x) (hf : ContinuousOn f (Icc 0 x)) :
    ∫ y in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, f t = riemannLiouvilleIntegral 2 0 f x := by
  have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos one_pos hf ⟨hx0, le_rfl⟩
  rw [one_add_one_eq_two] at hsemi
  rw [← hsemi, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx0]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx0] at hy
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy.1]

/-- For `0 ≤ x` and `HasFPowerSeriesOnBall f p x r` with `‖x‖ₑ < r`, the order-`2` double
integral series converges to `riemannLiouvilleIntegral 2 0 f x`. -/
theorem hasSum_double_integral_zero_riemannLiouville {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hx0 : 0 ≤ x) (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ k * ((k : ℝ) + 1) / ((k + 2).factorial : ℝ) * x ^ (k + 2) *
          iteratedDeriv k f x)
      (riemannLiouvilleIntegral 2 0 f x) := by
  have hcont : ContinuousOn f (Icc 0 x) :=
    hf.continuousOn.mono fun _ ht ↦ mem_eball_of_mem_uIcc_zero hx (uIcc_of_le hx0 ▸ ht)
  rw [← double_integral_zero_eq_riemannLiouville hx0 hcont]
  exact hasSum_double_integral_zero hf hx

/-- At `n = 2`, `iteratedIntSeriesTerm 2 f x k` equals the `k`-th term of the double-integral
series. -/
theorem iteratedIntSeriesTerm_two (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    iteratedIntSeriesTerm 2 f x k =
      (-1 : ℝ) ^ k * ((k : ℝ) + 1) / ((k + 2).factorial : ℝ) * x ^ (k + 2) *
        iteratedDeriv k f x := by
  rw [iteratedIntSeriesTerm_def, Nat.sub_one, Nat.pred_succ, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hk2, hkf]
  ring

/-- Series representation for the `n`-fold repeated integral (`1 ≤ n`, `0 ≤ x`): for
`HasFPowerSeriesOnBall f p x r` with `‖x‖ₑ < r`,
`HasSum (iteratedIntSeriesTerm n f x) (riemannLiouvilleIntegral (n : ℝ) 0 f x)`. -/
theorem hasSum_iteratedIntSeriesTerm {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hx0 : 0 ≤ x) (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) :
    HasSum (iteratedIntSeriesTerm n f x) (riemannLiouvilleIntegral (n : ℝ) 0 f x) := by
  let w : C(ℝ, ℝ) := ⟨fun t ↦ (x - t) ^ (n - 1) / ((n - 1).factorial : ℝ), by fun_prop⟩
  have hint := hasSum_intervalIntegral_mul_fpowerSeries hf hx right_mem_uIcc w
  have hterm : ∀ k : ℕ, ∫ t in (0 : ℝ)..x, w t * p k (fun _ ↦ t - x) =
      iteratedIntSeriesTerm n f x k := fun k ↦ by
    have hfun : (fun t ↦ w t * p k (fun _ ↦ t - x)) = fun t ↦
        (((n - 1).factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ k * iteratedDeriv k f x / (k.factorial : ℝ))) *
          (x - t) ^ (k + (n - 1)) := by
      ext t
      change ((x - t) ^ (n - 1) / ((n - 1).factorial : ℝ)) * p k (fun _ ↦ t - x) = _
      rw [term_hasFPowerSeriesOnBall hf k t, show t - x = -(x - t) by ring, neg_pow,
        pow_add (x - t) k (n - 1)]
      ring
    have hsub_pow : ∫ t in (0 : ℝ)..x, (x - t) ^ (k + (n - 1)) =
        x ^ (k + n) / ((k + n : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (k + (n - 1))) x, sub_self,
        sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hexp : k + (n - 1) + 1 = k + n := by omega
      rw [hexp, ← Nat.cast_add_one, hexp]
    rw [hfun, intervalIntegral.integral_const_mul, hsub_pow, iteratedIntSeriesTerm_def]
    ring
  have hrl_eq : ∫ t in (0 : ℝ)..x, w t * f t = riemannLiouvilleIntegral (n : ℝ) 0 f x := by
    have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      exact_mod_cast this
    rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx0,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul, hn_eq, add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
    rfl
  simpa only [hterm, hrl_eq] using hint

/-- Explicit induction step for repeated integration series: setting `F y := ∫ t in 0..y, f t`,
for `1 ≤ n`, `0 ≤ x`, and `HasFPowerSeriesOnBall f p x r` with `‖x‖ₑ < r`, both
`riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 f x = riemannLiouvilleIntegral (n : ℝ) 0 F x` and
`iteratedIntSeriesTerm n F x 0 + ∑' k, iteratedIntSeriesTerm n F x (k + 1) =`
`∑' k, iteratedIntSeriesTerm (n + 1) f x k`. -/
theorem iteratedIntSeries_succ_step {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ENNReal}
    (hx0 : 0 ≤ x) (hf : HasFPowerSeriesOnBall f p x r) (hx : ‖x‖ₑ < r) :
    let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, f t
    riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 f x = riemannLiouvilleIntegral (n : ℝ) 0 F x ∧
      iteratedIntSeriesTerm n F x 0 + ∑' k : ℕ, iteratedIntSeriesTerm n F x (k + 1) =
        ∑' k : ℕ, iteratedIntSeriesTerm (n + 1) f x k := by
  intro F
  have hF_rl : riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 f x =
      riemannLiouvilleIntegral (n : ℝ) 0 F x := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcont : ContinuousOn f (Icc 0 x) :=
      hf.continuousOn.mono fun _ ht ↦ mem_eball_of_mem_uIcc_zero hx (uIcc_of_le hx0 ▸ ht)
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hn_pos one_pos hcont
      ⟨hx0, le_rfl⟩
    rw [Nat.cast_add_one, ← hsemi]
    refine riemannLiouvilleIntegral_congr fun y hy ↦ ?_
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1.le]
  refine ⟨hF_rl, ?_⟩
  have h0_mem : (0 : ℝ) ∈ Metric.eball x r := by
    rw [Metric.mem_eball, edist_zero_left]
    exact hx
  have hF_deriv : ∀ y ∈ Metric.eball x r, HasDerivAt F (f y) y := fun y hy ↦ by
    have hy_sub : uIcc 0 y ⊆ Metric.eball x r := fun _ hz ↦ mem_eball_of_mem_uIcc h0_mem hy hz
    have hint_y : IntervalIntegrable f volume 0 y :=
      (hf.continuousOn.mono hy_sub).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter f (𝓝 y) volume :=
      hf.continuousOn.stronglyMeasurableAtFilter Metric.isOpen_eball y hy
    have hcont_y : ContinuousAt f y :=
      hf.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds hy)
    exact intervalIntegral.integral_hasDerivAt_right hint_y hsm hcont_y
  have hderiv_ev : deriv F =ᶠ[𝓝 x] f := by
    filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hf.r_pos)] with y hy
    exact (hF_deriv y hy).deriv
  have hiter_F : ∀ k : ℕ, iteratedDeriv (k + 1) F x = iteratedDeriv k f x := fun k ↦ by
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq]
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hfact_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hn' : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hn_eq
    conv_lhs => rw [hn_eq, Nat.factorial_succ]
    push_cast
    rw [← hn']
  have hterm0 : iteratedIntSeriesTerm n F x 0 =
      ∑' k : ℕ, (x ^ n / (n.factorial : ℝ)) * ibpIntTerm f x k := by
    rw [iteratedIntSeriesTerm_def, iteratedDeriv_zero, pow_zero, one_mul, zero_add,
      Nat.factorial_zero, Nat.cast_one, one_mul]
    have hsum_F := (hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall hf hx).tsum_eq
    change (((n - 1).factorial : ℝ))⁻¹ * (x ^ n / (n : ℝ) * ∫ t in (0 : ℝ)..x, f t) = _
    rw [← hsum_F, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hfact_n]
    ring
  have hs1 : Summable fun k : ℕ ↦ (x ^ n / (n.factorial : ℝ)) * ibpIntTerm f x k :=
    (hasSum_ibpIntTerm_of_hasFPowerSeriesOnBall hf hx).summable.mul_left _
  have hs2 : Summable fun k : ℕ ↦ iteratedIntSeriesTerm n F x (k + 1) := by
    refine .of_norm_bounded
      (g := fun k : ℕ ↦ (((n - 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1)) * (‖p k‖ * ‖x‖ ^ k))
      ((summable_norm_mul_pow_of_enorm_lt hf.r_le hx).mul_left _) fun k ↦ ?_
    rw [iteratedIntSeriesTerm_def, hiter_F k]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hn1 : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    have hrew :
        (((n - 1).factorial : ℝ))⁻¹ *
          ((-1 : ℝ) ^ (k + 1) * x ^ (k + 1 + n) /
            (((k + 1).factorial : ℝ) * ((k + 1 + n : ℕ) : ℝ)) * iteratedDeriv k f x) =
        (-1 : ℝ) ^ (k + 1) *
          (((n - 1).factorial : ℝ)⁻¹ * x ^ (n + 1) /
            (((k : ℝ) + 1) * ((k + 1 + n : ℕ) : ℝ))) *
          ((iteratedDeriv k f x / (k.factorial : ℝ)) * x ^ k) := by
      have hpow : x ^ (k + 1 + n) = x ^ (n + 1) * x ^ k := by
        rw [← pow_add, show n + 1 + k = k + 1 + n by omega]
      rw [hpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp [hkf, hn1]
    rw [hrew]
    simp only [norm_mul, norm_div, norm_inv, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_natCast]
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
    have hk_den : (1 : ℝ) ≤ ((k : ℝ) + 1) * ((k + 1 + n : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by exact_mod_cast (by omega : 1 ≤ k + 1 + n))
    have hcoeff_le : ‖iteratedDeriv k f x‖ / (k.factorial : ℝ) ≤ ‖p k‖ := by
      rw [← Real.norm_natCast k.factorial, ← norm_div, ← coeff_hasFPowerSeriesOnBall hf k,
        FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine mul_le_mul (div_le_self (by positivity) hk_den)
      (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) (by positivity) (by positivity)
  rw [hterm0, ← hs1.tsum_add hs2]
  refine tsum_congr fun k ↦ ?_
  rw [ibpIntTerm_def, iteratedIntSeriesTerm_def, iteratedIntSeriesTerm_def, hiter_F k, hfact_n]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkn1' : ((k + (n + 1) : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) + 1 := by push_cast; ring
  have hkn1_eq : ((k + 1 + n : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) + 1 := by push_cast; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  rw [Nat.add_sub_cancel, hfact_n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    hkn1', hkn1_eq, show k + 1 + n = k + (n + 1) by omega,
    show x ^ (k + (n + 1)) = x ^ (k + 1) * x ^ n by rw [← pow_add]; congr 1; omega,
    pow_succ (-1 : ℝ) k]
  field_simp [hk1, hn_ne, hnf_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  ring

end Papers.arxiv_2309_03207
