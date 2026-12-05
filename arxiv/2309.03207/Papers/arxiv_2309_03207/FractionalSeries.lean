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

public import Papers.arxiv_2309_03207.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fractional Integral and Derivative Series for `arXiv:2309.03207`

Formalizes Section 3 (`\eqref{1.11}`–`\eqref{1.13}`) of Yaremko and Yachmenev
(`arXiv:2309.03207v1`):

1. Analytic Taylor expansions on `[0, x]` for real and complex-valued analytic functions.
2. `\eqref{1.11}`: Riemann–Liouville fractional integral series (`hasSum_rlIntegralSeriesTerm` and
   `hasSum_rlIntegralSeriesTermC`) via dominated convergence on `(0, x)`.
3. Termwise `iteratedDeriv` interchange on an open interval (`iteratedDeriv_tsum_on_isOpen`) and
   uniform Cauchy estimates via `FormalMultilinearSeries.changeOrigin`.
4. `\eqref{1.12}`: Termwise Leibniz formula (`iteratedDeriv_rlIntegralSeriesTerm_eq_sum`,
   `iteratedDeriv_rlIntegralSeriesTermC_eq_sum`) and Chu–Vandermonde reindexing
   (`sum_choose_mul_choose_eq_choose`).
5. `\eqref{1.13}`: Fractional derivative series for positive non-integer, natural-number, negative,
   unified piecewise real, and complex orders (`hasSum_rlDerivSeriesTerm_of_pos_not_nat`,
   `hasSum_rlDerivSeriesTerm_natCast`, `hasSum_rlDerivSeriesTerm_of_neg`,
   `hasSum_rlDerivSeriesTerm`, and `hasSum_rlDerivSeriesTermC`).

## Main declarations

- `Papers.«arxiv-2309.03207».hasSum_rlIntegralSeriesTerm`,
  `Papers.«arxiv-2309.03207».hasSum_rlIntegralSeriesTermC`
- `Papers.«arxiv-2309.03207».iteratedDeriv_tsum_on_isOpen`
- `Papers.«arxiv-2309.03207».iteratedDeriv_rlIntegralSeriesTerm_eq_sum`,
  `Papers.«arxiv-2309.03207».iteratedDeriv_rlIntegralSeriesTermC_eq_sum`,
  `Papers.«arxiv-2309.03207».sum_choose_mul_choose_eq_choose`
- `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_of_pos_not_nat`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_natCast`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_of_neg`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTermC`

## Source correspondence

* `main.tex` (`arXiv:2309.03207v1`, Section 3):
  - `\eqref{1.11}`: `hasSum_rlIntegralSeriesTerm`, `hasSum_rlIntegralSeriesTermC`.
  - `\eqref{1.12}`: `iteratedDeriv_tsum_on_isOpen`, `iteratedDeriv_rlIntegralSeriesTerm_eq_sum`,
    `iteratedDeriv_rlIntegralSeriesTermC_eq_sum`, `sum_choose_mul_choose_eq_choose`.
  - `\eqref{1.13}`: `hasSum_rlDerivSeriesTerm_of_pos_not_nat`,
    `hasSum_rlDerivSeriesTerm_natCast`, `hasSum_rlDerivSeriesTerm_of_neg`,
    `hasSum_rlDerivSeriesTerm`, `hasSum_rlDerivSeriesTermC`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_03207

/-! ### Section 1: Analytic Taylor Expansions on `[0, x]` -/

section AnalyticTaylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The `k`-th diagonal value `p k (fun _ ↦ 1)` of a real analytic power series `p` for `f` at
`x` equals `(k!)⁻¹ • iteratedDeriv k f x`. -/
theorem formalMultilinearSeries_apply_one_eq_inv_factorial_smul_iteratedDeriv
    {f : ℝ → F} {p : FormalMultilinearSeries ℝ ℝ F} {x : ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p x r) (k : ℕ) :
    p k (fun _ ↦ 1) = (k.factorial : ℝ)⁻¹ • iteratedDeriv k f x := by
  have hfact := hf.factorial_smul (1 : ℝ) k
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfact, ← Nat.cast_smul_eq_nsmul ℝ k.factorial,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Real-valued specialization: `(p k fun _ ↦ 1) = iteratedDeriv k f x / k!`. -/
theorem hasFPowerSeriesOnBall_apply_one_real {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {x : ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x r) (k : ℕ) :
    p k (fun _ ↦ 1) = iteratedDeriv k f x / (k.factorial : ℝ) := by
  rw [formalMultilinearSeries_apply_one_eq_inv_factorial_smul_iteratedDeriv hf k, smul_eq_mul,
    div_eq_inv_mul]

/-- Complex-valued specialization: `(p k fun _ ↦ 1) = iteratedDeriv k f x / (k! : ℂ)`. -/
theorem hasFPowerSeriesOnBall_apply_one_complex {f : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ}
    {x : ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p x r) (k : ℕ) :
    p k (fun _ ↦ 1) = iteratedDeriv k f x / (k.factorial : ℂ) := by
  rw [formalMultilinearSeries_apply_one_eq_inv_factorial_smul_iteratedDeriv hf k,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

/-- Absolute convergence of the Taylor majorant `‖f^(k)(x)‖ * |x|^k / k!` whenever `‖x‖ₑ < r`. -/
theorem summable_norm_iteratedDeriv_mul_pow_div_factorial
    {f : ℝ → F} {p : FormalMultilinearSeries ℝ ℝ F} {x : ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    Summable fun k : ℕ ↦ ‖iteratedDeriv k f x‖ * |x| ^ k / (k.factorial : ℝ) := by
  have hpr : (‖x‖₊ : ℝ≥0∞) < p.radius := by
    simpa [eNorm_eq_nnNorm] using hxr.trans_le hf.r_le
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (p.summable_norm_mul_pow hpr)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hcoeff : ‖p k (fun _ ↦ 1)‖ = ‖iteratedDeriv k f x‖ / (k.factorial : ℝ) := by
    rw [formalMultilinearSeries_apply_one_eq_inv_factorial_smul_iteratedDeriv hf k, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hk_pos, div_eq_inv_mul]
  have hle : ‖p k (fun _ ↦ 1)‖ ≤ ‖p k‖ := by
    calc ‖p k fun _ ↦ 1‖ ≤ ‖p k‖ * ∏ _i : Fin k, ‖(1 : ℝ)‖ := (p k).le_opNorm _
      _ = ‖p k‖ := by simp
  calc ‖iteratedDeriv k f x‖ * |x| ^ k / (k.factorial : ℝ)
      = (‖iteratedDeriv k f x‖ / (k.factorial : ℝ)) * |x| ^ k := by ring
    _ = ‖p k (fun _ ↦ 1)‖ * |x| ^ k := by rw [hcoeff]
    _ ≤ ‖p k‖ * ‖x‖ ^ k := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) k)

/-- Backward Taylor expansion centered at `x` on `Icc 0 x` (`0 ≤ x`):
`f t = ∑' k, ((-1)^k * (x - t)^k / k!) • f^(k)(x)`. -/
theorem hasSum_taylor_sub_of_mem_Icc
    {f : ℝ → F} {p : FormalMultilinearSeries ℝ ℝ F} {x : ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) {t : ℝ} (ht : t ∈ Icc 0 x) :
    HasSum (fun k : ℕ ↦ ((-1 : ℝ) ^ k * (x - t) ^ k / (k.factorial : ℝ)) •
      iteratedDeriv k f x) (f t) := by
  have hmem : t - x ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right]
    have hnorm : ‖t - x‖ ≤ ‖x‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2),
        abs_of_nonneg (ht.1.trans ht.2)]
      linarith [ht.1]
    exact (eNorm_le_iff_norm_le.mpr hnorm).trans_lt hxr
  have hsum := hf.hasSum_iteratedFDeriv hmem
  rw [add_sub_cancel] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_smul, show t - x = (-1 : ℝ) * (x - t) by ring, mul_pow,
    div_eq_mul_inv, mul_comm _ ((k.factorial : ℝ)⁻¹)]

/-- Real specialization of `hasSum_taylor_sub_of_mem_Icc`. -/
theorem hasSum_taylor_sub_real_of_mem_Icc
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {x : ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) {t : ℝ} (ht : t ∈ Icc 0 x) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * iteratedDeriv k f x / (k.factorial : ℝ) * (x - t) ^ k)
      (f t) := by
  refine (hasSum_taylor_sub_of_mem_Icc hf hxr ht).congr_fun fun k ↦ ?_
  rw [smul_eq_mul]; ring

/-- Complex specialization of `hasSum_taylor_sub_of_mem_Icc`. -/
theorem hasSum_taylor_sub_complex_of_mem_Icc
    {f : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ} {x : ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) {t : ℝ} (ht : t ∈ Icc 0 x) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * iteratedDeriv k f x / (k.factorial : ℂ) *
      ((x - t : ℝ) : ℂ) ^ k) (f t) := by
  refine (hasSum_taylor_sub_of_mem_Icc hf hxr ht).congr_fun fun k ↦ ?_
  rw [Complex.real_smul]; push_cast; ring

end AnalyticTaylor

/-! ### Private Complexification Compatibility Helpers -/

section Complexification

private lemma deriv_ofReal_comp (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (g y : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · have h : HasDerivAt (Complex.ofRealCLM ∘ g) (Complex.ofRealCLM (deriv g x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h.deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (g y : ℂ)) x := fun h ↦
      hg (Complex.reCLM.differentiableAt.comp x h)
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hg,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ (g y : ℂ)) x = ((iteratedDeriv n g x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y : ℝ ↦ (g y : ℂ)) =
        fun y : ℝ ↦ ((iteratedDeriv n g y : ℝ) : ℂ) := funext ih
    rw [heq, deriv_ofReal_comp]

private lemma rlIntegralC_ofReal (β a : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    rlIntegralC (β : ℂ) a (fun t : ℝ ↦ (f t : ℂ)) y =
      ((riemannLiouvilleIntegral β a f y : ℝ) : ℂ) := by
  rw [rlIntegralC_def, riemannLiouvilleIntegral_def]
  simp only [smul_eq_mul, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hyt : 0 ≤ y - t := sub_nonneg.mpr ht.2.le
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow hyt, Complex.ofReal_sub,
    ← Complex.Gamma_ofReal]
  simp

private lemma rlIntegralSeriesTermC_ofReal (β : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (k : ℕ) :
    rlIntegralSeriesTermC (β : ℂ) (fun t : ℝ ↦ (f t : ℂ)) y k =
      ((rlIntegralSeriesTerm β f y k : ℝ) : ℂ) := by
  rw [rlIntegralSeriesTermC_def, rlIntegralSeriesTerm_def, iteratedDeriv_ofReal_comp]
  push_cast
  rw [Complex.ofReal_cpow hy.le, Complex.Gamma_ofReal]
  push_cast
  rfl

private lemma rlDerivSeriesTermC_ofReal (α : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    rlDerivSeriesTermC (α : ℂ) (fun t : ℝ ↦ (f t : ℂ)) x k =
      ((rlDerivSeriesTerm α f x k : ℝ) : ℂ) := by
  rw [rlDerivSeriesTermC_def, rlDerivSeriesTerm_def, iteratedDeriv_ofReal_comp]
  have hch : Ring.choose (α : ℂ) k = ((Ring.choose α k : ℝ) : ℂ) := by
    simpa using (Ring.map_choose Complex.ofRealHom α k).symm
  rw [hch]
  push_cast
  rw [Complex.ofReal_cpow hx.le, ← Complex.Gamma_ofReal]
  push_cast
  rfl

end Complexification

/-! ### Section 2: `\eqref{1.11}` Riemann–Liouville Fractional Integral Series -/

section IntegralSeries

private lemma integrableOn_sub_rpow_Ioo {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo 0 x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume 0 x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mp h1

private lemma integral_sub_cpow_Ioo {β : ℂ} {x : ℝ} (hβ : 0 < β.re) (hx : 0 ≤ x) :
    ∫ t in Ioo 0 x, ((x - t : ℝ) : ℂ) ^ (β - 1) = (x : ℂ) ^ β / β := by
  have hβne : β ≠ 0 := fun h ↦ by simp [h] at hβ
  rcases eq_or_lt_of_le hx with rfl | _hlt
  · simp [Complex.zero_cpow hβne]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (u : ℂ) ^ (β - 1)) x (a := (0 : ℝ)) (b := x)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, _root_.integral_cpow (Or.inl (by simpa using hβ)), sub_add_cancel,
      Complex.ofReal_zero, Complex.zero_cpow hβne, sub_zero]

/-- **Eq. `\eqref{1.11}` (complex case)**: for `α : ℂ` with `0 < α.re`, `x ≥ 0`, and
`f : ℝ → ℂ` represented by a power series centered at `x` with `‖x‖ₑ < r`, the series
`rlIntegralSeriesTermC α f x` sums to `rlIntegralC α 0 f x`. -/
theorem hasSum_rlIntegralSeriesTermC {f : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ}
    {α : ℂ} {x : ℝ} {r : ℝ≥0∞} (hα : 0 < α.re) (hx : 0 ≤ x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum (rlIntegralSeriesTermC α f x) (rlIntegralC α 0 f x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [rlIntegralC_of_le α le_rfl f]
    refine hasSum_zero.congr_fun fun k ↦ ?_
    have hkα : (k : ℂ) + α ≠ 0 := fun h ↦ by
      have : ((k : ℂ) + α).re = 0 := by rw [h, Complex.zero_re]
      simp only [Complex.add_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simp [rlIntegralSeriesTermC_def, Complex.zero_cpow hkα]
  · let μ : Measure ℝ := volume.restrict (Ioo 0 x)
    let F : ℕ → ℝ → ℂ := fun k t ↦ (((x - t : ℝ) : ℂ) ^ (α - 1) / Complex.Gamma α) *
      ((-1 : ℂ) ^ k * iteratedDeriv k f x / (k.factorial : ℂ) * ((x - t : ℝ) : ℂ) ^ k)
    let bound : ℕ → ℝ → ℝ := fun k t ↦ ((x - t) ^ (α.re - 1) / ‖Complex.Gamma α‖) *
      (‖iteratedDeriv k f x‖ * x ^ k / (k.factorial : ℝ))
    have hsum_maj : Summable fun k : ℕ ↦ ‖iteratedDeriv k f x‖ * x ^ k / (k.factorial : ℝ) := by
      simpa [abs_of_pos hx_pos] using summable_norm_iteratedDeriv_mul_pow_div_factorial hf hxr
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hcpow : ContinuousOn (fun t : ℝ ↦ ((x - t : ℝ) : ℂ) ^ (α - 1)) (Ioo 0 x) := by
        refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
        have hsub : ContinuousAt (fun s : ℝ ↦ ((x - s : ℝ) : ℂ)) t :=
          Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub continuousAt_id)
        refine (_root_.continuousAt_cpow_const (Or.inl ?_)).comp hsub
        simpa [Complex.ofReal_re] using sub_pos.mpr ht.2
      refine (hcpow.div_const _).mul ?_
      have hpoly : ContinuousOn (fun t : ℝ ↦ ((x - t : ℝ) : ℂ) ^ k) (Ioo 0 x) :=
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.pow k
      exact continuousOn_const.mul hpoly
    have h_bound : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖F k t‖ ≤ bound k t := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      dsimp only [F, bound]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxt, Complex.sub_re,
        Complex.one_re]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxt,
        div_mul_eq_mul_div]
      have hpow_le : (x - t) ^ k ≤ x ^ k := pow_le_pow_left₀ hxt.le (by linarith [ht.1]) k
      gcongr
    have bound_summable : ∀ᵐ t ∂μ, Summable fun k ↦ bound k t :=
      ae_of_all μ fun t ↦ hsum_maj.mul_left _
    have bound_integrable : Integrable (fun t ↦ ∑' k, bound k t) μ := by
      simp_rw [bound, tsum_mul_left]
      exact ((integrableOn_sub_rpow_Ioo hα hx_pos.le).div_const _).mul_const _
    have h_lim : ∀ᵐ t ∂μ,
        HasSum (fun k ↦ F k t) ((((x - t : ℝ) : ℂ) ^ (α - 1) / Complex.Gamma α) * f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hasSum_taylor_sub_complex_of_mem_Icc hf hxr (Ioo_subset_Icc_self ht)).mul_left _
    have hdc := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
      bound_summable bound_integrable h_lim
    have hdc' : HasSum (fun k ↦ ∫ t in Ioo 0 x, F k t) (rlIntegralC α 0 f x) := by
      simpa only [rlIntegralC_def, Complex.ofReal_sub, Complex.ofReal_zero] using hdc
    refine hdc'.congr_fun fun k ↦ ?_
    have hint_k : (∫ t in Ioo 0 x, F k t) =
        ((Complex.Gamma α)⁻¹ * ((-1 : ℂ) ^ k * iteratedDeriv k f x / (k.factorial : ℂ))) *
          ∫ t in Ioo 0 x, ((x - t : ℝ) : ℂ) ^ (((k : ℂ) + α) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      have hxtC : ((x - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxt.ne'
      dsimp only [F]
      rw [← Complex.cpow_natCast ((x - t : ℝ) : ℂ) k,
        show (k : ℂ) + α - 1 = (α - 1) + (k : ℂ) by ring, Complex.cpow_add _ _ hxtC]
      ring
    have hkα : 0 < ((k : ℂ) + α).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hint_k, integral_sub_cpow_Ioo hkα hx_pos.le, rlIntegralSeriesTermC_def,
      div_eq_mul_inv, mul_inv]
    ring

/-- **Eq. `\eqref{1.11}` (real case)**: for `α > 0`, `x ≥ 0`, and `f : ℝ → ℝ` represented by a
power series centered at `x` with `‖x‖ₑ < r`, the series `rlIntegralSeriesTerm α f x` sums to
`riemannLiouvilleIntegral α 0 f x`. -/
theorem hasSum_rlIntegralSeriesTerm {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {α x : ℝ} {r : ℝ≥0∞} (hα : 0 < α) (hx : 0 ≤ x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum (rlIntegralSeriesTerm α f x) (riemannLiouvilleIntegral α 0 f x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [riemannLiouvilleIntegral_same]
    refine hasSum_zero.congr_fun fun k ↦ ?_
    have hkα : (k : ℝ) + α ≠ 0 := by positivity
    simp [rlIntegralSeriesTerm_def, Real.zero_rpow hkα]
  · have hfC : HasFPowerSeriesOnBall (fun t : ℝ ↦ (f t : ℂ))
        (Complex.ofRealCLM.compFormalMultilinearSeries p) x r :=
      Complex.ofRealCLM.comp_hasFPowerSeriesOnBall hf
    have hC := hasSum_rlIntegralSeriesTermC (α := (α : ℂ)) (by simpa using hα) hx hfC hxr
    rw [rlIntegralC_ofReal] at hC
    have hterm : rlIntegralSeriesTermC (α : ℂ) (fun t : ℝ ↦ (f t : ℂ)) x =
        fun k : ℕ ↦ ((rlIntegralSeriesTerm α f x k : ℝ) : ℂ) :=
      funext (rlIntegralSeriesTermC_ofReal α f hx_pos)
    rw [hterm] at hC
    exact Complex.hasSum_ofReal.mp hC

end IntegralSeries

/-! ### Section 3: Termwise `iteratedDeriv` and Analytic Uniform Derivative Bounds -/

section UniformIteratedDeriv

/-- Termwise `n`-fold differentiation of a series `∑' k, g k` on an open set `s : Set ℝ` when
every derivative `iteratedDeriv j (g k)` (`j ≤ n`) is uniformly bounded by a summable sequence. -/
theorem iteratedDeriv_tsum_on_isOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s : Set ℝ} (hs : IsOpen s) (n : ℕ) :
    ∀ (g : ℕ → ℝ → F),
      (∀ k : ℕ, ContDiffOn ℝ n (g k) s) →
      (∀ y ∈ s, Summable (fun k : ℕ ↦ g k y)) →
      (∀ j ≤ n, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ k : ℕ, ∀ y ∈ s, ‖iteratedDeriv j (g k) y‖ ≤ u k) →
      ∀ y ∈ s, iteratedDeriv n (fun z ↦ ∑' k : ℕ, g k z) y =
        ∑' k : ℕ, iteratedDeriv n (g k) y := by
  induction n with
  | zero =>
    intro g _ _ _ y _
    simp
  | succ n ih =>
    intro g hcd hsum hbound y hy
    obtain ⟨u₁, hu₁_sum, hu₁⟩ := hbound 1 (by omega)
    have hderiv_unif : TendstoUniformlyOn
        (fun N z ↦ ∑ k ∈ Finset.range N, deriv (g k) z)
        (fun z ↦ ∑' k : ℕ, deriv (g k) z) atTop s :=
      tendstoUniformlyOn_tsum_nat hu₁_sum fun k z hz ↦ by
        simpa [iteratedDeriv_one] using hu₁ k z hz
    have hcd_succ : ∀ k : ℕ, ContDiffOn ℝ ((n : ℕ∞ω) + 1) (g k) s := fun k ↦ by
      have hk := hcd k
      rwa [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast] at hk
    have hhasDeriv_g : ∀ k : ℕ, ∀ z ∈ s, HasDerivAt (g k) (deriv (g k) z) z := by
      intro k z hz
      have hd_on : DifferentiableOn ℝ (g k) s :=
        ((contDiffOn_succ_iff_deriv_of_isOpen hs).mp (hcd_succ k)).1
      exact ((hd_on z hz).differentiableAt (hs.mem_nhds hz)).hasDerivAt
    have hhasDeriv_sum : ∀ z ∈ s, HasDerivAt (fun w ↦ ∑' k : ℕ, g k w)
        (∑' k : ℕ, deriv (g k) z) z := by
      intro z hz
      refine hasDerivAt_of_tendstoUniformlyOn hs hderiv_unif
        (Eventually.of_forall fun N w hw ↦ HasDerivAt.fun_sum fun k _ ↦ hhasDeriv_g k w hw)
        (fun w hw ↦ (hsum w hw).hasSum.tendsto_sum_nat) hz
    have heq_deriv : EqOn (deriv (fun w ↦ ∑' k : ℕ, g k w))
        (fun w ↦ ∑' k : ℕ, deriv (g k) w) s :=
      fun z hz ↦ (hhasDeriv_sum z hz).deriv
    have hcd_deriv : ∀ k : ℕ, ContDiffOn ℝ n (deriv (g k)) s := fun k ↦
      ((contDiffOn_succ_iff_deriv_of_isOpen hs).mp (hcd_succ k)).2.2
    have hsum_deriv : ∀ z ∈ s, Summable (fun k : ℕ ↦ deriv (g k) z) := fun z hz ↦
      Summable.of_norm_bounded hu₁_sum fun k ↦ by simpa [iteratedDeriv_one] using hu₁ k z hz
    have hbound_deriv : ∀ j ≤ n, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ k : ℕ, ∀ z ∈ s, ‖iteratedDeriv j (deriv (g k)) z‖ ≤ u k := by
      intro j hj
      obtain ⟨u, hu_sum, hu⟩ := hbound (j + 1) (Nat.add_le_add_right hj 1)
      refine ⟨u, hu_sum, fun k z hz ↦ ?_⟩
      simpa [iteratedDeriv_succ'] using hu k z hz
    rw [iteratedDeriv_succ', heq_deriv.iteratedDeriv_of_isOpen hs n hy,
      ih (fun k ↦ deriv (g k)) hcd_deriv hsum_deriv hbound_deriv y hy]
    simp_rw [← iteratedDeriv_succ']

private lemma exists_analytic_interval_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} {p : FormalMultilinearSeries ℝ ℝ F}
    {x : ℝ} {r : ℝ≥0∞} (hx : 0 < x) (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    ∃ R₀ δ C₁ : ℝ, x < R₀ ∧ ENNReal.ofReal R₀ < r ∧ 0 < δ ∧ δ ≤ x / 2 ∧
      x + δ < R₀ - δ ∧ 0 < C₁ ∧
      (∀ y ∈ Ioo (x - δ) (x + δ),
        HasFPowerSeriesOnBall f (p.changeOrigin (y - x)) y (r - ‖y - x‖ₑ) ∧
          ‖y‖ₑ < r - ‖y - x‖ₑ) ∧
      (∀ y ∈ Ioo (x - δ) (x + δ), ∀ m : ℕ,
        ‖iteratedDeriv m f y‖ ≤ C₁ * (m.factorial : ℝ) / (R₀ - δ) ^ m) := by
  have hx_lt_r : ENNReal.ofReal x < r := by
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos hx] using hxr
  obtain ⟨R', hxR', hR'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx_lt_r
  let R₀ : ℝ := (R' : ℝ)
  have hxR₀ : x < R₀ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hx.le, ENNReal.coe_lt_coe] at hxR'
    exact hxR'
  have hR₀_pos : 0 < R₀ := hx.trans hxR₀
  have hR₀_r : ENNReal.ofReal R₀ < r := by
    simpa [R₀, ENNReal.ofReal_coe_nnreal] using hR'r
  let δ : ℝ := min (x / 2) ((R₀ - x) / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hx) (by linarith)
  have hδ_le_x2 : δ ≤ x / 2 := min_le_left _ _
  have hδ_le_R : δ ≤ (R₀ - x) / 3 := min_le_right _ _
  have hxδ_lt : x + δ < R₀ - δ := by linarith
  have hR'lt_prad : (R' : ℝ≥0∞) < p.radius := hR'r.trans_le hf.r_le
  obtain ⟨C, hC_pos, hC⟩ :=
    p.norm_le_div_pow_of_pos_of_lt_radius (by exact_mod_cast hR₀_pos) hR'lt_prad
  let C₁ : ℝ := C * R₀ / (R₀ - δ)
  have hR₁_pos : 0 < R₀ - δ := by linarith
  have hC₁_pos : 0 < C₁ := div_pos (mul_pos hC_pos hR₀_pos) hR₁_pos
  refine ⟨R₀, δ, C₁, hxR₀, hR₀_r, hδ_pos, hδ_le_x2, hxδ_lt, hC₁_pos, ?_, ?_⟩
  · intro y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hyx_abs : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyx_enorm : ‖y - x‖ₑ < r := by
      refine lt_of_lt_of_le ?_ hR₀_r.le
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hR₀_pos]
      linarith
    have hf_y : HasFPowerSeriesOnBall f (p.changeOrigin (y - x)) y (r - ‖y - x‖ₑ) := by
      simpa [add_sub_cancel, eNorm_eq_nnNorm] using hf.changeOrigin (y := y - x) hyx_enorm
    have hy_enorm : ‖y‖ₑ < r - ‖y - x‖ₑ := by
      rw [lt_tsub_iff_right, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine lt_of_lt_of_le ?_ hR₀_r.le
      rw [ENNReal.ofReal_lt_ofReal_iff hR₀_pos, abs_of_pos hy_pos]
      linarith [hy.2, hyx_abs]
    exact ⟨hf_y, hy_enorm⟩
  · intro y hy m
    have hyx_abs : |y - x| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyx_enorm : ‖y - x‖ₑ < r := by
      refine lt_of_lt_of_le ?_ hR₀_r.le
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hR₀_pos]
      linarith
    have hyx_lt_prad : (‖y - x‖₊ : ℝ≥0∞) < p.radius := by
      simpa [eNorm_eq_nnNorm] using hyx_enorm.trans_le hf.r_le
    have hf_y : HasFPowerSeriesOnBall f (p.changeOrigin (y - x)) y (r - ‖y - x‖ₑ) := by
      simpa [add_sub_cancel, eNorm_eq_nnNorm] using hf.changeOrigin (y := y - x) hyx_enorm
    have hcoeff : ‖iteratedDeriv m f y‖ ≤ (m.factorial : ℝ) * ‖p.changeOrigin (y - x) m‖ := by
      have hm_eq := formalMultilinearSeries_apply_one_eq_inv_factorial_smul_iteratedDeriv hf_y m
      have hnorm : ‖iteratedDeriv m f y‖ =
          (m.factorial : ℝ) * ‖p.changeOrigin (y - x) m fun _ ↦ 1‖ := by
        rw [hm_eq, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)),
          mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      rw [hnorm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc ‖p.changeOrigin (y - x) m fun _ ↦ 1‖
          ≤ ‖p.changeOrigin (y - x) m‖ * ∏ _i : Fin m, ‖(1 : ℝ)‖ :=
            (p.changeOrigin (y - x) m).le_opNorm _
        _ = ‖p.changeOrigin (y - x) m‖ := by simp
    have hco_le : ‖p.changeOrigin (y - x) m‖ ≤
        ∑' s : (Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }),
          ‖p (m + s.1)‖ * ‖y - x‖ ^ s.1 := by
      have hnn := p.nnNorm_changeOrigin_le m hyx_lt_prad
      have hnn_coe : (‖p.changeOrigin (y - x) m‖₊ : ℝ) ≤
          ((∑' s : (Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }),
            ‖p (m + s.1)‖₊ * ‖y - x‖₊ ^ s.1 : ℝ≥0) : ℝ) := by
        exact_mod_cast hnn
      rw [coe_nnNorm, NNReal.coe_tsum] at hnn_coe
      exact hnn_coe.trans_eq
        (tsum_congr fun s ↦ by simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm])
    have hsum_s : Summable fun s : (Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }) ↦
        ‖p (m + s.1)‖ * ‖y - x‖ ^ s.1 := by
      exact (NNReal.summable_coe.mpr
        (p.changeOriginSeries_summable_aux₂ hyx_lt_prad m)).congr
        fun s ↦ by simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
    have hsig : (∑' s : (Σ l : ℕ, { s : Finset (Fin (m + l)) // s.card = l }),
        ‖p (m + s.1)‖ * ‖y - x‖ ^ s.1) =
        ∑' l : ℕ, ((l + m).choose m : ℝ) * (‖p (m + l)‖ * ‖y - x‖ ^ l) := by
      rw [hsum_s.tsum_sigma]
      refine tsum_congr fun l ↦ ?_
      rw [tsum_fintype]
      exact (Finset.sum_const
        (s := (Finset.univ : Finset { s : Finset (Fin (m + l)) // s.card = l }))
        (‖p (m + l)‖ * ‖y - x‖ ^ l)).trans (by
          rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
            nsmul_eq_mul, add_comm l m, Nat.choose_symm_add])
    have hq_norm : ‖δ / R₀‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hδ_pos hR₀_pos), div_lt_one hR₀_pos]
      linarith
    have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one m hq_norm
    have hbound_l : ∀ l : ℕ, ((l + m).choose m : ℝ) * (‖p (m + l)‖ * ‖y - x‖ ^ l) ≤
        (C / R₀ ^ m) * (((l + m).choose m : ℝ) * (δ / R₀) ^ l) := by
      intro l
      have hpl : ‖p (m + l)‖ ≤ C / R₀ ^ (m + l) := by simpa [R₀] using hC (m + l)
      have hyxl : ‖y - x‖ ^ l ≤ δ ^ l :=
        pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hyx_abs.le) l
      calc ((l + m).choose m : ℝ) * (‖p (m + l)‖ * ‖y - x‖ ^ l)
          ≤ ((l + m).choose m : ℝ) * ((C / R₀ ^ (m + l)) * δ ^ l) := by gcongr
        _ = (C / R₀ ^ m) * (((l + m).choose m : ℝ) * (δ / R₀) ^ l) := by
            rw [pow_add, div_pow]; ring
    have htsum_l : (∑' l : ℕ, ((l + m).choose m : ℝ) * (‖p (m + l)‖ * ‖y - x‖ ^ l)) ≤
        C₁ / (R₀ - δ) ^ m := by
      have hsum_l : Summable fun l : ℕ ↦ ((l + m).choose m : ℝ) * (‖p (m + l)‖ * ‖y - x‖ ^ l) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound_l (hgeom.summable.mul_left _)
      calc (∑' l : ℕ, ((l + m).choose m : ℝ) * (‖p (m + l)‖ * ‖y - x‖ ^ l))
          ≤ ∑' l : ℕ, (C / R₀ ^ m) * (((l + m).choose m : ℝ) * (δ / R₀) ^ l) :=
            hsum_l.tsum_le_tsum hbound_l (hgeom.summable.mul_left _)
        _ = (C / R₀ ^ m) * (1 / (1 - δ / R₀) ^ (m + 1)) := by
            rw [tsum_mul_left, hgeom.tsum_eq]
        _ = C₁ / (R₀ - δ) ^ m := by
            dsimp only [C₁]
            have h1δ : 1 - δ / R₀ = (R₀ - δ) / R₀ := by field_simp [hR₀_pos.ne']
            rw [h1δ, div_pow, one_div_div, pow_succ, pow_succ]
            field_simp [hR₀_pos.ne', hR₁_pos.ne']
    have hco_C₁ : ‖p.changeOrigin (y - x) m‖ ≤ C₁ / (R₀ - δ) ^ m :=
      hco_le.trans (hsig ▸ htsum_l)
    calc ‖iteratedDeriv m f y‖ ≤ (m.factorial : ℝ) * ‖p.changeOrigin (y - x) m‖ := hcoeff
      _ ≤ (m.factorial : ℝ) * (C₁ / (R₀ - δ) ^ m) :=
          mul_le_mul_of_nonneg_left hco_C₁ (Nat.cast_nonneg _)
      _ = C₁ * (m.factorial : ℝ) / (R₀ - δ) ^ m := by ring

private lemma summable_add_one_pow_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ m * q ^ k := by
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hu : (fun k : ℕ ↦ (((k + 1) ^ m : ℕ) : ℝ)) =O[atTop] (fun k : ℕ ↦ ((k ^ m : ℕ) : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(2 : ℝ) ^ m, ?_⟩
    filter_upwards [Ici_mem_atTop 1] with k hk
    have hk' : 1 ≤ k := hk
    have hle : ((k + 1) ^ m : ℕ) ≤ (2 * k) ^ m := Nat.pow_le_pow_left (by omega) m
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (((k + 1) ^ m : ℕ) : ℝ) ≤ (((2 * k) ^ m : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (2 : ℝ) ^ m * ((k ^ m : ℕ) : ℝ) := by push_cast; ring
  have hs := summable_norm_mul_geometric_of_norm_lt_one (k := m) hq_norm hu
  refine hs.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  push_cast
  ring

private lemma add_factorial_le_pow_mul_factorial {n b : ℕ} (hb : b ≤ n) (k : ℕ) :
    ((k + b).factorial : ℝ) ≤ (n + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ n * (k.factorial : ℝ) := by
  have h1 : ∀ c : ℕ, c ≤ n →
      ((k + c).factorial : ℝ) ≤ (n + 1 : ℝ) ^ c * (k + 1 : ℝ) ^ c * (k.factorial : ℝ) := by
    intro c hc
    induction c with
    | zero => simp
    | succ c ih =>
      have hkc : k + c + 1 ≤ (n + 1) * (k + 1) := by nlinarith
      have hkcR : (k + c + 1 : ℝ) ≤ (n + 1 : ℝ) * (k + 1 : ℝ) := by exact_mod_cast hkc
      calc ((k + (c + 1)).factorial : ℝ)
          = (k + c + 1 : ℝ) * ((k + c).factorial : ℝ) := by
            rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
        _ ≤ ((n + 1 : ℝ) * (k + 1 : ℝ)) *
              ((n + 1 : ℝ) ^ c * (k + 1 : ℝ) ^ c * (k.factorial : ℝ)) := by
            gcongr
            exact ih (Nat.le_of_succ_le hc)
        _ = (n + 1 : ℝ) ^ (c + 1) * (k + 1 : ℝ) ^ (c + 1) * (k.factorial : ℝ) := by
            rw [pow_succ, pow_succ]; ring
  have hle := h1 b hb
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc ((k + b).factorial : ℝ) ≤ (n + 1 : ℝ) ^ b * (k + 1 : ℝ) ^ b * (k.factorial : ℝ) := hle
    _ ≤ (n + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ n * (k.factorial : ℝ) := by gcongr

private lemma norm_prod_nat_add_sub_le {m n : ℕ} (hm : m ≤ n) (z : ℂ) (k : ℕ) :
    ‖∏ i ∈ Finset.range m, ((k : ℂ) + z - (i : ℂ))‖ ≤
      (1 + ‖z‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n := by
  have hfac : ∀ i ∈ Finset.range m,
      ‖(k : ℂ) + z - (i : ℂ)‖ ≤ (1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ) := by
    intro i hi
    have hi_le : (i : ℝ) ≤ n := by
      exact_mod_cast (Finset.mem_range.mp hi).le.trans hm
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    calc ‖(k : ℂ) + z - (i : ℂ)‖
        ≤ ‖(k : ℂ) + z‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖(k : ℂ)‖ + ‖z‖) + ‖(i : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = (k : ℝ) + ‖z‖ + (i : ℝ) := by simp
      _ ≤ (k + 1 : ℝ) + (‖z‖ + (n : ℝ)) * (k + 1 : ℝ) := by
          have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
          nlinarith [norm_nonneg z]
      _ = (1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ) := by ring
  have hprod : ‖∏ i ∈ Finset.range m, ((k : ℂ) + z - (i : ℂ))‖ ≤
      ((1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ)) ^ m := by
    rw [norm_prod]
    calc ∏ i ∈ Finset.range m, ‖(k : ℂ) + z - (i : ℂ)‖
        ≤ ∏ _i ∈ Finset.range m, ((1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ)) := by
          gcongr with i hi
          exact hfac i hi
      _ = ((1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ)) ^ m := by
          rw [Finset.prod_const, Finset.card_range]
  have hbase : 1 ≤ (1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ) := by
    have h1 : 1 ≤ 1 + ‖z‖ + (n : ℝ) := by linarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  calc ‖∏ i ∈ Finset.range m, ((k : ℂ) + z - (i : ℂ))‖
      ≤ ((1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ)) ^ m := hprod
    _ ≤ ((1 + ‖z‖ + (n : ℝ)) * (k + 1 : ℝ)) ^ n := pow_le_pow_right₀ hbase hm
    _ = (1 + ‖z‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n := mul_pow _ _ _

private lemma contDiffAt_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (n : ℕ) :
    ∀ k : ℕ, ContDiffAt ℝ ((n + k : ℕ) : ℕ∞ω) f x →
      ContDiffAt ℝ (n : ℕ∞ω) (iteratedDeriv k f) x
  | 0, hf => by simpa using hf
  | k + 1, hf => by
    have hf' : ContDiffAt ℝ ((n + k : ℕ) : ℕ∞ω) (deriv f) x :=
      hf.derivWithin (by norm_cast)
    simpa [iteratedDeriv_succ'] using contDiffAt_iteratedDeriv n k hf'

private lemma contDiffAt_ofReal_cpow_const {m : ℕ∞ω} {x : ℝ} (hx : 0 < x) (γ : ℂ) :
    ContDiffAt ℝ m (fun y : ℝ ↦ (y : ℂ) ^ γ) x := by
  have hev : (fun y : ℝ ↦ (y : ℂ) ^ γ) =ᶠ[𝓝 x]
      fun y : ℝ ↦ Complex.exp (γ * (Real.log y : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hy).ne'),
      ← Complex.ofReal_log (mem_Ioi.mp hy).le, mul_comm]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hexp : ContDiff ℝ m Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := m)).restrict_scalars ℝ
  have hlog : ContDiffAt ℝ m (fun y : ℝ ↦ (Real.log y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.log hx.ne')
  exact hexp.contDiffAt.comp x (contDiffAt_const.mul hlog)

private lemma iteratedDeriv_ofReal_cpow_const (j : ℕ) {x : ℝ} (hx : 0 < x) (γ : ℂ) :
    iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ γ) x =
      (∏ i ∈ Finset.range j, (γ - (i : ℂ))) * (x : ℂ) ^ (γ - (j : ℂ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ γ) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (∏ i ∈ Finset.range j, (γ - (i : ℂ))) * (y : ℂ) ^ (γ - (j : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih (mem_Ioi.mp hy)
    have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (γ - (j : ℂ)))
        ((γ - (j : ℂ)) * (x : ℂ) ^ (γ - (j : ℂ) - 1)) x := by
      by_cases h0 : γ - (j : ℂ) = 0
      · simp only [h0, Complex.cpow_zero, zero_mul]
        exact hasDerivAt_const x (1 : ℂ)
      · exact hasDerivAt_ofReal_cpow_const hx.ne' h0
    have hmul := hd.const_mul (∏ i ∈ Finset.range j, (γ - (i : ℂ)))
    rw [(hmul.congr_of_eventuallyEq hev).deriv, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show γ - ((j : ℂ) + 1) = γ - (j : ℂ) - 1 by ring]
    ring

private lemma rlIntegralSeriesTermC_uniform_deriv_bound {f : ℝ → ℂ}
    {p : FormalMultilinearSeries ℝ ℝ ℂ} {n : ℕ} {α : ℂ} {x : ℝ} {r : ℝ≥0∞}
    (hx : 0 < x) (hα : α.re < (n : ℝ))
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < x - δ ∧
      (∀ y ∈ Ioo (x - δ) (x + δ),
        rlIntegralC ((n : ℂ) - α) 0 f y =
          ∑' k : ℕ, rlIntegralSeriesTermC ((n : ℂ) - α) f y k) ∧
      (∀ k : ℕ, ContDiffOn ℝ n (fun y ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f y k)
        (Ioo (x - δ) (x + δ))) ∧
      (∀ y ∈ Ioo (x - δ) (x + δ),
        Summable fun k : ℕ ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f y k) ∧
      (∀ j ≤ n, ∃ u : ℕ → ℝ, Summable u ∧
        ∀ k : ℕ, ∀ y ∈ Ioo (x - δ) (x + δ),
          ‖iteratedDeriv j (fun z ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f z k) y‖ ≤ u k) := by
  obtain ⟨R₀, δ, C₁, _, _, hδ_pos, hδ_x2, hxδ_lt, hC₁_pos, hf_ball, hf_deriv⟩ :=
    exists_analytic_interval_bound hx hf hxr
  let s : Set ℝ := Ioo (x - δ) (x + δ)
  let β : ℂ := (n : ℂ) - α
  have hβ : 0 < β.re := by simpa [β] using sub_pos.mpr hα
  have hR₁_pos : 0 < R₀ - δ := by linarith
  have h_sum_eq : ∀ y ∈ s,
      HasSum (rlIntegralSeriesTermC β f y) (rlIntegralC β 0 f y) := by
    intro y hy
    obtain ⟨hf_y, hy_r⟩ := hf_ball y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    exact hasSum_rlIntegralSeriesTermC hβ hy_pos.le hf_y hy_r
  refine ⟨δ, hδ_pos, by linarith, fun y hy ↦ (h_sum_eq y hy).tsum_eq.symm, ?_,
    fun y hy ↦ (h_sum_eq y hy).summable, ?_⟩
  · intro k y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hfan : ContDiffAt ℝ ⊤ f y := (hf_ball y hy).1.analyticAt.contDiffAt
    have hfk : ContDiffAt ℝ (n : ℕ∞ω) (iteratedDeriv k f) y :=
      contDiffAt_iteratedDeriv n k (hfan.of_le le_top)
    have hpow : ContDiffAt ℝ (n : ℕ∞ω) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y :=
      contDiffAt_ofReal_cpow_const hy_pos ((k : ℂ) + β)
    have hprod : ContDiffAt ℝ (n : ℕ∞ω)
        (fun z : ℝ ↦ (Complex.Gamma β)⁻¹ *
          ((-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β))) *
          (iteratedDeriv k f z * (z : ℂ) ^ ((k : ℂ) + β))) y :=
      contDiffAt_const.mul (hfk.mul hpow)
    have hcongr : (fun z : ℝ ↦ rlIntegralSeriesTermC β f z k) =
        fun z : ℝ ↦ (Complex.Gamma β)⁻¹ *
          ((-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β))) *
          (iteratedDeriv k f z * (z : ℂ) ^ ((k : ℂ) + β)) := by
      ext z; rw [rlIntegralSeriesTermC_def]; ring
    rw [hcongr]
    exact hprod.contDiffWithinAt
  · intro j hj
    let q : ℝ := (x + δ) / (R₀ - δ)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := (div_lt_one hR₁_pos).mpr hxδ_lt
    let C₀ : ℝ := ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ * C₁
    let M : ℝ := C₀ * ∑ b ∈ Finset.range (j + 1),
      (j.choose b : ℝ) * (1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n *
      max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ))) ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) /
      (R₀ - δ) ^ b
    refine ⟨fun k ↦ M * (k + 1 : ℝ) ^ (2 * n) * q ^ k,
      ((summable_add_one_pow_mul_pow hq0 hq1 (2 * n)).mul_left M).congr
        (fun k ↦ by ring), ?_⟩
    intro k y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hy_lo : x / 2 ≤ y := by linarith [hy.1]
    have hy_hi : y ≤ x + δ := hy.2.le
    have hfan : ContDiffAt ℝ ⊤ f y := (hf_ball y hy).1.analyticAt.contDiffAt
    have hfk : ContDiffAt ℝ (j : ℕ∞ω) (iteratedDeriv k f) y :=
      contDiffAt_iteratedDeriv j k (hfan.of_le le_top)
    have hpow : ContDiffAt ℝ (j : ℕ∞ω) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y :=
      contDiffAt_ofReal_cpow_const hy_pos ((k : ℂ) + β)
    have hcongr : (fun z : ℝ ↦ rlIntegralSeriesTermC β f z k) =
        fun z : ℝ ↦ ((Complex.Gamma β)⁻¹ *
          ((-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β)))) *
          (iteratedDeriv k f z * (z : ℂ) ^ ((k : ℂ) + β)) := by
      ext z; rw [rlIntegralSeriesTermC_def]; ring
    rw [hcongr, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_mul (𝕜 := ℝ) hfk hpow]
    have hsum_bd : ‖∑ b ∈ Finset.range (j + 1),
        j.choose b * iteratedDeriv b (iteratedDeriv k f) y *
          iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖ ≤
        ∑ b ∈ Finset.range (j + 1),
          (j.choose b : ℝ) * ‖iteratedDeriv (k + b) f y‖ *
            ‖iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      have hcomp : iteratedDeriv b (iteratedDeriv k f) y = iteratedDeriv (k + b) f y := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply, add_comm]
      rw [hcomp, norm_mul, norm_mul, Complex.norm_natCast]
    have hterm_bd : ∀ b ∈ Finset.range (j + 1),
        ((k.factorial : ℝ)⁻¹ * (‖iteratedDeriv (k + b) f y‖ *
          ‖iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖)) ≤
        C₁ * ((1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n *
          max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ))) ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) /
          (R₀ - δ) ^ b) * (k + 1 : ℝ) ^ (2 * n) * q ^ k := by
      intro b hb
      have hb_le : b ≤ n := (Finset.mem_range_succ_iff.mp hb).trans hj
      have hjb_le : j - b ≤ n := (Nat.sub_le j b).trans hj
      have hpow_der := iteratedDeriv_ofReal_cpow_const (j - b) hy_pos ((k : ℂ) + β)
      have hy_rpow_eq : y ^ ((k : ℝ) + β.re - ((j - b : ℕ) : ℝ)) =
          y ^ k * y ^ (β.re - ((j - b : ℕ) : ℝ)) := by
        rw [show (k : ℝ) + β.re - ((j - b : ℕ) : ℝ) = (k : ℝ) + (β.re - ((j - b : ℕ) : ℝ)) by ring,
          Real.rpow_add hy_pos, Real.rpow_natCast]
      have hy_k_le : y ^ k ≤ (x + δ) ^ k := pow_le_pow_left₀ hy_pos.le hy_hi k
      have hy_rem_le : y ^ (β.re - ((j - b : ℕ) : ℝ)) ≤
          max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ))) ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) := by
        rcases le_total 0 (β.re - ((j - b : ℕ) : ℝ)) with hp | hp
        · exact (Real.rpow_le_rpow hy_pos.le hy_hi hp).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos hx) hy_lo hp).trans (le_max_left _ _)
      have hf_kb := hf_deriv y hy (k + b)
      have hfact_kb := add_factorial_le_pow_mul_factorial hb_le k
      have hprod_jb := norm_prod_nat_add_sub_le hjb_le β k
      have hnorm_pow_der : ‖iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖ ≤
          (1 + ‖β‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n *
            ((x + δ) ^ k *
              max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ)))) := by
        rw [hpow_der, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]
        rw [hy_rpow_eq]
        have hnonneg : 0 ≤ y ^ k * y ^ (β.re - ((j - b : ℕ) : ℝ)) :=
          mul_nonneg (pow_nonneg hy_pos.le k) (Real.rpow_nonneg hy_pos.le _)
        exact mul_le_mul hprod_jb (mul_le_mul hy_k_le hy_rem_le (Real.rpow_nonneg hy_pos.le _)
          (pow_nonneg (by positivity) k)) hnonneg (by positivity)
      have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc (k.factorial : ℝ)⁻¹ * (‖iteratedDeriv (k + b) f y‖ *
            ‖iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖)
          ≤ (k.factorial : ℝ)⁻¹ * ((C₁ * ((k + b).factorial : ℝ) / (R₀ - δ) ^ (k + b)) *
              ((1 + ‖β‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n * ((x + δ) ^ k *
                max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                  ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ)))))) := by gcongr
        _ ≤ (k.factorial : ℝ)⁻¹ *
              ((C₁ * ((n + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ n * (k.factorial : ℝ)) /
                (R₀ - δ) ^ (k + b)) *
              ((1 + ‖β‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n * ((x + δ) ^ k *
                max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                  ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ)))))) := by gcongr
        _ = C₁ * ((1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n *
              max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) /
              (R₀ - δ) ^ b) * (k + 1 : ℝ) ^ (2 * n) * q ^ k := by
            dsimp only [q]
            rw [pow_add, div_pow, two_mul, pow_add]
            field_simp [hfact_pos.ne', hR₁_pos.ne']
    have hpre : ‖(Complex.Gamma β)⁻¹ * ((-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β)))‖ ≤
        ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ * (k.factorial : ℝ)⁻¹ := by
      have hkβ_re : β.re ≤ ‖(k : ℂ) + β‖ := by
        calc β.re ≤ (k : ℝ) + β.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
          _ = ((k : ℂ) + β).re := by simp
          _ ≤ ‖(k : ℂ) + β‖ := Complex.re_le_norm _
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul,
        Complex.norm_natCast]
      have hinv : ‖(k : ℂ) + β‖⁻¹ ≤ β.re⁻¹ := inv_anti₀ hβ hkβ_re
      calc ‖(Complex.Gamma β)⁻¹‖ * (1 / ((k.factorial : ℝ) * ‖(k : ℂ) + β‖))
          = ‖(Complex.Gamma β)⁻¹‖ * ‖(k : ℂ) + β‖⁻¹ * (k.factorial : ℝ)⁻¹ := by ring
        _ ≤ ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ * (k.factorial : ℝ)⁻¹ := by gcongr
    rw [norm_mul]
    calc ‖(Complex.Gamma β)⁻¹ * ((-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β)))‖ *
          ‖∑ b ∈ Finset.range (j + 1),
            j.choose b * iteratedDeriv b (iteratedDeriv k f) y *
              iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖
        ≤ (‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ * (k.factorial : ℝ)⁻¹) *
            ∑ b ∈ Finset.range (j + 1),
              (j.choose b : ℝ) * ‖iteratedDeriv (k + b) f y‖ *
                ‖iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖ := by gcongr
      _ = ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ *
            ∑ b ∈ Finset.range (j + 1),
              (j.choose b : ℝ) * ((k.factorial : ℝ)⁻¹ * (‖iteratedDeriv (k + b) f y‖ *
                ‖iteratedDeriv (j - b) (fun z : ℝ ↦ (z : ℂ) ^ ((k : ℂ) + β)) y‖)) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
      _ ≤ ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ *
            ∑ b ∈ Finset.range (j + 1),
              (j.choose b : ℝ) * (C₁ * ((1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n *
                max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                  ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) /
                (R₀ - δ) ^ b) * (k + 1 : ℝ) ^ (2 * n) * q ^ k) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hterm_bd b hb) (Nat.cast_nonneg _)
      _ = M * (k + 1 : ℝ) ^ (2 * n) * q ^ k := by
          dsimp only [M, C₀]
          have hfin : (∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) *
              (C₁ * ((1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n *
                max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                  ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) / (R₀ - δ) ^ b) *
                (k + 1 : ℝ) ^ (2 * n) * q ^ k)) =
              (C₁ * ∑ b ∈ Finset.range (j + 1),
                (j.choose b : ℝ) * (1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n *
                max ((x / 2) ^ (β.re - ((j - b : ℕ) : ℝ)))
                  ((x + δ) ^ (β.re - ((j - b : ℕ) : ℝ))) / (R₀ - δ) ^ b) *
                (k + 1 : ℝ) ^ (2 * n) * q ^ k := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
          rw [hfin]
          ring

end UniformIteratedDeriv

/-! ### Section 4: `\eqref{1.12}` Termwise Leibniz Rule and Chu–Vandermonde Reindexing -/

section LeibnizAndReindexing

private lemma complex_gamma_add_nat_eq_prod_mul_gamma (k : ℕ) {z : ℂ}
    (hz : ∀ j < k, z + (j : ℂ) ≠ 0) :
    Complex.Gamma (z + (k : ℂ)) = (∏ j ∈ Finset.range k, (z + (j : ℂ))) * Complex.Gamma z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Complex.Gamma_add_one _ (hz k (Nat.lt_succ_self k)),
      ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj), Finset.prod_range_succ]
    ring

private lemma choose_sub_natCast_div_complexGamma {n k b : ℕ} (hb : b ≤ n)
    {α : ℂ} (hα : α.re < (n : ℝ)) :
    Ring.choose (α - (n : ℂ)) k / Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1) =
      (Complex.Gamma ((n : ℂ) - α))⁻¹ * (-1 : ℂ) ^ k /
        ((k.factorial : ℂ) * ((k : ℂ) + (n : ℂ) - α)) *
        ∏ j ∈ Finset.range (n - b), ((k : ℂ) + (n : ℂ) - α - (j : ℂ)) := by
  let z : ℂ := (k : ℂ) + (b : ℂ) - α + 1
  have hkn_re : 0 < ((k : ℂ) + (n : ℂ) - α).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnα_re : 0 < ((n : ℂ) - α).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hkn_ne : (k : ℂ) + (n : ℂ) - α ≠ 0 := fun h ↦ by simp [h] at hkn_re
  have hGnα_ne : Complex.Gamma ((n : ℂ) - α) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnα_re
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hz_add : z + ((n - b : ℕ) : ℂ) = (k : ℂ) + (n : ℂ) - α + 1 := by
    rw [Nat.cast_sub hb]
    dsimp only [z]
    ring
  have hprod_eq : (∏ j ∈ Finset.range (n - b), ((k : ℂ) + (n : ℂ) - α - (j : ℂ))) =
      ∏ j ∈ Finset.range (n - b), (z + (j : ℂ)) := by
    rw [← Finset.prod_range_reflect (fun j ↦ z + (j : ℂ)) (n - b)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)),
      Nat.cast_sub (Nat.one_le_of_lt (Finset.mem_range.mp hj)), Nat.cast_one, Nat.cast_sub hb]
    dsimp only [z]
    ring
  by_cases hz_pole : ∃ m : ℕ, z = -(m : ℂ)
  · obtain ⟨m, hm⟩ := hz_pole
    have hm_lt : m < n - b := by
      have hre : (z + ((n - b : ℕ) : ℂ)).re = ((k : ℂ) + (n : ℂ) - α + 1).re :=
        congrArg Complex.re hz_add
      rw [hm] at hre
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.sub_re,
        Complex.one_re] at hre
      have hm_real : (m : ℝ) + 1 < ((n - b : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hm_nat : m + 1 < n - b := by exact_mod_cast hm_real
      omega
    have hprod_zero : (∏ j ∈ Finset.range (n - b), (z + (j : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt) (by rw [hm, neg_add_cancel])
    rw [hprod_eq, hprod_zero, mul_zero]
    change Ring.choose (α - (n : ℂ)) k / Complex.Gamma z = 0
    rw [hm, Complex.Gamma_neg_nat_eq_zero, div_zero]
  · have hz_ne : ∀ m : ℕ, z ≠ -(m : ℂ) := not_exists.mp hz_pole
    have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz_ne
    have hG_add_z : Complex.Gamma ((k : ℂ) + (n : ℂ) - α + 1) =
        (∏ j ∈ Finset.range (n - b), (z + (j : ℂ))) * Complex.Gamma z := by
      rw [← hz_add]
      exact complex_gamma_add_nat_eq_prod_mul_gamma (n - b) fun j _ h ↦
        hz_ne j (eq_neg_of_add_eq_zero_left h)
    have hG_kn : Complex.Gamma ((k : ℂ) + (n : ℂ) - α + 1) =
        ((k : ℂ) + (n : ℂ) - α) *
          ((∏ i ∈ Finset.range k, ((n : ℂ) - α + (i : ℂ))) * Complex.Gamma ((n : ℂ) - α)) := by
      rw [Complex.Gamma_add_one _ hkn_ne, show (k : ℂ) + (n : ℂ) - α = (n : ℂ) - α + (k : ℂ) by
        ring, complex_gamma_add_nat_eq_prod_mul_gamma k fun i _ h ↦ by
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) i]]
    have hchoose : (-1 : ℂ) ^ k * ∏ i ∈ Finset.range k, ((n : ℂ) - α + (i : ℂ)) =
        (k.factorial : ℂ) * Ring.choose (α - (n : ℂ)) k := by
      rw [← fallingFactorial_eq_factorial_mul_choose, fallingFactorial_def]
      have hneg1 : (-1 : ℂ) ^ k = ∏ _i ∈ Finset.range k, (-1 : ℂ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hneg1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    have hG_kn' : Complex.Gamma ((k : ℂ) + (n : ℂ) - α + 1) * (-1 : ℂ) ^ k =
        ((k : ℂ) + (n : ℂ) - α) * ((k.factorial : ℂ) * Ring.choose (α - (n : ℂ)) k) *
          Complex.Gamma ((n : ℂ) - α) := by
      rw [hG_kn, ← hchoose]
      ring
    have h_eq : ((∏ j ∈ Finset.range (n - b), (z + (j : ℂ))) * Complex.Gamma z) * (-1 : ℂ) ^ k =
        ((k : ℂ) + (n : ℂ) - α) * ((k.factorial : ℂ) * Ring.choose (α - (n : ℂ)) k) *
          Complex.Gamma ((n : ℂ) - α) := by
      rw [← hG_add_z, hG_kn']
    rw [hprod_eq]
    have hneg1_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [div_eq_iff hGz_ne]
    calc Ring.choose (α - (n : ℂ)) k
        = (Ring.choose (α - (n : ℂ)) k * (↑k ! * (↑k + ↑n - α)) * Complex.Gamma ((n : ℂ) - α) *
            (-1 : ℂ) ^ k) /
            ((↑k ! * (↑k + ↑n - α)) * Complex.Gamma ((n : ℂ) - α) * (-1 : ℂ) ^ k) := by
          field_simp [hGnα_ne, hfact_ne, hkn_ne, hneg1_ne]
      _ = (((↑k + ↑n - α) * (↑k ! * Ring.choose (α - (n : ℂ)) k) *
            Complex.Gamma ((n : ℂ) - α)) * (-1 : ℂ) ^ k) /
            ((↑k ! * (↑k + ↑n - α)) * Complex.Gamma ((n : ℂ) - α) * (-1 : ℂ) ^ k) := by
          ring
      _ = (((∏ j ∈ Finset.range (n - b), (z + ↑j)) * Complex.Gamma z * (-1 : ℂ) ^ k) *
            (-1 : ℂ) ^ k) /
            ((↑k ! * (↑k + ↑n - α)) * Complex.Gamma ((n : ℂ) - α) * (-1 : ℂ) ^ k) := by
          rw [← h_eq]
      _ = (Complex.Gamma ((n : ℂ) - α))⁻¹ * (-1 : ℂ) ^ k /
            ((k.factorial : ℂ) * ((k : ℂ) + (n : ℂ) - α)) *
            (∏ j ∈ Finset.range (n - b), (z + (j : ℂ))) * Complex.Gamma z := by
          field_simp [hGnα_ne, hfact_ne, hkn_ne, hneg1_ne]

/-- **Eq. `\eqref{1.12}` (complex case)**: termwise `n`-fold Leibniz rule for
`rlIntegralSeriesTermC ((n : ℂ) - α) f y k` at `x > 0` when `α.re < n` and `iteratedDeriv k f` is
`C^n` at `x`. -/
theorem iteratedDeriv_rlIntegralSeriesTermC_eq_sum {n : ℕ} {α : ℂ} {x : ℝ} (hx : 0 < x)
    (hα : α.re < (n : ℝ)) {f : ℝ → ℂ} (k : ℕ)
    (hfk : ContDiffAt ℝ (n : ℕ∞ω) (iteratedDeriv k f) x) :
    iteratedDeriv n (fun y ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f y k) x =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) k *
          ((x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) /
            Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
          iteratedDeriv (k + b) f x := by
  let β : ℂ := (n : ℂ) - α
  have hcongr : (fun y : ℝ ↦ rlIntegralSeriesTermC β f y k) =
      fun y : ℝ ↦ ((Complex.Gamma β)⁻¹ * (-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β))) *
        (iteratedDeriv k f y * (y : ℂ) ^ ((k : ℂ) + β)) := by
    ext y; rw [rlIntegralSeriesTermC_def]; ring
  have hpow : ContDiffAt ℝ (n : ℕ∞ω) (fun y : ℝ ↦ (y : ℂ) ^ ((k : ℂ) + β)) x :=
    contDiffAt_ofReal_cpow_const hx ((k : ℂ) + β)
  rw [show (n : ℂ) - α = β from rfl, hcongr, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (𝕜 := ℝ) hfk hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_le : b ≤ n := Finset.mem_range_succ_iff.mp hb
  have hcomp : iteratedDeriv b (iteratedDeriv k f) x = iteratedDeriv (k + b) f x := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, add_comm]
  have hpow_der : iteratedDeriv (n - b) (fun y : ℝ ↦ (y : ℂ) ^ ((k : ℂ) + β)) x =
      (∏ j ∈ Finset.range (n - b), ((k : ℂ) + (n : ℂ) - α - (j : ℂ))) *
        (x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) := by
    have h := iteratedDeriv_ofReal_cpow_const (n - b) hx ((k : ℂ) + β)
    rw [Nat.cast_sub hb_le] at h
    simpa [β, show (k : ℂ) + ((n : ℂ) - α) = (k : ℂ) + (n : ℂ) - α by ring,
      show (k : ℂ) + (n : ℂ) - α - ((n : ℂ) - (b : ℂ)) = (k : ℂ) + (b : ℂ) - α by ring] using h
  rw [hcomp, hpow_der]
  have hcoeff := choose_sub_natCast_div_complexGamma (k := k) hb_le hα
  calc ((Complex.Gamma β)⁻¹ * (-1 : ℂ) ^ k / ((k.factorial : ℂ) * ((k : ℂ) + β))) *
        ((n.choose b : ℂ) * iteratedDeriv (k + b) f x *
          ((∏ j ∈ Finset.range (n - b), ((k : ℂ) + (n : ℂ) - α - (j : ℂ))) *
            (x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α)))
      = (n.choose b : ℂ) *
          ((Complex.Gamma ((n : ℂ) - α))⁻¹ * (-1 : ℂ) ^ k /
            ((k.factorial : ℂ) * ((k : ℂ) + (n : ℂ) - α)) *
            ∏ j ∈ Finset.range (n - b), ((k : ℂ) + (n : ℂ) - α - (j : ℂ))) *
          (x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) * iteratedDeriv (k + b) f x := by
        dsimp only [β]; ring
    _ = (n.choose b : ℂ) * (Ring.choose (α - (n : ℂ)) k /
          Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
          (x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) * iteratedDeriv (k + b) f x := by
        rw [← hcoeff]
    _ = (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) k *
          ((x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) /
            Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
          iteratedDeriv (k + b) f x := by ring

/-- **Eq. `\eqref{1.12}` (real case)**: termwise `n`-fold Leibniz rule for
`rlIntegralSeriesTerm ((n : ℝ) - α) f y k` at `x > 0` when `α < n` and `iteratedDeriv k f` is `C^n`
at `x`. -/
theorem iteratedDeriv_rlIntegralSeriesTerm_eq_sum {n : ℕ} {α x : ℝ} (hx : 0 < x)
    (hα : α < (n : ℝ)) {f : ℝ → ℝ} (k : ℕ)
    (hfk : ContDiffAt ℝ (n : ℕ∞ω) (iteratedDeriv k f) x) :
    iteratedDeriv n (fun y ↦ rlIntegralSeriesTerm ((n : ℝ) - α) f y k) x =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * Ring.choose (α - (n : ℝ)) k *
          (x ^ ((k : ℝ) + (b : ℝ) - α) / Real.Gamma ((k : ℝ) + (b : ℝ) - α + 1)) *
          iteratedDeriv (k + b) f x := by
  apply Complex.ofReal_inj.mp
  have hfkC : ContDiffAt ℝ (n : ℕ∞ω) (iteratedDeriv k fun t : ℝ ↦ (f t : ℂ)) x := by
    have heq : (iteratedDeriv k fun t : ℝ ↦ (f t : ℂ)) =
        fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ) :=
      funext (iteratedDeriv_ofReal_comp k f)
    rw [heq]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hfk
  have hC := iteratedDeriv_rlIntegralSeriesTermC_eq_sum (n := n) (α := (α : ℂ)) hx
    (by simpa using hα) k hfkC
  have hev : (fun y : ℝ ↦ rlIntegralSeriesTermC ((n : ℂ) - (α : ℂ)) (fun t : ℝ ↦ (f t : ℂ)) y k)
      =ᶠ[𝓝 x] fun y : ℝ ↦ ((rlIntegralSeriesTerm ((n : ℝ) - α) f y k : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast] using
      rlIntegralSeriesTermC_ofReal ((n : ℝ) - α) f (mem_Ioi.mp hy) k
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_ofReal_comp] at hC
  rw [hC]
  push_cast
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hch : ((Ring.choose (α - (n : ℝ)) k : ℝ) : ℂ) = Ring.choose ((α : ℂ) - (n : ℂ)) k := by
    simpa using Ring.map_choose Complex.ofRealHom (α - (n : ℝ)) k
  rw [hch, Complex.ofReal_cpow hx.le, ← Complex.Gamma_ofReal, iteratedDeriv_ofReal_comp]
  push_cast
  rfl

/-- Chu–Vandermonde reindexing identity used to pass from `\eqref{1.12}` to `\eqref{1.13}`:
`∑ b ∈ range (n + 1), (if b ≤ m then n.choose b * Ring.choose (α - n) (m - b) else 0) =
Ring.choose α m`. -/
theorem sum_choose_mul_choose_eq_choose {R : Type*} [CommRing R] [BinomialRing R]
    (n m : ℕ) (α : R) :
    ∑ b ∈ Finset.range (n + 1),
      (if b ≤ m then (n.choose b : R) * Ring.choose (α - (n : R)) (m - b) else 0) =
      Ring.choose α m := by
  have hcv := Ring.add_choose_eq (r := (n : R)) (s := α - (n : R)) m (Commute.all _ _)
  rw [add_sub_cancel, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.choose (n : R) i * Ring.choose (α - (n : R)) j)] at hcv
  rw [hcv]
  simp_rw [Ring.choose_natCast]
  have hlhs : (∑ b ∈ Finset.range (n + 1),
      if b ≤ m then (n.choose b : R) * Ring.choose (α - (n : R)) (m - b) else 0) =
      ∑ b ∈ Finset.range (min n m + 1),
        (n.choose b : R) * Ring.choose (α - (n : R)) (m - b) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext b; simp [Finset.mem_range, le_min_iff])
      fun _ _ ↦ rfl
  have hrhs : (∑ b ∈ Finset.range (m + 1),
      (n.choose b : R) * Ring.choose (α - (n : R)) (m - b)) =
      ∑ b ∈ Finset.range (min n m + 1),
        (n.choose b : R) * Ring.choose (α - (n : R)) (m - b) := by
    rw [← Finset.sum_sdiff (s₁ := Finset.range (min n m + 1)) (s₂ := Finset.range (m + 1))
      (Finset.range_mono (Nat.add_le_add_right (min_le_right n m) 1))]
    have hzero : (∑ b ∈ Finset.range (m + 1) \ Finset.range (min n m + 1),
        (n.choose b : R) * Ring.choose (α - (n : R)) (m - b)) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hb
      have hnb : n < b := by omega
      rw [Nat.choose_eq_zero_of_lt hnb, Nat.cast_zero, zero_mul]
    rw [hzero, zero_add]
  exact hlhs.trans hrhs.symm

end LeibnizAndReindexing

/-! ### Section 5: `\eqref{1.13}` Fractional Derivative Series (Real & Complex) -/

section DerivSeries

private lemma summable_leibniz_complex_branch {f : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ}
    {n b : ℕ} (hb : b ≤ n) {α : ℂ} {x : ℝ} {r : ℝ≥0∞} (hx : 0 < x) (hα : α.re < (n : ℝ))
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    Summable fun k : ℕ ↦ (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) k *
      ((x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) / Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
      iteratedDeriv (k + b) f x := by
  have hx_lt_r : ENNReal.ofReal x < r := by
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos hx] using hxr
  obtain ⟨R', hxR', hR'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx_lt_r
  let R₀ : ℝ := (R' : ℝ)
  have hxR₀ : x < R₀ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hx.le, ENNReal.coe_lt_coe] at hxR'
    exact hxR'
  have hR₀_pos : 0 < R₀ := hx.trans hxR₀
  have hR'lt_prad : (R' : ℝ≥0∞) < p.radius := hR'r.trans_le hf.r_le
  obtain ⟨C, hC_pos, hC⟩ :=
    p.norm_le_div_pow_of_pos_of_lt_radius (by exact_mod_cast hR₀_pos) hR'lt_prad
  let β : ℂ := (n : ℂ) - α
  have hβ : 0 < β.re := by simpa [β] using sub_pos.mpr hα
  let q : ℝ := x / R₀
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR₀_pos).mpr hxR₀
  let M : ℝ := (n.choose b : ℝ) * ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ *
    (1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n * C * x ^ ((b : ℝ) - α.re) / R₀ ^ b
  refine Summable.of_norm_bounded ((summable_add_one_pow_mul_pow hq0 hq1 (2 * n)).mul_left M)
    fun k ↦ ?_
  have hcoeff := choose_sub_natCast_div_complexGamma (k := k) hb hα
  have hterm_eq : (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) k *
      ((x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) / Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
      iteratedDeriv (k + b) f x =
      (n.choose b : ℂ) *
        ((Complex.Gamma β)⁻¹ * (-1 : ℂ) ^ k /
          ((k.factorial : ℂ) * ((k : ℂ) + β)) *
          ∏ j ∈ Finset.range (n - b), ((k : ℂ) + β - (j : ℂ))) *
        (x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) * iteratedDeriv (k + b) f x := by
    have h1 : (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) k *
        ((x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) / Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
        iteratedDeriv (k + b) f x =
        (n.choose b : ℂ) * (Ring.choose (α - (n : ℂ)) k /
          Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
          (x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) * iteratedDeriv (k + b) f x := by ring
    rw [h1, hcoeff]
    dsimp only [β]
    have hkn : (k : ℂ) + (n : ℂ) - α = (k : ℂ) + ((n : ℂ) - α) := by ring
    simp_rw [hkn]
  have hder_kb : ‖iteratedDeriv (k + b) f x‖ ≤ ((k + b).factorial : ℝ) * C / R₀ ^ (k + b) := by
    have hm := formalMultilinearSeries_apply_one_eq_inv_factorial_smul_iteratedDeriv hf (k + b)
    have hnorm : ‖iteratedDeriv (k + b) f x‖ =
        ((k + b).factorial : ℝ) * ‖p (k + b) fun _ ↦ 1‖ := by
      rw [hm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hle : ‖p (k + b) fun _ ↦ 1‖ ≤ ‖p (k + b)‖ := by
      calc ‖p (k + b) fun _ ↦ 1‖ ≤ ‖p (k + b)‖ * ∏ _i : Fin (k + b), ‖(1 : ℝ)‖ :=
            (p (k + b)).le_opNorm _
        _ = ‖p (k + b)‖ := by simp
    rw [hnorm]
    calc ((k + b).factorial : ℝ) * ‖p (k + b) fun _ ↦ 1‖
        ≤ ((k + b).factorial : ℝ) * ‖p (k + b)‖ :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ ≤ ((k + b).factorial : ℝ) * (C / R₀ ^ (k + b)) :=
          mul_le_mul_of_nonneg_left (by simpa [R₀] using hC (k + b)) (Nat.cast_nonneg _)
      _ = ((k + b).factorial : ℝ) * C / R₀ ^ (k + b) := by ring
  have hkβ_re : β.re ≤ ‖(k : ℂ) + β‖ := by
    calc β.re ≤ (k : ℝ) + β.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = ((k : ℂ) + β).re := by simp
      _ ≤ ‖(k : ℂ) + β‖ := Complex.re_le_norm _
  have hinv : ‖(k : ℂ) + β‖⁻¹ ≤ β.re⁻¹ := inv_anti₀ hβ hkβ_re
  have hfact_kb := add_factorial_le_pow_mul_factorial hb k
  have hprod_jb := norm_prod_nat_add_sub_le (Nat.sub_le n b) β k
  have hx_cpow : ‖(x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α)‖ = x ^ k * x ^ ((b : ℝ) - α.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]
    rw [show (k : ℝ) + (b : ℝ) - α.re = (k : ℝ) + ((b : ℝ) - α.re) by ring,
      Real.rpow_add hx, Real.rpow_natCast]
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [hterm_eq]
  simp only [norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow]
  rw [hx_cpow]
  calc (n.choose b : ℝ) *
        (‖(Complex.Gamma β)⁻¹‖ * 1 / ((k.factorial : ℝ) * ‖(k : ℂ) + β‖) *
          ‖∏ j ∈ Finset.range (n - b), ((k : ℂ) + β - (j : ℂ))‖) *
        (x ^ k * x ^ ((b : ℝ) - α.re)) * ‖iteratedDeriv (k + b) f x‖
      ≤ (n.choose b : ℝ) *
          (‖(Complex.Gamma β)⁻¹‖ * 1 / ((k.factorial : ℝ) * ‖(k : ℂ) + β‖) *
            ((1 + ‖β‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n)) *
          (x ^ k * x ^ ((b : ℝ) - α.re)) *
          (((k + b).factorial : ℝ) * C / R₀ ^ (k + b)) := by gcongr
    _ ≤ (n.choose b : ℝ) *
          (‖(Complex.Gamma β)⁻¹‖ * 1 / ((k.factorial : ℝ) * ‖(k : ℂ) + β‖) *
            ((1 + ‖β‖ + (n : ℝ)) ^ n * (k + 1 : ℝ) ^ n)) *
          (x ^ k * x ^ ((b : ℝ) - α.re)) *
          (((n + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ n * (k.factorial : ℝ)) * C / R₀ ^ (k + b)) := by
        gcongr
    _ = (n.choose b : ℝ) * ‖(Complex.Gamma β)⁻¹‖ * ‖(k : ℂ) + β‖⁻¹ *
          (1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n * C * x ^ ((b : ℝ) - α.re) / R₀ ^ b *
          (k + 1 : ℝ) ^ (2 * n) * q ^ k := by
        dsimp only [q]
        rw [pow_add, div_pow, two_mul, pow_add]
        field_simp [hfact_pos.ne', hR₀_pos.ne']
    _ ≤ (n.choose b : ℝ) * ‖(Complex.Gamma β)⁻¹‖ * β.re⁻¹ *
          (1 + ‖β‖ + (n : ℝ)) ^ n * (n + 1 : ℝ) ^ n * C * x ^ ((b : ℝ) - α.re) / R₀ ^ b *
          (k + 1 : ℝ) ^ (2 * n) * q ^ k := by gcongr
    _ = M * ((k + 1 : ℝ) ^ (2 * n) * q ^ k) := by dsimp only [M]; ring

/-- **Eq. `\eqref{1.13}` (complex order)**: for all `α : ℂ`, `n : ℕ` with `α.re < n`, `0 < x`, and
`f : ℝ → ℂ` represented by a power series centered at `x` with `‖x‖ₑ < r`,
`rlDerivSeriesTermC α f x` sums to `rlDerivOrderC n α 0 f x`. -/
theorem hasSum_rlDerivSeriesTermC {f : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ}
    {α : ℂ} {n : ℕ} {x : ℝ} {r : ℝ≥0∞} (hα : α.re < (n : ℝ)) (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum (rlDerivSeriesTermC α f x) (rlDerivOrderC n α 0 f x) := by
  obtain ⟨δ, hδ_pos, _hxδ, h_eq, hcd, hsum_pt, hbound⟩ :=
    rlIntegralSeriesTermC_uniform_deriv_bound hx hα hf hxr
  let s : Set ℝ := Ioo (x - δ) (x + δ)
  have hx_mem : x ∈ s := ⟨by linarith, by linarith⟩
  have h_eq_on : EqOn (rlIntegralC ((n : ℂ) - α) 0 f)
      (fun y ↦ ∑' k : ℕ, rlIntegralSeriesTermC ((n : ℂ) - α) f y k) s :=
    fun y hy ↦ h_eq y hy
  have h_deriv_eq : rlDerivOrderC n α 0 f x =
      ∑' k : ℕ, iteratedDeriv n (fun y ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f y k) x := by
    rw [rlDerivOrderC_def, h_eq_on.iteratedDeriv_of_isOpen isOpen_Ioo n hx_mem]
    exact iteratedDeriv_tsum_on_isOpen isOpen_Ioo n _ hcd hsum_pt hbound x hx_mem
  obtain ⟨u_n, hu_n_sum, hu_n⟩ := hbound n le_rfl
  have hsum_n : Summable fun k : ℕ ↦
      iteratedDeriv n (fun y ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f y k) x :=
    Summable.of_norm_bounded hu_n_sum fun k ↦ hu_n k x hx_mem
  have h_hasSum_n : HasSum
      (fun k : ℕ ↦ iteratedDeriv n (fun y ↦ rlIntegralSeriesTermC ((n : ℂ) - α) f y k) x)
      (rlDerivOrderC n α 0 f x) := by
    rw [h_deriv_eq]
    exact hsum_n.hasSum
  have hfk_cd : ∀ k : ℕ, ContDiffAt ℝ (n : ℕ∞ω) (iteratedDeriv k f) x := fun k ↦
    contDiffAt_iteratedDeriv n k
      ((hf.analyticAt_of_mem (Metric.mem_eball.mpr (by simpa using hf.r_pos))).contDiffAt.of_le
        le_top)
  let T : ℕ → ℕ → ℂ := fun b k ↦
    (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) k *
      ((x : ℂ) ^ ((k : ℂ) + (b : ℂ) - α) / Complex.Gamma ((k : ℂ) + (b : ℂ) - α + 1)) *
      iteratedDeriv (k + b) f x
  have hT_sum : ∀ b ∈ Finset.range (n + 1), Summable (T b) := fun b hb ↦
    summable_leibniz_complex_branch (Finset.mem_range_succ_iff.mp hb) hx hα hf hxr
  have h_hasSum_leib : HasSum (fun k : ℕ ↦ ∑ b ∈ Finset.range (n + 1), T b k)
      (rlDerivOrderC n α 0 f x) := by
    refine h_hasSum_n.congr_fun fun k ↦ ?_
    exact (iteratedDeriv_rlIntegralSeriesTermC_eq_sum hx hα k (hfk_cd k)).symm
  have h_sum_eq_val : (∑ b ∈ Finset.range (n + 1), ∑' k : ℕ, T b k) =
      rlDerivOrderC n α 0 f x :=
    (hasSum_sum fun b hb ↦ (hT_sum b hb).hasSum).unique h_hasSum_leib
  let S : ℕ → ℕ → ℂ := fun b m ↦
    if b ≤ m then (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) (m - b) *
      ((x : ℂ) ^ ((m : ℂ) - α) / Complex.Gamma ((m : ℂ) - α + 1)) * iteratedDeriv m f x else 0
  have hS_hasSum : ∀ b ∈ Finset.range (n + 1), HasSum (S b) (∑' k : ℕ, T b k) := by
    intro b hb
    rw [← hasSum_nat_add_iff' b]
    have hzero : ∑ m ∈ Finset.range b, S b m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp [S, not_le.mpr (Finset.mem_range.mp hm)]
    rw [hzero, sub_zero]
    refine (hT_sum b hb).hasSum.congr_fun fun k ↦ ?_
    have hb_le : b ≤ k + b := Nat.le_add_left b k
    simp only [S, T, hb_le, ↓reduceIte, Nat.add_sub_cancel]
    have hk_cast : ((k + b : ℕ) : ℂ) = (k : ℂ) + (b : ℂ) := by push_cast; ring
    rw [hk_cast]
  have hS_total := hasSum_sum hS_hasSum
  rw [h_sum_eq_val] at hS_total
  refine hS_total.congr_fun fun m ↦ ?_
  rw [rlDerivSeriesTermC_def]
  have hfactor : (∑ b ∈ Finset.range (n + 1), S b m) =
      (∑ b ∈ Finset.range (n + 1),
        if b ≤ m then (n.choose b : ℂ) * Ring.choose (α - (n : ℂ)) (m - b) else 0) *
        ((x : ℂ) ^ ((m : ℂ) - α) / Complex.Gamma ((m : ℂ) - α + 1)) * iteratedDeriv m f x := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hbm
    · simp only [S, hbm, ↓reduceIte]
    · simp only [S, hbm, ↓reduceIte, zero_mul]
  rw [hfactor, sum_choose_mul_choose_eq_choose]

/-- **Eq. `\eqref{1.13}` (positive non-integer order)**: for `0 < α` with `∀ m : ℕ, α ≠ m`,
`0 < x`, and `f : ℝ → ℝ` represented by a power series centered at `x` with `‖x‖ₑ < r`, the series
`rlDerivSeriesTerm α f x` sums to `riemannLiouvilleDerivOrder (Nat.ceil α) α 0 f x`. -/
theorem hasSum_rlDerivSeriesTerm_of_pos_not_nat {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {α x : ℝ} {r : ℝ≥0∞} (_hα : 0 < α) (hnat : ∀ m : ℕ, α ≠ (m : ℝ)) (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum (rlDerivSeriesTerm α f x) (riemannLiouvilleDerivOrder (Nat.ceil α) α 0 f x) := by
  let n : ℕ := Nat.ceil α
  have hα_lt_n : α < (n : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) (hnat n)
  have hfC : HasFPowerSeriesOnBall (fun t : ℝ ↦ (f t : ℂ))
      (Complex.ofRealCLM.compFormalMultilinearSeries p) x r :=
    Complex.ofRealCLM.comp_hasFPowerSeriesOnBall hf
  have hC := hasSum_rlDerivSeriesTermC (α := (α : ℂ)) (n := n)
    (by simpa using hα_lt_n) hx hfC hxr
  rw [rlDerivOrderC_def] at hC
  rw [riemannLiouvilleDerivOrder_def]
  have h_int : rlIntegralC ((n : ℂ) - (α : ℂ)) 0 (fun t : ℝ ↦ (f t : ℂ)) =
      fun y : ℝ ↦ ((riemannLiouvilleIntegral ((n : ℝ) - α) 0 f y : ℝ) : ℂ) := by
    ext y
    simpa only [Complex.ofReal_sub, Complex.ofReal_natCast] using
      rlIntegralC_ofReal ((n : ℝ) - α) 0 f y
  rw [h_int, iteratedDeriv_ofReal_comp] at hC
  have hterm : rlDerivSeriesTermC (α : ℂ) (fun t : ℝ ↦ (f t : ℂ)) x =
      fun k : ℕ ↦ ((rlDerivSeriesTerm α f x k : ℝ) : ℂ) :=
    funext (rlDerivSeriesTermC_ofReal α f hx)
  rw [hterm] at hC
  exact Complex.hasSum_ofReal.mp hC

/-- **Eq. `\eqref{1.13}` (natural-number order)**: for `m : ℕ`, only the `k = m` term of
`rlDerivSeriesTerm (m : ℝ) f x` is nonzero, so the series sums to `iteratedDeriv m f x` without
any analyticity assumption. -/
theorem hasSum_rlDerivSeriesTerm_natCast (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    HasSum (rlDerivSeriesTerm (m : ℝ) f x) (iteratedDeriv m f x) := by
  have h1 : HasSum (rlDerivSeriesTerm (m : ℝ) f x) (rlDerivSeriesTerm (m : ℝ) f x m) :=
    hasSum_single m fun k hk ↦ by
      rw [rlDerivSeriesTerm_def]
      rcases hk.lt_or_gt with hlt | hgt
      · have hsub : (k : ℝ) - (m : ℝ) + 1 = -(((m - k - 1 : ℕ) : ℝ)) := by
          have : k + 1 ≤ m := hlt
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          ring
        rw [hsub, Real.Gamma_neg_nat_eq_zero, div_zero, mul_zero, zero_mul]
      · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul]
  have hval : rlDerivSeriesTerm (m : ℝ) f x m = iteratedDeriv m f x := by
    rw [rlDerivSeriesTerm_def, Ring.choose_natCast, Nat.choose_self]
    simp
  rwa [hval] at h1

/-- **Eq. `\eqref{1.13}` (negative order)**: for `α < 0`, `0 < x`, and `f : ℝ → ℝ` represented by
a power series centered at `x` with `‖x‖ₑ < r`, `rlDerivSeriesTerm α f x` sums to
`riemannLiouvilleIntegral (-α) 0 f x`. -/
theorem hasSum_rlDerivSeriesTerm_of_neg {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {α x : ℝ} {r : ℝ≥0∞} (hα : α < 0) (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum (rlDerivSeriesTerm α f x) (riemannLiouvilleIntegral (-α) 0 f x) := by
  have hsum := hasSum_rlIntegralSeriesTerm (neg_pos.mpr hα) hx.le hf hxr
  refine hsum.congr_fun fun k ↦ ?_
  have hcoeffC := choose_sub_natCast_div_complexGamma (n := 0) (k := k) (b := 0) le_rfl
    (α := (α : ℂ)) (by simpa using hα)
  simp only [Nat.cast_zero, sub_zero, zero_sub, add_zero, tsub_self, Finset.range_zero,
    Finset.prod_empty, mul_one] at hcoeffC
  have hcoeff : Ring.choose α k / Real.Gamma ((k : ℝ) - α + 1) =
      (Real.Gamma (-α))⁻¹ * (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k : ℝ) - α)) := by
    apply Complex.ofReal_inj.mp
    have hch : ((Ring.choose α k : ℝ) : ℂ) = Ring.choose (α : ℂ) k := by
      simpa using Ring.map_choose Complex.ofRealHom α k
    push_cast
    rw [hch, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    exact hcoeffC
  rw [rlIntegralSeriesTerm_def, rlDerivSeriesTerm_def]
  have hsub : (k : ℝ) + -α = (k : ℝ) - α := by ring
  calc Ring.choose α k * (x ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) - α + 1)) *
          iteratedDeriv k f x
      = (Ring.choose α k / Real.Gamma ((k : ℝ) - α + 1)) *
          x ^ ((k : ℝ) - α) * iteratedDeriv k f x := by ring
    _ = ((Real.Gamma (-α))⁻¹ * (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((k : ℝ) - α))) *
          x ^ ((k : ℝ) - α) * iteratedDeriv k f x := by rw [hcoeff]
    _ = (Real.Gamma (-α))⁻¹ * ((-1 : ℝ) ^ k * x ^ ((k : ℝ) + -α) /
          ((k.factorial : ℝ) * ((k : ℝ) + -α)) * iteratedDeriv k f x) := by rw [hsub]; ring

/-- **Eq. `\eqref{1.13}` (unified piecewise real order)**: for all `α : ℝ`, `0 < x`, and
`f : ℝ → ℝ` represented by a power series centered at `x` with `‖x‖ₑ < r`,
`rlDerivSeriesTerm α f x` sums to `rlDerivPiecewise α 0 f x`. -/
theorem hasSum_rlDerivSeriesTerm {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {α x : ℝ} {r : ℝ≥0∞} (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    HasSum (rlDerivSeriesTerm α f x) (rlDerivPiecewise α 0 f x) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [rlDerivPiecewise_of_neg hneg]
    exact hasSum_rlDerivSeriesTerm_of_neg hneg hx hf hxr
  · rw [rlDerivPiecewise_zero, ← iteratedDeriv_zero (f := f)]
    simpa using hasSum_rlDerivSeriesTerm_natCast 0 f x
  · by_cases hnat : ∃ m : ℕ, α = (m : ℝ)
    · obtain ⟨m, rfl⟩ := hnat
      rw [rlDerivPiecewise_natCast]
      exact hasSum_rlDerivSeriesTerm_natCast m f x
    · have hnot : ∀ m : ℕ, α ≠ (m : ℝ) := not_exists.mp hnat
      rw [rlDerivPiecewise_of_pos_not_nat hpos hnot]
      exact hasSum_rlDerivSeriesTerm_of_pos_not_nat hpos hnot hx hf hxr

end DerivSeries

end Papers.arxiv_2309_03207
