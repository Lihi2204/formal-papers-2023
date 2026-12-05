module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v1), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# Appendix Quantile Bounds (`arXiv:2307.10888v1`, Lemma `quant_bound`)

Formalization under standard Lean axioms of Appendix Lemma `quant_bound` for standard Gaussian and
noncentral chi-squared quantiles:

1. Upper tail quantile bound for `gaussianReal 0 1` when `α ∈ (0, 1 / 2]`.
2. Sub-gamma MGF bound and upper tail quantile bound for `noncentralChiSquaredMeasure k l`.
3. Median upper bound `(√k + √(2 * log 2)) ^ 2 + l` for `noncentralChiSquaredMeasure k l`
   (`1 ≤ k`), proved via strict anti-monotonicity of `l ↦ cdf (χ²_k(l)) (c + l)` and dominated
   convergence to `1 / 2`.
4. Chebyshev lower bound `k + l - √(2 * (k + 2 * l) / β)` for `β ∈ (0, 1)`.
5. Counterexamples to the small-`α` lower bounds under `α ≤ 1 / √(2 * π)`, together with repaired
   lower bounds under `α ≤ exp (-4)` (Gaussian and `n = 1` noncentral χ²) and `α ≤ exp (-8)`
   (general `n ≥ 1` noncentral χ²).

## Main declarations

* `Papers.«arxiv-2307.10888».gaussianReal_quantile_one_sub_le`,
  `hasSubGammaMGF_sub_noncentralChiSquaredMeasure`, `noncentralChiSquared_quantile_one_sub_le`,
  `noncentralChiSquared_quantile_half_le`, `le_noncentralChiSquared_quantile`.
* `Papers.«arxiv-2307.10888».not_sqrt_log_one_div_le_gaussianReal_quantile_one_sub_quarter`,
  `noncentralChiSquared_quantile_two_zero_counterexample`,
  `noncentralChiSquared_quantile_one_four_counterexample`.
* `Papers.«arxiv-2307.10888».sqrt_log_one_div_le_gaussianReal_quantile_one_sub`,
  `le_noncentralChiSquared_quantile_one_one_sub`, `le_noncentralChiSquared_quantile_one_sub`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`):
  Appendix Lemma `quant_bound` (L1098–L1149).

## Formalization notes

* Under the stated threshold `α ≤ 1 / √(2 * π)` (`L1105`), the lower bounds at `L1106` and `L1108`
  do not hold for moderate `α` (`α = 1/4` or `α = 3/8`); they hold once `α ≤ exp (-4)` for
  Gaussian / `n = 1` and `α ≤ exp (-8)` for general `n ≥ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_10888

/-! ### 1. Standard normal upper quantile bound -/

/-- For `0 < α ≤ 1 / 2`, the `(1 - α)`-quantile of the standard normal distribution is at most
`√(2 * log (1 / α))`. -/
theorem gaussianReal_quantile_one_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (gaussianReal 0 1).quantile (1 - α) ≤ √(2 * Real.log (1 / α)) := by
  have hq_nonneg : 0 ≤ √(2 * Real.log (1 / α)) := Real.sqrt_nonneg _
  have hlog_nonneg : 0 ≤ 2 * Real.log (1 / α) := by
    have h1 : 1 ≤ 1 / α := one_le_div hα0 |>.mpr (by linarith)
    exact mul_nonneg zero_le_two (Real.log_nonneg h1)
  have hcdf : 1 - α ≤ cdf (gaussianReal 0 1) √(2 * Real.log (1 / α)) := by
    have hQ := gaussianQ_le_half_mul_exp_neg_sq_div_two hq_nonneg
    rw [gaussianQ_eq_one_sub_cdf, Real.sq_sqrt hlog_nonneg,
      show -(2 * Real.log (1 / α)) / 2 = -Real.log (1 / α) by ring,
      Real.exp_neg, Real.exp_log (div_pos one_pos hα0),
      show (1 / α)⁻¹ = α by rw [one_div, inv_inv]] at hQ
    linarith
  exact (Measure.quantile_le_iff (gaussianReal 0 1) (sub_pos.mpr (by linarith))
    (sub_lt_self 1 hα0)).mpr hcdf

/-! ### 2. Sub-gamma MGF and noncentral χ² upper quantile bound -/

/-- Under `noncentralChiSquaredMeasure k l` with `k ≥ 0`, the centered variable `x ↦ x - (k + l)`
satisfies `HasSubGammaMGF` with variance factor `2 * k + 4 * l` and scale parameter `2`. -/
theorem hasSubGammaMGF_sub_noncentralChiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) :
    HasSubGammaMGF (fun x : ℝ ↦ x - (k + (l : ℝ))) (Real.toNNReal (2 * k + 4 * (l : ℝ))) 2
      (noncentralChiSquaredMeasure k l) := by
  refine hasSubGammaMGF_iff.mpr ⟨fun t _ hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · have ht' : t < 2⁻¹ := by push_cast at hct; linarith
    have heq : (fun x : ℝ ↦ Real.exp (t * (x - (k + (l : ℝ))))) =
        fun x : ℝ ↦ Real.exp (-(t * (k + (l : ℝ)))) * Real.exp (t * x) := by
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (integrable_exp_mul_noncentralChiSquaredMeasure l ht').const_mul _
  · have ht' : t < 2⁻¹ := by push_cast at hct; linarith
    have h12t : 0 < 1 - 2 * t := by linarith
    have heq : (fun x : ℝ ↦ x - (k + (l : ℝ))) = fun x : ℝ ↦ id x + -(k + (l : ℝ)) :=
      funext fun _ ↦ sub_eq_add_neg _ _
    rw [heq, mgf_add_const, mgf_id_noncentralChiSquaredMeasure hk l ht',
      Real.rpow_def_of_pos h12t, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk_bound : -(k / 2) * Real.log (1 - 2 * t) - t * k ≤
        (2 * k) * t ^ 2 / (2 * (1 - 2 * t)) := by
      have hlog := Real.neg_log_one_sub_sub_le (x := 2 * t) (by positivity) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ k / 2)
      refine (le_trans (by linarith) hmul).trans_eq ?_
      ring
    have hl_eq : (l : ℝ) * t / (1 - 2 * t) - t * (l : ℝ) =
        (4 * (l : ℝ)) * t ^ 2 / (2 * (1 - 2 * t)) := by
      rw [eq_div_iff (by positivity : 2 * (1 - 2 * t) ≠ 0), sub_mul,
        show (l : ℝ) * t / (1 - 2 * t) * (2 * (1 - 2 * t)) =
          ((l : ℝ) * t / (1 - 2 * t) * (1 - 2 * t)) * 2 by ring,
        div_mul_cancel₀ _ h12t.ne']
      ring
    have hv : (Real.toNNReal (2 * k + 4 * (l : ℝ)) : ℝ) = 2 * k + 4 * (l : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    rw [hv, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num]
    calc Real.log (1 - 2 * t) * -(k / 2) + (l : ℝ) * t / (1 - 2 * t) + t * -(k + (l : ℝ))
        = (-(k / 2) * Real.log (1 - 2 * t) - t * k) +
            ((l : ℝ) * t / (1 - 2 * t) - t * (l : ℝ)) := by ring
      _ ≤ (2 * k) * t ^ 2 / (2 * (1 - 2 * t)) +
            (4 * (l : ℝ)) * t ^ 2 / (2 * (1 - 2 * t)) := add_le_add hk_bound hl_eq.le
      _ = (2 * k + 4 * (l : ℝ)) * t ^ 2 / (2 * (1 - 2 * t)) := by ring

/-- For `k ≥ 0`, `l : ℝ≥0`, and `α ∈ (0, 1)`, the `(1 - α)`-quantile of
`noncentralChiSquaredMeasure k l` satisfies the upper bound
`(√k + √(2 * log (1 / α))) ^ 2 + 2 * √(2 * log (1 / α)) * √l + l`. -/
theorem noncentralChiSquared_quantile_one_sub_le {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (noncentralChiSquaredMeasure k l).quantile (1 - α) ≤
      (√k + √(2 * Real.log (1 / α))) ^ 2 +
        2 * √(2 * Real.log (1 / α)) * √(l : ℝ) + (l : ℝ) := by
  let s : ℝ := Real.log (1 / α)
  have hs_pos : 0 < s := Real.log_pos ((one_lt_div hα0).mpr hα1)
  let v : ℝ≥0 := Real.toNNReal (2 * k + 4 * (l : ℝ))
  have hv_coe : (v : ℝ) = 2 * k + 4 * (l : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hsg := hasSubGammaMGF_sub_noncentralChiSquaredMeasure hk l
  have htail := hsg.measureReal_ge_quantile_le (v := v) (Or.inr (by norm_num : (0 : ℝ≥0) < 2))
    hs_pos.le
  let q₁ : ℝ := k + (l : ℝ) + √(2 * (v : ℝ) * s) + 2 * s
  let q₂ : ℝ := (√k + √(2 * s)) ^ 2 + 2 * √(2 * s) * √(l : ℝ) + (l : ℝ)
  have hq_le : q₁ ≤ q₂ := by
    have hsqrt_le : √((k + 2 * (l : ℝ)) * s) ≤ √(2 * k * s) + √(2 * (l : ℝ) * s) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq1 : √(2 * k * s) ^ 2 = 2 * k * s := Real.sq_sqrt (by positivity)
      have hsq2 : √(2 * (l : ℝ) * s) ^ 2 = 2 * (l : ℝ) * s := Real.sq_sqrt (by positivity)
      nlinarith [hs_pos.le, Real.sqrt_nonneg (2 * k * s), Real.sqrt_nonneg (2 * (l : ℝ) * s)]
    have h2v : √(2 * (v : ℝ) * s) = 2 * √((k + 2 * (l : ℝ)) * s) := by
      rw [hv_coe, show 2 * (2 * k + 4 * (l : ℝ)) * s = 2 ^ 2 * ((k + 2 * (l : ℝ)) * s) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have hcross1 : 2 * √(2 * k * s) = 2 * √k * √(2 * s) := by
      rw [show 2 * k * s = k * (2 * s) by ring, Real.sqrt_mul hk]
      ring
    have hcross2 : 2 * √(2 * (l : ℝ) * s) = 2 * √(2 * s) * √(l : ℝ) := by
      rw [show 2 * (l : ℝ) * s = (2 * s) * (l : ℝ) by ring, Real.sqrt_mul (by positivity)]
      ring
    have hsq_k : √k ^ 2 = k := Real.sq_sqrt hk
    have hsq_2s : √(2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
    dsimp only [q₁, q₂]
    nlinarith
  have hprob := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  have hset : Ioi q₂ ⊆
      {x : ℝ | √(2 * (v : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s ≤ x - (k + (l : ℝ))} := by
    intro x hx
    simp only [mem_Ioi, mem_ofPred_eq] at hx ⊢
    push_cast
    linarith [hq_le]
  have hIoi_le : (noncentralChiSquaredMeasure k l).real (Ioi q₂) ≤ α := by
    calc (noncentralChiSquaredMeasure k l).real (Ioi q₂)
        ≤ (noncentralChiSquaredMeasure k l).real
            {x : ℝ | √(2 * (v : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s ≤ x - (k + (l : ℝ))} :=
          measureReal_mono hset
      _ ≤ Real.exp (-s) := htail
      _ = α := by
          dsimp only [s]
          rw [Real.exp_neg, Real.exp_log (div_pos one_pos hα0), one_div, inv_inv]
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hIoi_le
  exact (Measure.quantile_le_iff _ (sub_pos.mpr hα1) (sub_lt_self 1 hα0)).mpr (by linarith)

/-! ### 3. Median upper bound at `α = 1 / 2` -/

private lemma exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b)) (hga : g a < 0) (hgb : 0 ≤ g b)
    (hd : ∀ x ∈ Ioc a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioc a b, g c = 0 ∧ 0 ≤ g' c := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Ici 0
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  let c : ℝ := sInf S
  have hc_mem : c ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨b, ⟨hab, le_rfl⟩, hgb⟩ hS_bdd
  have hac : a < c := lt_of_le_of_ne hc_mem.1.1 fun h ↦ by
    have hgc0 : 0 ≤ g c := hc_mem.2
    rw [← h] at hgc0
    linarith
  have hc_ioc : c ∈ Ioc a b := ⟨hac, hc_mem.1.2⟩
  have hlt : ∀ y ∈ Ico a c, g y < 0 := fun y hy ↦ by
    by_contra! hgy
    linarith [hy.2, csInf_le hS_bdd ⟨⟨hy.1, hy.2.le.trans hc_mem.1.2⟩, hgy⟩]
  have hgc : g c = 0 := by
    have htend : Tendsto g (𝓝[<] c) (𝓝 (g c)) :=
      (hd c hc_ioc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto htend ?_) hc_mem.2
    filter_upwards [Ico_mem_nhdsLT hac] with y hy using (hlt y hy).le
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (c + t) - g c)) (𝓝[<] 0) (𝓝 (g' c)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd c hc_ioc)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
  refine ⟨c, hc_ioc, hgc, ge_of_tendsto hslope ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hac)] with t ht
  rw [hgc, sub_zero, ← div_eq_inv_mul]
  exact div_nonneg_of_nonpos (hlt (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le ht.2.le

private def besselIRatioAux (ν x : ℝ) : ℝ :=
  besselI (ν + 1) x / besselI ν x

private lemma hasDerivAt_besselIRatioAux {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    HasDerivAt (besselIRatioAux ν)
      (1 - (2 * ν + 1) / x * besselIRatioAux ν x - besselIRatioAux ν x ^ 2) x := by
  have hI0 : HasDerivAt (besselI ν) (besselI (ν + 1) x + ν / x * besselI ν x) x :=
    hasDerivAt_besselI ν hx.ne'
  have hI1 : HasDerivAt (besselI (ν + 1)) (besselI ν x - (ν + 1) / x * besselI (ν + 1) x) x := by
    have hrec := besselI_sub_besselI (ν + 1) hx.ne'
    rw [add_sub_cancel_right] at hrec
    exact (hasDerivAt_besselI (ν + 1) hx.ne').congr_deriv (by linear_combination -hrec)
  have hpos : besselI ν x ≠ 0 := (besselI_pos hν hx).ne'
  refine (hI1.div hI0 hpos).congr_deriv ?_
  dsimp only [besselIRatioAux]
  field_simp [hx.ne', hpos]
  ring

private lemma div_add_sqrt_lt_besselI_div_besselI {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    x / (ν + 1 + √((ν + 1) ^ 2 + x ^ 2)) < besselI (ν + 1) x / besselI ν x := by
  set α : ℝ := ν + 1
  have hα : 0 < α := by dsimp only [α]; linarith
  let F : ℝ → ℝ → ℝ := fun b y ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℝ)).re
  let f : ℝ → ℝ := fun y ↦ (1 / 2) * F (α + 1) y / F α y - 1 / (√(4 * y + α ^ 2) + α)
  have hF0 (b : ℝ) : F b 0 = (Real.Gamma b)⁻¹ := by
    dsimp only [F]
    rw [Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  have hF_deriv (b : ℝ) : HasDerivAt (F b) (F (b + 1) 0) 0 := by
    simpa only [F, Complex.ofReal_add, Complex.ofReal_one] using
      Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b 0
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGα1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have hGα2 : Real.Gamma (α + 2) = (α + 1) * (α * Real.Gamma α) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by linarith), hGα1]
  have hFα_ne : F α 0 ≠ 0 := by rw [hF0]; exact inv_ne_zero hGα.ne'
  have hratio_d : HasDerivAt (fun y ↦ (1 / 2) * F (α + 1) y / F α y)
      (-(1 / (2 * α ^ 2 * (α + 1)))) 0 := by
    refine (((hF_deriv (α + 1)).const_mul (1 / 2)).div (hF_deriv α) hFα_ne).congr_deriv ?_
    rw [hF0 α, hF0 (α + 1), hF0 (α + 1 + 1), show α + 1 + 1 = α + 2 by ring, hGα1, hGα2]
    field_simp [hα.ne', (by linarith : α + 1 ≠ 0), hGα.ne']
    ring
  have hsqrt_d : HasDerivAt (fun y ↦ √(4 * y + α ^ 2) + α) (2 / α) 0 := by
    have h4 : HasDerivAt (fun y : ℝ ↦ 4 * y + α ^ 2) 4 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 4).add_const (α ^ 2)
    have hsq := (h4.sqrt (by positivity)).add_const α
    rw [mul_zero, zero_add, Real.sqrt_sq hα.le] at hsq
    refine hsq.congr_deriv ?_
    field_simp [hα.ne']
    ring
  have hinv_d : HasDerivAt (fun y ↦ 1 / (√(4 * y + α ^ 2) + α)) (-(1 / (2 * α ^ 3))) 0 := by
    have hden0 : √(4 * (0 : ℝ) + α ^ 2) + α = 2 * α := by
      rw [mul_zero, zero_add, Real.sqrt_sq hα.le]; ring
    refine ((hasDerivAt_const (0 : ℝ) 1).div hsqrt_d (by rw [hden0]; positivity)).congr_deriv ?_
    rw [hden0]; field_simp [hα.ne']; ring
  have hf_deriv : HasDerivAt f (1 / (2 * α ^ 3 * (α + 1))) 0 := by
    refine (hratio_d.sub hinv_d).congr_deriv ?_
    field_simp [hα.ne', (by linarith : α + 1 ≠ 0)]
    ring
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [hF0 α, hF0 (α + 1), hGα1, mul_zero, zero_add, Real.sqrt_sq hα.le]
    field_simp [hα.ne', hGα.ne']
    ring
  have hslope := hf_deriv.tendsto_slope_zero_right
  have hslope_pos : 0 < 1 / (2 * α ^ 3 * (α + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope.eventually (Ioi_mem_nhds hslope_pos)))
  let w : ℝ → ℝ := fun z ↦ ν + z * besselIRatioAux ν z
  let B : ℝ → ℝ := fun z ↦ √(z ^ 2 + α ^ 2) - 1
  have hwB_small : ∀ z ∈ Ioo 0 (2 * √δ), 0 < w z - B z := fun z hz ↦ by
    have hy_pos : 0 < (z / 2) ^ 2 := sq_pos_of_pos (half_pos hz.1)
    have hy_lt : (z / 2) ^ 2 < δ := by
      have hz_sq : z ^ 2 < (2 * √δ) ^ 2 := sq_lt_sq₀ hz.1.le (by positivity) |>.mpr hz.2
      rw [mul_pow, Real.sq_sqrt hδ_pos.le] at hz_sq
      linarith
    have hf_pos : 0 < f ((z / 2) ^ 2) := by
      have hsl := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hy_lt) hy_pos
      rw [zero_add, hf0, sub_zero, smul_eq_mul] at hsl
      exact pos_of_mul_pos_right hsl (inv_pos.mpr hy_pos).le
    have hFz :
        besselIRatioAux ν z / z = (1 / 2) * F (α + 1) ((z / 2) ^ 2) / F α ((z / 2) ^ 2) := by
      have hz2 : 0 < z / 2 := half_pos hz.1
      dsimp only [besselIRatioAux, F]
      rw [besselI_eq_rpow_mul, besselI_eq_rpow_mul,
        show ν + 1 + 1 = α + 1 by dsimp only [α],
        show ν + 1 = α by dsimp only [α],
        Real.rpow_add hz2, Real.rpow_one]
      have hpow : (z / 2) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hz2 ν).ne'
      field_simp [hz.1.ne', hpow]
    have hrat : √(z ^ 2 + α ^ 2) - α = z ^ 2 / (√(z ^ 2 + α ^ 2) + α) := by
      rw [eq_div_iff (by positivity)]
      linear_combination Real.sq_sqrt (by positivity : 0 ≤ z ^ 2 + α ^ 2)
    have hid : w z - B z = z ^ 2 * f ((z / 2) ^ 2) := by
      have hzb : z * besselIRatioAux ν z = z ^ 2 * (besselIRatioAux ν z / z) := by
        field_simp [hz.1.ne']
      dsimp only [w, B, f]
      rw [hzb, ← hFz, show 4 * (z / 2) ^ 2 + α ^ 2 = z ^ 2 + α ^ 2 by ring]
      have hsub : ν - (√(z ^ 2 + α ^ 2) - 1) = -(z ^ 2 / (√(z ^ 2 + α ^ 2) + α)) := by
        rw [← hrat]
        dsimp only [α]
        ring
      linear_combination hsub
    rw [hid]
    exact mul_pos (sq_pos_of_pos hz.1) hf_pos
  let z₁ : ℝ := min (x / 2) (√δ)
  have hz₁_pos : 0 < z₁ := lt_min (half_pos hx) (Real.sqrt_pos.mpr hδ_pos)
  have hz₁_lt_x : z₁ < x := (min_le_left _ _).trans_lt (half_lt_self hx)
  have hz₁_lt_2 : z₁ < 2 * √δ :=
    (min_le_right _ _).trans_lt (lt_two_mul_self (Real.sqrt_pos.mpr hδ_pos))
  have hwB_z₁ : 0 < w z₁ - B z₁ := hwB_small z₁ ⟨hz₁_pos, hz₁_lt_2⟩
  have hw_gt_x : B x < w x := by
    by_contra! hle
    let g : ℝ → ℝ := fun z ↦ B z - w z
    let g' : ℝ → ℝ := fun z ↦ z / √(z ^ 2 + α ^ 2) - (z ^ 2 + ν ^ 2 - w z ^ 2) / z
    have hgd : ∀ z > 0, HasDerivAt g (g' z) z := fun z hz ↦ by
      have hdw : HasDerivAt w ((z ^ 2 + ν ^ 2 - w z ^ 2) / z) z := by
        refine (((hasDerivAt_id' z).mul (hasDerivAt_besselIRatioAux hν hz)).const_add
          ν).congr_deriv ?_
        dsimp only [w]
        field_simp [hz.ne']
        ring
      have hdB : HasDerivAt B (z / √(z ^ 2 + α ^ 2)) z := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + α ^ 2) (2 * z) z := by
          simpa using (hasDerivAt_pow 2 z).add_const (α ^ 2)
        refine ((hsq.sqrt (by positivity)).sub_const 1).congr_deriv ?_
        have hs_pos : 0 < √(z ^ 2 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hs_pos.ne']
      exact hdB.sub hdw
    obtain ⟨c, hc_ioc, hgc, hgc'⟩ := exists_eq_zero_and_deriv_nonneg_of_neg_of_nonneg
      hz₁_lt_x.le (fun z hz ↦ (hgd z (hz₁_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
      (sub_neg.mpr (by linarith : B z₁ < w z₁)) (sub_nonneg.mpr hle)
      (fun z hz ↦ hgd z (hz₁_pos.trans hz.1))
    have hc_pos : 0 < c := hz₁_pos.trans hc_ioc.1
    have hwc : w c = B c := (sub_eq_zero.mp hgc).symm
    have hcg' : c * g' c =
        -((√(c ^ 2 + α ^ 2) - α) ^ 2 / √(c ^ 2 + α ^ 2)) := by
      dsimp only [g', B] at hwc ⊢
      rw [hwc]
      set s : ℝ := √(c ^ 2 + α ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs2 : s ^ 2 = c ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [α] at hs2 ⊢
      field_simp [hc_pos.ne', hs_pos.ne']
      linear_combination (s - 1) * hs2
    have hs_gt : α < √(c ^ 2 + α ^ 2) :=
      (Real.sqrt_sq hα.le).symm.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith [sq_pos_of_pos hc_pos]))
    have hneg : c * g' c < 0 := by
      rw [hcg']
      exact neg_lt_zero.mpr
        (div_pos (sq_pos_of_pos (sub_pos.mpr hs_gt)) (Real.sqrt_pos.mpr (by positivity)))
    linarith [mul_nonneg hc_pos.le hgc']
  have hrat_x : (√(x ^ 2 + α ^ 2) - α) / x = x / (α + √(α ^ 2 + x ^ 2)) := by
    rw [div_eq_div_iff hx.ne' (by positivity), show α ^ 2 + x ^ 2 = x ^ 2 + α ^ 2 by ring]
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + α ^ 2)
  change x / (α + √(α ^ 2 + x ^ 2)) < besselIRatioAux ν x
  rw [← hrat_x, div_lt_iff₀ hx]
  dsimp only [w, B, α] at hw_gt_x
  linarith

private def shiftedCdf (k c l : ℝ) : ℝ :=
  ∑' n : ℕ, (Real.exp (-l / 2) * (l / 2) ^ n / (n.factorial : ℝ)) *
    regularizedGamma ((k + 2 * (n : ℝ)) / 2) ((c + l) / 2)

private lemma gamma_half_add_nat_ge {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    (1 / 2 : ℝ) * Real.Gamma (k / 2) ≤ Real.Gamma (k / 2 + (n : ℝ)) := by
  have hk2 : 1 / 2 ≤ k / 2 := by linarith
  have hG : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (by linarith)
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; linarith
  | succ n ih =>
      cases n with
      | zero =>
          simp only [zero_add, Nat.cast_one]
          rw [Real.Gamma_add_one (by linarith)]
          exact mul_le_mul_of_nonneg_right hk2 hG.le
      | succ m =>
          have hge1 : 1 ≤ k / 2 + ((m + 1 : ℕ) : ℝ) := by
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith
          rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by linarith)]
          exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos (by linarith)).le hge1)

private lemma shiftedCdf_antitoneOn {k c : ℝ} (hk : 1 ≤ k) (hc : k < c) :
    AntitoneOn (shiftedCdf k c) (Ici 0) := by
  intro l₁ hl₁ l₂ hl₂ hl₁₂
  set R : ℝ := l₂ + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [show 0 ≤ l₂ from hl₂]
  have hc_pos : 0 < c := by linarith
  let p : ℕ → ℝ → ℝ := fun n l ↦ Real.exp (-l / 2) * (l / 2) ^ n / (n.factorial : ℝ)
  let P : ℕ → ℝ → ℝ := fun n l ↦ regularizedGamma ((k + 2 * (n : ℝ)) / 2) ((c + l) / 2)
  let g : ℕ → ℝ → ℝ := fun n l ↦ p n l * P n l
  have hp_nonneg : ∀ n l, 0 ≤ l → 0 ≤ p n l := fun n l hl ↦ by dsimp only [p]; positivity
  have hp_le : ∀ n l, l ∈ Icc (0 : ℝ) R → p n l ≤ (R / 2) ^ n / (n.factorial : ℝ) :=
    fun n l hl ↦ by
      dsimp only [p]
      have hexp : Real.exp (-l / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hl.1])
      have hpow : (l / 2) ^ n ≤ (R / 2) ^ n :=
        pow_le_pow_left₀ (by linarith [hl.1]) (by linarith [hl.2]) n
      have hpow_nn : 0 ≤ (l / 2) ^ n := pow_nonneg (by linarith [hl.1]) n
      calc Real.exp (-l / 2) * (l / 2) ^ n / (n.factorial : ℝ)
          ≤ 1 * (R / 2) ^ n / (n.factorial : ℝ) := by gcongr
        _ = (R / 2) ^ n / (n.factorial : ℝ) := by ring
  have hg_cont : ContinuousOn (shiftedCdf k c) (Icc 0 R) := by
    refine continuousOn_tsum (fun n ↦ ?_) (Real.summable_pow_div_factorial (R / 2))
      fun n l hl ↦ ?_
    · exact (((((Real.continuous_exp.comp
          (continuous_neg.comp (continuous_id (X := ℝ)) |>.div_const 2)).mul
        (((continuous_id (X := ℝ)).div_const 2).pow n)).div_const (n.factorial : ℝ))).mul
        ((continuous_regularizedGamma _).comp
          ((continuous_const.add (continuous_id (X := ℝ))).div_const 2))).continuousOn
    · have hnn : 0 ≤ g n l :=
        mul_nonneg (hp_nonneg n l hl.1) (regularizedGamma_nonneg _ _)
      rw [Real.norm_of_nonneg hnn]
      exact (mul_le_of_le_one_right (hp_nonneg n l hl.1) (regularizedGamma_le_one _ _)).trans
        (hp_le n l hl)
  let dp : ℕ → ℝ → ℝ := fun n l ↦
    (if n = 0 then 0 else (1 / 2) * p (n - 1) l) - (1 / 2) * p n l
  let dP : ℕ → ℝ → ℝ := fun n l ↦ chiSquaredPDFReal (k + 2 * (n : ℝ)) (c + l)
  let dg : ℕ → ℝ → ℝ := fun n l ↦ dp n l * P n l + p n l * dP n l
  have hp_deriv (n : ℕ) (l : ℝ) : HasDerivAt (p n) (dp n l) l := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2))
        (-(1 / 2) * Real.exp (-l / 2)) l := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x / 2) (-(1 / 2)) l := by
        convert (hasDerivAt_neg l).div_const 2 using 1
        ring
      convert h1.exp using 1
      ring
    cases n with
    | zero =>
        refine hexp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
        · dsimp only [p]; simp
        · dsimp only [dp, p]; simp
    | succ m =>
        have hpow : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (l / 2) ^ m * (1 / 2)) l := by
          convert ((hasDerivAt_id' l).div_const 2).pow (m + 1) using 1
          simp
        refine ((hexp.mul hpow).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        dsimp only [dp, p]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm]
        ring
  have hP_deriv (n : ℕ) {l : ℝ} (hl : 0 < l) : HasDerivAt (P n) (dP n l) l := by
    have hs : 0 < (k + 2 * (n : ℝ)) / 2 := by positivity
    have hx : 0 < (c + l) / 2 := by positivity
    have harg : HasDerivAt (fun x : ℝ ↦ (c + x) / 2) (1 / 2) l := by
      simpa using ((hasDerivAt_id' l).const_add c).div_const 2
    refine ((hasDerivAt_regularizedGamma hs hx).comp l harg).congr_deriv ?_
    dsimp only [dP]
    rw [chiSquaredPDFReal_of_nonneg (by positivity : 0 ≤ c + l)]
    have hexp_eq : Real.exp (-((c + l) / 2)) = Real.exp (-(c + l) / 2) := by
      congr 1; ring
    rw [hexp_eq, Real.div_rpow (by linarith) zero_le_two,
      Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  let M_P : ℝ :=
    ((c / 2) ^ (k / 2 - 1) + ((c + R) / 2) ^ (k / 2 - 1)) / Real.Gamma (k / 2)
  have hM_P : 0 ≤ M_P := by dsimp only [M_P]; positivity
  let u : ℕ → ℝ := fun n ↦
    (1 / 2) * (if n = 0 then 0 else (R / 2) ^ (n - 1) / ((n - 1).factorial : ℝ)) +
      (1 / 2) * ((R / 2) ^ n / (n.factorial : ℝ)) +
      M_P * ((R * (c + R) / 4) ^ n / (n.factorial : ℝ))
  have hu_sum : Summable u := by
    have hs1 : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) * if n = 0 then 0 else (R / 2) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
      refine Summable.mul_left _ ((summable_nat_add_iff 1).mp ?_)
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] using Real.summable_pow_div_factorial (R / 2)
    have hs2 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) * ((R / 2) ^ n / (n.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (R / 2)).mul_left _
    have hs3 : Summable fun n : ℕ ↦ M_P * ((R * (c + R) / 4) ^ n / (n.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (R * (c + R) / 4)).mul_left _
    exact (hs1.add hs2).add hs3
  have hbound : ∀ n : ℕ, ∀ l ∈ Ioo (0 : ℝ) R, ‖dg n l‖ ≤ u n := fun n l hl ↦ by
    have hl_icc : l ∈ Icc (0 : ℝ) R := ⟨hl.1.le, hl.2.le⟩
    have hP_le : |P n l| ≤ 1 := abs_le.mpr
      ⟨by linarith [regularizedGamma_nonneg ((k + 2 * (n : ℝ)) / 2) ((c + l) / 2)],
        regularizedGamma_le_one _ _⟩
    have hdp_le : |dp n l| ≤
        (1 / 2) * (if n = 0 then 0 else (R / 2) ^ (n - 1) / ((n - 1).factorial : ℝ)) +
          (1 / 2) * ((R / 2) ^ n / (n.factorial : ℝ)) := by
      dsimp only [dp]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · split_ifs with hn0
        · simp
        · rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hp_nonneg _ l hl.1.le)]
          exact mul_le_mul_of_nonneg_left (hp_le _ l hl_icc) (by norm_num)
      · rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hp_nonneg _ l hl.1.le)]
        exact mul_le_mul_of_nonneg_left (hp_le _ l hl_icc) (by norm_num)
    have hdP_le : 0 ≤ dP n l ∧ dP n l ≤ M_P * ((c + R) / 2) ^ n := by
      have hcl_pos : 0 < c + l := by linarith [hl.1]
      have hG_pos : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hGn_pos : 0 < Real.Gamma ((k + 2 * (n : ℝ)) / 2) :=
        Real.Gamma_pos_of_pos (by positivity)
      dsimp only [dP]
      rw [chiSquaredPDFReal_of_nonneg hcl_pos.le]
      refine ⟨by positivity, ?_⟩
      have hG_lb := gamma_half_add_nat_ge hk n
      have hexp1 : Real.exp (-(c + l) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hl.1])
      have hrpow_eq : (c + l) ^ ((k + 2 * (n : ℝ)) / 2 - 1) / 2 ^ ((k + 2 * (n : ℝ)) / 2) =
          (1 / 2) * ((c + l) / 2) ^ (k / 2 - 1) * ((c + l) / 2) ^ n := by
        rw [show (k + 2 * (n : ℝ)) / 2 - 1 = (k / 2 - 1) + (n : ℝ) by ring,
          show (k + 2 * (n : ℝ)) / 2 = (k / 2 - 1) + 1 + (n : ℝ) by ring,
          Real.rpow_add hcl_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast,
          Real.div_rpow hcl_pos.le zero_le_two, div_pow]
        field_simp [(Real.rpow_pos_of_pos two_pos _).ne']
      have hbase_le : ((c + l) / 2) ^ (k / 2 - 1) ≤
          (c / 2) ^ (k / 2 - 1) + ((c + R) / 2) ^ (k / 2 - 1) := by
        rcases le_or_gt (k / 2 - 1) 0 with hk_neg | hk_pos
        · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hl.1]) hk_neg).trans
            (le_add_of_nonneg_right (by positivity))
        · exact (Real.rpow_le_rpow (by linarith [hl.1]) (by linarith [hl.2]) hk_pos.le).trans
            (le_add_of_nonneg_left (by positivity))
      have hpow_n : ((c + l) / 2) ^ n ≤ ((c + R) / 2) ^ n :=
        pow_le_pow_left₀ (by linarith [hl.1]) (by linarith [hl.2]) n
      have hG_eq : Real.Gamma ((k + 2 * (n : ℝ)) / 2) = Real.Gamma (k / 2 + (n : ℝ)) := by
        congr 1; ring
      have hcl_pow_nn : 0 ≤ (c + l) ^ ((k + 2 * (n : ℝ)) / 2 - 1) :=
        Real.rpow_nonneg hcl_pos.le _
      have hhalf_pow_nn : 0 ≤ ((c + l) / 2) ^ n := pow_nonneg (by linarith [hl.1]) _
      have hbase_nn : 0 ≤ ((c + l) / 2) ^ (k / 2 - 1) := Real.rpow_nonneg (by linarith [hl.1]) _
      calc (c + l) ^ ((k + 2 * (n : ℝ)) / 2 - 1) * Real.exp (-(c + l) / 2) /
              (2 ^ ((k + 2 * (n : ℝ)) / 2) * Real.Gamma ((k + 2 * (n : ℝ)) / 2))
          ≤ (c + l) ^ ((k + 2 * (n : ℝ)) / 2 - 1) * 1 /
              (2 ^ ((k + 2 * (n : ℝ)) / 2) * ((1 / 2) * Real.Gamma (k / 2))) := by
            rw [hG_eq]
            gcongr
        _ = ((c + l) / 2) ^ (k / 2 - 1) * ((c + l) / 2) ^ n / Real.Gamma (k / 2) := by
            rw [show (c + l) ^ ((k + 2 * (n : ℝ)) / 2 - 1) * 1 /
                  (2 ^ ((k + 2 * (n : ℝ)) / 2) * (1 / 2 * Real.Gamma (k / 2))) =
                ((c + l) ^ ((k + 2 * (n : ℝ)) / 2 - 1) / 2 ^ ((k + 2 * (n : ℝ)) / 2)) /
                  (1 / 2) / Real.Gamma (k / 2) by ring, hrpow_eq]
            ring
        _ ≤ ((c / 2) ^ (k / 2 - 1) + ((c + R) / 2) ^ (k / 2 - 1)) *
              ((c + R) / 2) ^ n / Real.Gamma (k / 2) := by
            gcongr
        _ = M_P * ((c + R) / 2) ^ n := by dsimp only [M_P]; ring
    rw [Real.norm_eq_abs]
    calc |dp n l * P n l + p n l * dP n l|
        ≤ |dp n l| * |P n l| + |p n l| * |dP n l| := by
          simpa only [abs_mul] using abs_add_le (dp n l * P n l) (p n l * dP n l)
      _ = |dp n l| * |P n l| + p n l * dP n l := by
          rw [abs_of_nonneg (hp_nonneg n l hl.1.le), abs_of_nonneg hdP_le.1]
      _ ≤ |dp n l| * 1 + p n l * (M_P * ((c + R) / 2) ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left hP_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hdP_le.2 (hp_nonneg n l hl.1.le))
      _ ≤ u n := by
          have hp_prod : p n l * (M_P * ((c + R) / 2) ^ n) ≤
              M_P * ((R * (c + R) / 4) ^ n / (n.factorial : ℝ)) := by
            calc p n l * (M_P * ((c + R) / 2) ^ n)
                ≤ ((R / 2) ^ n / (n.factorial : ℝ)) * (M_P * ((c + R) / 2) ^ n) := by
                  gcongr; exact hp_le n l hl_icc
              _ = M_P * ((R * (c + R) / 4) ^ n / (n.factorial : ℝ)) := by
                  rw [show R * (c + R) / 4 = (R / 2) * ((c + R) / 2) by ring, mul_pow]
                  ring
          dsimp only [u]
          linarith [hdp_le, hp_prod]
  have hg0 : Summable fun n ↦ g n (R / 2) := by
    refine .of_norm_bounded (Real.summable_pow_div_factorial (R / 2)) fun n ↦ ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (hp_nonneg n _ (by positivity)) (regularizedGamma_nonneg _ _))]
    exact (mul_le_of_le_one_right (hp_nonneg n _ (by positivity))
      (regularizedGamma_le_one _ _)).trans (hp_le n (R / 2) ⟨by positivity, by linarith⟩)
  have hanti : AntitoneOn (shiftedCdf k c) (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun l ↦ ∑' n, dg n l) (convex_Icc 0 R)
      hg_cont (fun l hl ↦ ?_) (fun l hl ↦ ?_)
    · rw [interior_Icc] at hl
      exact (hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
        (fun n y hy ↦ (hp_deriv n y).mul (hP_deriv n hy.1))
        (fun n y hy ↦ hbound n y hy) ⟨by positivity, by linarith⟩ hg0 hl).hasDerivWithinAt
    · rw [interior_Icc] at hl
      have hp_sum : Summable fun n ↦ p n l * P (n + 1) l := by
        refine .of_nonneg_of_le (fun n ↦ mul_nonneg (hp_nonneg n l hl.1.le)
          (regularizedGamma_nonneg _ _)) (fun n ↦ ?_) (Real.summable_pow_div_factorial (R / 2))
        exact (mul_le_of_le_one_right (hp_nonneg n l hl.1.le)
          (regularizedGamma_le_one _ _)).trans (hp_le n l ⟨hl.1.le, hl.2.le⟩)
      have hp_sum2 : Summable fun n ↦ p n l * P n l :=
        .of_nonneg_of_le (fun n ↦ mul_nonneg (hp_nonneg n l hl.1.le)
          (regularizedGamma_nonneg _ _)) (fun n ↦ (mul_le_of_le_one_right
          (hp_nonneg n l hl.1.le) (regularizedGamma_le_one _ _)).trans
          (hp_le n l ⟨hl.1.le, hl.2.le⟩)) (Real.summable_pow_div_factorial (R / 2))
      have hterm1 : HasSum (fun n ↦ dp n l * P n l)
          ((1 / 2) * ∑' n, p n l * (P (n + 1) l - P n l)) := by
        have hA : HasSum (fun n : ℕ ↦ (1 / 2) * (if n = 0 then 0 else p (n - 1) l * P n l))
            ((1 / 2) * ∑' n, p n l * P (n + 1) l) := by
          rw [← hasSum_nat_add_iff' 1]
          simp only [Finset.sum_range_one, ↓reduceIte, mul_zero, sub_zero, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, Nat.add_sub_cancel]
          exact hp_sum.hasSum.mul_left (1 / 2)
        have hB : HasSum (fun n : ℕ ↦ (1 / 2) * (p n l * P n l))
            ((1 / 2) * ∑' n, p n l * P n l) :=
          hp_sum2.hasSum.mul_left (1 / 2)
        have hsub := hA.sub hB
        have heq1 : (fun n : ℕ ↦ (1 / 2) * (if n = 0 then 0 else p (n - 1) l * P n l) -
            (1 / 2) * (p n l * P n l)) = fun n ↦ dp n l * P n l := by
          funext n
          dsimp only [dp]
          split_ifs <;> ring
        have heq2 : (1 / 2) * ∑' n, p n l * P (n + 1) l - (1 / 2) * ∑' n, p n l * P n l =
            (1 / 2) * ∑' n, p n l * (P (n + 1) l - P n l) := by
          rw [← mul_sub, ← Summable.tsum_sub hp_sum hp_sum2]
          congr 1
          refine tsum_congr fun n ↦ ?_
          ring
        rw [heq1] at hsub
        simpa only [← heq2] using hsub
      have hterm1_eq : (1 / 2) * ∑' n, p n l * (P (n + 1) l - P n l) =
          -noncentralChiSquaredPDFReal (k + 2) l.toNNReal (c + l) := by
        have hcl_nn : 0 ≤ (c + l) / 2 := by linarith [hl.1]
        have hterm_eq (n : ℕ) : (1 / 2) * (p n l * (P (n + 1) l - P n l)) =
            -((poissonMeasure (l.toNNReal / 2)).real {n} *
              chiSquaredPDFReal ((k + 2) + 2 * (n : ℝ)) (c + l)) := by
          have hPdiff : P (n + 1) l - P n l =
              -(((c + l) / 2) ^ ((k + 2 * (n : ℝ)) / 2) * Real.exp (-((c + l) / 2)) /
                Real.Gamma ((k + 2 * (n : ℝ)) / 2 + 1)) := by
            dsimp only [P]
            have hs : 0 < (k + 2 * (n : ℝ)) / 2 := by positivity
            have hadd := TauCeti.regularizedGamma_add_one hs hcl_nn
            have hord : (k + 2 * ((n + 1 : ℕ) : ℝ)) / 2 = (k + 2 * (n : ℝ)) / 2 + 1 := by
              push_cast; ring
            rw [hord, hadd]
            ring
          have hpoiss : (poissonMeasure (l.toNNReal / 2)).real {n} = p n l := by
            rw [poissonMeasure_real_singleton]
            dsimp only [p]
            simp only [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal l hl.1.le, neg_div]
          have hchi : chiSquaredPDFReal ((k + 2) + 2 * (n : ℝ)) (c + l) =
              (1 / 2) * (((c + l) / 2) ^ ((k + 2 * (n : ℝ)) / 2) * Real.exp (-((c + l) / 2)) /
                Real.Gamma ((k + 2 * (n : ℝ)) / 2 + 1)) := by
            rw [chiSquaredPDFReal_of_nonneg (by linarith [hl.1])]
            have h1 : ((k + 2 + 2 * (n : ℝ)) / 2 - 1) = (k + 2 * (n : ℝ)) / 2 := by ring
            have h2 : (k + 2 + 2 * (n : ℝ)) / 2 = (k + 2 * (n : ℝ)) / 2 + 1 := by ring
            rw [h1, h2, Real.div_rpow (by linarith [hl.1]) zero_le_two,
              Real.rpow_add two_pos, Real.rpow_one,
              show -((c + l) / 2) = -(c + l) / 2 by ring]
            ring
          rw [hpoiss, hchi, hPdiff]
          ring
        rw [← tsum_mul_left]
        simp_rw [hterm_eq, tsum_neg]
        rw [noncentralChiSquaredPDFReal_of_pos (by linarith) (by linarith [hl.1])]
      have hterm2_eq : ∑' n, p n l * dP n l =
          noncentralChiSquaredPDFReal k l.toNNReal (c + l) := by
        rw [noncentralChiSquaredPDFReal_of_pos (by linarith) (by linarith [hl.1])]
        refine tsum_congr fun n ↦ ?_
        rw [poissonMeasure_real_singleton]
        dsimp only [p, dP]
        simp only [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal l hl.1.le, neg_div]
      have hsum_dg : ∑' n, dg n l =
          noncentralChiSquaredPDFReal k l.toNNReal (c + l) -
            noncentralChiSquaredPDFReal (k + 2) l.toNNReal (c + l) := by
        have hs_dg : Summable fun n ↦ dg n l :=
          .of_norm_bounded hu_sum fun n ↦ hbound n l hl
        have hs2 : Summable fun n ↦ p n l * dP n l := by
          refine (hs_dg.sub hterm1.summable).congr fun n ↦ ?_
          dsimp only [dg]
          ring
        dsimp only [dg]
        rw [Summable.tsum_add hterm1.summable hs2, hterm1.tsum_eq, hterm1_eq, hterm2_eq]
        ring
      rw [hsum_dg]
      have hl_nn : (0 : ℝ≥0) < l.toNNReal := Real.toNNReal_pos.mpr hl.1
      have hl_coe : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l hl.1.le
      rw [noncentralChiSquaredPDFReal_eq_besselI (by linarith) hl_nn (by linarith [hl.1]),
        noncentralChiSquaredPDFReal_eq_besselI (by linarith) hl_nn (by linarith [hl.1]), hl_coe]
      set x : ℝ := c + l
      set z : ℝ := √(l * x)
      have hx_pos : 0 < x := by dsimp only [x]; linarith [hl.1]
      have hz_pos : 0 < z := Real.sqrt_pos.mpr (mul_pos hl.1 hx_pos)
      have hk_ord : (k + 2) / 2 - 1 = k / 2 := by ring
      have hpow_ord : (x / l) ^ ((k + 2) / 4 - 1 / 2) =
          (x / l) ^ (k / 4 - 1 / 2) * (z / l) := by
        have hhalf : (x / l) ^ (1 / 2 : ℝ) = z / l := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_div hx_pos.le,
            div_eq_div_iff (Real.sqrt_pos.mpr hl.1).ne' hl.1.ne']
          dsimp only [z]
          rw [Real.sqrt_mul hl.1.le, mul_assoc, mul_comm √x √l, ← mul_assoc,
            Real.mul_self_sqrt hl.1.le, mul_comm]
        rw [← hhalf, ← Real.rpow_add (div_pos hx_pos hl.1)]
        congr 1
        ring
      rw [hk_ord, hpow_ord]
      have hI_pos : 0 < besselI (k / 2 - 1) z := besselI_pos (by linarith) hz_pos
      have hratio := div_add_sqrt_lt_besselI_div_besselI (ν := k / 2 - 1) (by linarith) hz_pos
      rw [show k / 2 - 1 + 1 = k / 2 by ring] at hratio
      have hz_sq : z ^ 2 = l * x := Real.sq_sqrt (mul_pos hl.1 hx_pos).le
      have hcmp : l / z < z / (k / 2 + √((k / 2) ^ 2 + z ^ 2)) := by
        rw [div_lt_div_iff₀ hz_pos (by positivity)]
        have hsub_pos : 0 < x - k / 2 := by dsimp only [x]; linarith [hl.1]
        have hsq_lt : (k / 2) ^ 2 + l * x < (x - k / 2) ^ 2 := by
          have hid : (x - k / 2) ^ 2 - ((k / 2) ^ 2 + l * x) = (c - k) * x := by
            dsimp only [x]; ring
          have hpos : 0 < (c - k) * x := mul_pos (sub_pos.mpr hc) hx_pos
          linarith
        have hsqrt_lt : √((k / 2) ^ 2 + z ^ 2) < x - k / 2 := by
          rw [Real.sqrt_lt' hsub_pos, hz_sq]
          exact hsq_lt
        calc l * (k / 2 + √((k / 2) ^ 2 + z ^ 2))
            < l * x := mul_lt_mul_of_pos_left (by linarith) hl.1
          _ = z * z := by rw [← hz_sq, sq]
      have hbr : besselI (k / 2 - 1) z < (z / l) * besselI (k / 2) z := by
        have h1 := hcmp.trans hratio
        rw [div_lt_div_iff₀ hz_pos hI_pos] at h1
        rw [div_mul_eq_mul_div, lt_div_iff₀ hl.1]
        linarith
      have hxl_pos : 0 < x / l := div_pos hx_pos hl.1
      have hpow_pos : 0 < (x / l) ^ (k / 4 - 1 / 2) := Real.rpow_pos_of_pos hxl_pos _
      have hfac_pos : 0 < (1 / 2 : ℝ) * Real.exp (-(x + l) / 2) * (x / l) ^ (k / 4 - 1 / 2) :=
        mul_pos (mul_pos one_half_pos (Real.exp_pos _)) hpow_pos
      have hlt_prod := mul_lt_mul_of_pos_left hbr hfac_pos
      linarith
  exact hanti ⟨hl₁, by linarith⟩ ⟨hl₂, by linarith⟩ hl₁₂

private lemma tendsto_shiftedCdf_atTop {k c : ℝ} (hk : 1 ≤ k) :
    Tendsto (fun l : ℝ ↦ shiftedCdf k c l) atTop (𝓝 (1 / 2)) := by
  let μ : Measure ℝ := chiSquaredMeasure (k - 1)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure (by linarith)
  have heq : ∀ l : ℝ, 0 ≤ l → shiftedCdf k c l =
      ∫ z : ℝ, cdf μ (c - 2 * z * √l - z ^ 2) ∂gaussianReal 0 1 := fun l hl ↦ by
    have hcdf_eq : shiftedCdf k c l = cdf (noncentralChiSquaredMeasure k l.toNNReal) (c + l) := by
      rw [cdf_noncentralChiSquaredMeasure_eq (by linarith)]
      refine tsum_congr fun n ↦ ?_
      simp [Real.coe_toNNReal l hl]
    have hconv : noncentralChiSquaredMeasure k l.toNNReal =
        noncentralChiSquaredMeasure 1 l.toNNReal ∗ μ := by
      dsimp only [μ]
      rw [← noncentralChiSquaredMeasure_zero_noncentrality (k - 1),
        noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure zero_le_one (by linarith)]
      congr 1
      · ring
      · simp
    have h1 : noncentralChiSquaredMeasure 1 l.toNNReal =
        (gaussianReal 0 1).map (fun z : ℝ ↦ (z + √l) ^ 2) := by
      have hsq := gaussianReal_map_sq_noncentral (√l)
      have hnn : ‖√l‖₊ ^ 2 = l.toNNReal := by
        apply NNReal.eq
        simp [Real.sq_sqrt hl, Real.coe_toNNReal l hl]
      rw [hnn] at hsq
      have hshift : (gaussianReal 0 1).map (fun z : ℝ ↦ √l + z) = gaussianReal (√l) 1 := by
        simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) (√l)
      rw [← hsq, ← hshift, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext z
      simp [add_comm]
    have hprob1 := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one l.toNNReal
    have hmeas_cdf : AEStronglyMeasurable (fun y : ℝ ↦ (cdf μ (c + l - y) : ℝ))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ (z + √l) ^ 2)) :=
      ((monotone_cdf μ).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    rw [hcdf_eq, hconv, Measure.cdf_conv, h1, integral_map (by fun_prop) hmeas_cdf]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    congr 1
    rw [add_sq, Real.sq_sqrt hl]
    ring
  have hlim : Tendsto (fun l : ℝ ↦ ∫ z : ℝ, cdf μ (c - 2 * z * √l - z ^ 2) ∂gaussianReal 0 1)
      atTop (𝓝 (∫ z : ℝ, (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) z ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ?_ ?_
    · exact Eventually.of_forall fun l ↦
        ((monotone_cdf μ).measurable.comp (by fun_prop)).aestronglyMeasurable
    · refine ⟨1, Eventually.of_forall fun l ↦ Eventually.of_forall fun z ↦ ?_⟩
      rw [Real.norm_of_nonneg (cdf_nonneg μ _)]
      exact cdf_le_one μ _
    · have hne0 : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
        let _ : NullSingletonClass (gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        exact ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hne0] with z hz
      rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
      · rw [indicator_of_mem hz_neg]
        have htop : Tendsto (fun l : ℝ ↦ c - 2 * z * √l - z ^ 2) atTop atTop := by
          have h1 : Tendsto (fun l : ℝ ↦ (-2 * z) * √l) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun l ↦ by
              rw [Real.sqrt_eq_rpow]) |>.const_mul_atTop (by linarith)
          exact ((h1.atTop_add (tendsto_const_nhds (x := c - z ^ 2))).congr fun l ↦ by ring)
        exact (tendsto_cdf_atTop μ).comp htop
      · rw [indicator_of_notMem (not_lt.mpr hz_pos.le)]
        have hbot : Tendsto (fun l : ℝ ↦ c - 2 * z * √l - z ^ 2) atTop atBot := by
          have h1 : Tendsto (fun l : ℝ ↦ (-2 * z) * √l) atTop atBot :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun l ↦ by
              rw [Real.sqrt_eq_rpow]) |>.const_mul_atTop_of_neg (by linarith)
          exact (h1.atBot_add (tendsto_const_nhds (x := c - z ^ 2))).congr fun l ↦ by ring
        exact (tendsto_cdf_atBot μ).comp hbot
  have hint_half :
      ∫ z : ℝ, (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) z ∂gaussianReal 0 1 = 1 / 2 := by
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0)),
      ← cdf_eq_real, cdf_gaussianReal_self 0 one_ne_zero]
  rw [hint_half] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
  exact (heq l hl).symm

/-- Median upper bound at `α = 1 / 2`: for `1 ≤ k` and `l : ℝ≥0`, the median of
`noncentralChiSquaredMeasure k l` is at most `(√k + √(2 * log 2)) ^ 2 + l`. -/
theorem noncentralChiSquared_quantile_half_le {k : ℝ} (hk : 1 ≤ k) (l : ℝ≥0) :
    (noncentralChiSquaredMeasure k l).quantile (1 / 2) ≤
      (√k + √(2 * Real.log 2)) ^ 2 + (l : ℝ) := by
  let c : ℝ := (√k + √(2 * Real.log 2)) ^ 2
  have hc : k < c := by
    have hlog : 0 < √(2 * Real.log 2) :=
      Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos one_lt_two))
    have hk_pos : 0 < √k := Real.sqrt_pos.mpr (by linarith)
    dsimp only [c]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ k)]
  have hlim := tendsto_shiftedCdf_atTop (c := c) hk
  have hanti := shiftedCdf_antitoneOn hk hc
  have hge_half : 1 / 2 ≤ shiftedCdf k c (l : ℝ) :=
    le_of_tendsto hlim <| by
      filter_upwards [eventually_ge_atTop (l : ℝ)] with x hx
      exact hanti (mem_Ici.mpr l.coe_nonneg) (mem_Ici.mpr (l.coe_nonneg.trans hx)) hx
  have hcdf_eq :
      shiftedCdf k c (l : ℝ) = cdf (noncentralChiSquaredMeasure k l) (c + (l : ℝ)) := by
    rw [cdf_noncentralChiSquaredMeasure_eq (by linarith)]
    rfl
  rw [hcdf_eq] at hge_half
  exact (Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr hge_half

/-! ### 4. Chebyshev lower quantile bound -/

/-- Chebyshev lower bound on the `β`-quantile of `noncentralChiSquaredMeasure k l` for `k ≥ 0`,
`l : ℝ≥0`, and `β ∈ (0, 1)`. -/
theorem le_noncentralChiSquared_quantile {k : ℝ} (hk : 0 ≤ k) (l : ℝ≥0) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    k + (l : ℝ) - √(2 * (k + 2 * (l : ℝ)) / β) ≤
      (noncentralChiSquaredMeasure k l).quantile β := by
  set c : ℝ := k + (l : ℝ) - √(2 * (k + 2 * (l : ℝ)) / β)
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (quantile_noncentralChiSquaredMeasure_nonneg hk l ⟨hβ0, hβ1⟩)
  have hne : k ≠ 0 ∨ l ≠ 0 := by
    by_contra h0
    simp only [not_or, not_not] at h0
    rcases h0 with ⟨rfl, rfl⟩
    dsimp only [c] at hc
    simp at hc
  have hnum_pos : 0 < 2 * (k + 2 * (l : ℝ)) := by
    rcases hne with hk0 | hl0
    · have : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0); positivity
    · have : 0 < (l : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hl0); positivity
  let η : ℝ := √(2 * (k + 2 * (l : ℝ)) / β)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hnum_pos hβ0)
  let μ : Measure ℝ := noncentralChiSquaredMeasure k l
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  have hmem : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_pow_noncentralChiSquaredMeasure k l 2)
  have hcheb := meas_ge_le_variance_div_sq hmem hη_pos
  dsimp only [μ] at hcheb
  rw [show (∫ x : ℝ, id x ∂noncentralChiSquaredMeasure k l) =
      ∫ x : ℝ, x ∂noncentralChiSquaredMeasure k l from rfl,
    integral_id_noncentralChiSquaredMeasure hk,
    variance_id_noncentralChiSquaredMeasure hk] at hcheb
  have hvar_eq : 2 * (k + 2 * (l : ℝ)) / η ^ 2 = β := by
    dsimp only [η]
    rw [Real.sq_sqrt (div_pos hnum_pos hβ0).le, div_div_cancel₀ hnum_pos.ne']
  rw [hvar_eq] at hcheb
  have hsub : Iic c ⊆ {x : ℝ | η ≤ |x - (k + (l : ℝ))|} := by
    intro x hx
    simp only [mem_Iic, mem_ofPred_eq] at hx ⊢
    exact le_trans (by dsimp only [c, η] at hx; linarith) (neg_le_abs _)
  have hcdf_le : cdf μ c ≤ β := by
    rw [cdf_eq_real, measureReal_def]
    calc (μ (Iic c)).toReal
        ≤ (μ {x : ℝ | η ≤ |x - (k + (l : ℝ))|}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (ENNReal.ofReal β).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = β := ENNReal.toReal_ofReal hβ0.le
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hy0.trans (quantile_noncentralChiSquaredMeasure_nonneg hk l ⟨hβ0, hβ1⟩)
  · have hlt : cdf μ y < β :=
      (strictMonoOn_cdf_noncentralChiSquaredMeasure hk hne hy0.le hc.le hy).trans_le hcdf_le
    exact ((Measure.lt_quantile_iff μ hβ0 hβ1).mpr hlt).le

/-! ### 5. Counterexamples to L1106 / L1108 and repaired small-`α` lower bounds -/

private lemma quarter_le_inv_sqrt_two_pi : (1 / 4 : ℝ) ≤ 1 / √(2 * Real.pi) := by
  have hsq : √(2 * Real.pi) ≤ 4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq

private lemma gaussianQ_one_lt_25_div_126 : gaussianQ 1 < 25 / 126 := by
  have hmit := gaussianQ_lt_mitrinovic zero_lt_one
  have hexp : Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 : ℝ) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (-(1 : ℝ) ^ 2 / 2)]
  have hsqrt2pi : (12 / 5 : ℝ) < √(2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have hsp_inv : (√(2 * Real.pi))⁻¹ < 5 / 12 := by
    have hmul : (√(2 * Real.pi))⁻¹ * √(2 * Real.pi) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))]
  have hden : (14 / 5 : ℝ) < 1 + √((1 : ℝ) ^ 2 + 8 / Real.pi) := by
    have hrad : (9 / 5 : ℝ) < √((1 : ℝ) ^ 2 + 8 / Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      have hdiv : (160 / 63 : ℝ) < 8 / Real.pi :=
        (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
      linarith
    linarith
  have hpdf : gaussianPDFReal 0 1 1 < 5 / 18 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((1 : ℝ) ^ 2 / 2) = -(1 : ℝ) ^ 2 / 2 by ring]
    nlinarith [Real.exp_pos (-(1 : ℝ) ^ 2 / 2)]
  have hrhs : 2 * gaussianPDFReal 0 1 1 / (1 + √((1 : ℝ) ^ 2 + 8 / Real.pi)) < 25 / 126 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact hmit.trans hrhs

/-- Counterexample refuting the paper's normal quantile lower bound under `α ≤ 1 / √(2 * π)`:
at `α = 1 / 4 ≤ 1 / √(2 * π)`, `(gaussianReal 0 1).quantile (1 - 1 / 4) < √(log 4)`. -/
theorem not_sqrt_log_one_div_le_gaussianReal_quantile_one_sub_quarter :
    (1 / 4 : ℝ) ≤ 1 / √(2 * Real.pi) ∧
      (gaussianReal 0 1).quantile (1 - 1 / 4) < √(Real.log (1 / (1 / 4))) := by
  refine ⟨quarter_le_inv_sqrt_two_pi, ?_⟩
  have hcdf : 1 - 1 / 4 < cdf (gaussianReal 0 1) 1 := by
    have hQ := gaussianQ_one_lt_25_div_126
    rw [gaussianQ_eq_one_sub_cdf] at hQ
    linarith
  have hq_le : (gaussianReal 0 1).quantile (1 - 1 / 4) ≤ 1 :=
    (Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr hcdf.le
  have hlog : 1 < Real.log (1 / (1 / 4 : ℝ)) := by
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num, ← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  exact hq_le.trans_lt (Real.lt_sqrt_of_sq_lt (by simpa using hlog))

/-- Central chi-squared counterexample refuting the paper's lower bound under `α ≤ 1 / √(2 * π)`:
at `n = 2`, `λ = 0`, and `α = 3 / 8 ≤ 1 / √(2 * π)`,
`q_{χ²_2(0), 5/8} = 2 * log (8 / 3) < 1 + log (8 / 3)`. -/
theorem noncentralChiSquared_quantile_two_zero_counterexample :
    (3 / 8 : ℝ) ≤ 1 / √(2 * Real.pi) ∧
      (noncentralChiSquaredMeasure 2 0).quantile (1 - 3 / 8) <
        (2 : ℝ) - 1 + 2 * √(Real.log (1 / (3 / 8)) * ((0 : ℝ≥0) : ℝ)) + ((0 : ℝ≥0) : ℝ) +
          Real.log (1 / (3 / 8)) := by
  have halpha : (3 / 8 : ℝ) ≤ 1 / √(2 * Real.pi) := by
    have hsq : √(2 * Real.pi) ≤ 8 / 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
    rw [show (3 / 8 : ℝ) = 1 / (8 / 3) by norm_num]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq
  refine ⟨halpha, ?_⟩
  rw [noncentralChiSquaredMeasure_zero_noncentrality,
    quantile_chiSquaredMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
    show (2 : ℝ) / 2 = 1 by norm_num,
    inverseRegularizedGamma_one ⟨by norm_num, by norm_num⟩,
    show 1 - (1 - (3 / 8 : ℝ)) = (8 / 3 : ℝ)⁻¹ by norm_num,
    Real.log_inv, neg_neg]
  simp only [NNReal.coe_zero, mul_zero, Real.sqrt_zero, add_zero, one_div_div]
  have hlog : Real.log (8 / 3 : ℝ) < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  linarith

/-- Noncentral chi-squared counterexample refuting the paper's lower bound under
`α ≤ 1 / √(2 * π)`: at `n = 1`, `λ = 4`, and `α = 1 / 4 ≤ 1 / √(2 * π)`,
`q_{χ²_1(4), 3/4} < 4 * √(log 4) + 4 + log 4`. -/
theorem noncentralChiSquared_quantile_one_four_counterexample :
    (1 / 4 : ℝ) ≤ 1 / √(2 * Real.pi) ∧
      (noncentralChiSquaredMeasure 1 4).quantile (1 - 1 / 4) <
        (1 : ℝ) - 1 + 2 * √(Real.log (1 / (1 / 4)) * ((4 : ℝ≥0) : ℝ)) + ((4 : ℝ≥0) : ℝ) +
          Real.log (1 / (1 / 4)) := by
  refine ⟨quarter_le_inv_sqrt_two_pi, ?_⟩
  have hcdf : 1 - 1 / 4 < cdf (noncentralChiSquaredMeasure 1 4) 9 := by
    have hlaw : noncentralChiSquaredMeasure 1 4 = (gaussianReal 2 1).map (fun x : ℝ ↦ x ^ 2) := by
      have hsq := gaussianReal_map_sq_noncentral 2
      have hnn : ‖(2 : ℝ)‖₊ ^ 2 = (4 : ℝ≥0) := by ext; norm_num
      rw [hnn] at hsq
      exact hsq.symm
    have hprob : IsProbabilityMeasure (gaussianReal 2 1) := inferInstance
    rw [hlaw, cdf_eq_real, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
    have hset : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic 9 = Icc (-3 : ℝ) 3 := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_Icc]
      constructor
      · intro hx
        have h : |x| ≤ 3 := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact abs_le.mp h
      · intro hx
        nlinarith [hx.1, hx.2]
    rw [hset, measureReal_gaussianReal_eq_cdf_zero_one 2 one_ne_zero (by norm_num)
      Ioo_subset_Icc_self Subset.rfl]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]
    have hQ1 : gaussianQ 1 < 25 / 126 := gaussianQ_one_lt_25_div_126
    have hQ5 : gaussianQ 5 < 1 / 20 := by
      have h1 := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := 5) (by norm_num)
      have hexp : Real.exp (-(5 : ℝ) ^ 2 / 2) ≤ 2 / 27 := by
        have hpow : (27 / 2 : ℝ) ≤ Real.exp (25 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (25 / 2 : ℝ)]
        have hprod : Real.exp (25 / 2 : ℝ) * Real.exp (-(5 : ℝ) ^ 2 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-(5 : ℝ) ^ 2 / 2)]
      linarith
    rw [gaussianQ_eq_one_sub_cdf] at hQ1
    rw [gaussianQ_eq_cdf_neg] at hQ5
    norm_num at hQ5 ⊢
    linarith
  have hq_le : (noncentralChiSquaredMeasure 1 4).quantile (1 - 1 / 4) ≤ 9 :=
    (Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr hcdf.le
  have hlog4 : 4 / 3 < Real.log 4 := by
    have hexp4 : Real.exp 4 < 4 ^ 3 := by
      rw [show Real.exp 4 = Real.exp ((4 : ℕ) * 1) by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := by gcongr
        _ < 4 ^ 3 := by norm_num
    have hlt := Real.log_lt_log (Real.exp_pos 4) hexp4
    rw [Real.log_exp, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hsqrt_gt : 11 / 10 < √(Real.log 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hrhs : (1 : ℝ) - 1 + 2 * √(Real.log (1 / (1 / 4)) * ((4 : ℝ≥0) : ℝ)) + ((4 : ℝ≥0) : ℝ) +
      Real.log (1 / (1 / 4)) > 9 := by
    have hmul : √(Real.log (1 / (1 / 4 : ℝ)) * ((4 : ℝ≥0) : ℝ)) = 2 * √(Real.log 4) := by
      rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num, show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_mul (by linarith), Real.sqrt_sq zero_le_two]
      ring
    rw [hmul, show (1 / (1 / 4 : ℝ)) = 4 by norm_num, show ((4 : ℝ≥0) : ℝ) = 4 by norm_num]
    linarith
  linarith

private lemma alpha_lt_gaussianQ_sqrt_log {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ Real.exp (-4)) :
    α < gaussianQ √(Real.log (1 / α)) := by
  let L : ℝ := Real.log (1 / α)
  have hL : 4 ≤ L := by
    have hexp : Real.exp 4 ≤ 1 / α := (le_div_iff₀ hα0).mpr <| by
      calc Real.exp 4 * α ≤ Real.exp 4 * Real.exp (-4) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; norm_num
    exact (Real.le_log_iff_exp_le (div_pos one_pos hα0)).mpr hexp
  have hx_pos : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hmills := div_add_one_lt_millsRatio √L
  rw [Real.sq_sqrt (by linarith)] at hmills
  have hQ_gt : √L / (L + 1) * gaussianPDFReal 0 1 √L < gaussianQ √L := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_lt_mul_of_pos_right hmills (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  let g : ℝ → ℝ := fun u ↦ Real.exp (u / 2) * √u / (u + 1)
  have hg_mono : MonotoneOn g (Ici 4) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 4) ?_ ?_ ?_
    · intro u (hu : 4 ≤ u)
      have hc1 : ContinuousAt (fun x : ℝ ↦ Real.exp (x / 2) * √x) u :=
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const 2)).mul
          Real.continuous_sqrt.continuousAt
      have hc2 : ContinuousAt (fun x : ℝ ↦ x + 1) u := continuousAt_id.add continuousAt_const
      exact (hc1.div hc2 (by linarith)).continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu4 : 4 < u := hu
      exact ((((hasDerivAt_id' u).div_const 2).exp.mul
        (Real.hasDerivAt_sqrt (by linarith))).div
        ((hasDerivAt_id' u).add_const 1) (by linarith)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu4 : 4 < u := hu
      have hu0 : 0 < u := by linarith
      have hd_num : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2) * √x)
          (Real.exp (u / 2) * (1 / 2) * √u + Real.exp (u / 2) * (1 / (2 * √u))) u := by
        have he : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
          simpa using ((hasDerivAt_id' u).div_const 2).exp
        exact he.mul (Real.hasDerivAt_sqrt hu0.ne')
      have hd : HasDerivAt g
          (((Real.exp (u / 2) * (1 / 2) * √u + Real.exp (u / 2) * (1 / (2 * √u))) *
            (u + 1) - Real.exp (u / 2) * √u * 1) / (u + 1) ^ 2) u :=
        hd_num.div ((hasDerivAt_id' u).add_const 1) (by linarith)
      rw [hd.deriv]
      set s := √u
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu0
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hs2 : s ^ 2 = u := Real.sq_sqrt hu0.le
      have hnum_eq : ((Real.exp (u / 2) * (1 / 2) * s + Real.exp (u / 2) * (1 / (2 * s))) *
            (u + 1) - Real.exp (u / 2) * s * 1) =
          Real.exp (u / 2) * (u ^ 2 + 1) / (2 * s) := by
        field_simp [hs0]
        rw [hs2]
        ring
      rw [hnum_eq]
      positivity
  have hg4_gt : √(2 * Real.pi) < g 4 := by
    have hsp : √(2 * Real.pi) < 26 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 10)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
    have he2 : (7.3441 : ℝ) < Real.exp (4 / 2 : ℝ) := by
      rw [show (4 / 2 : ℝ) = 2 by norm_num,
        show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (7.3441 : ℝ) = (2.71 : ℝ) ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by gcongr
    have hg4_eq : g 4 = Real.exp (4 / 2) * 2 / 5 := by
      dsimp only [g]
      rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      ring
    linarith
  have hgL : √(2 * Real.pi) < g L := hg4_gt.trans_le (hg_mono (by simp) hL hL)
  have hpdf_eq : gaussianPDFReal 0 1 √L = (√(2 * Real.pi))⁻¹ * Real.exp (-L / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt (by linarith),
      show -L / 2 = -(L / 2) by ring]
  have hα_eq : α = Real.exp (-L) := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hα0), one_div, inv_inv]
  have hcomp : α ≤ √L / (L + 1) * gaussianPDFReal 0 1 √L := by
    rw [hα_eq, hpdf_eq]
    have hexp_eq : Real.exp (-L) = Real.exp (-L / 2) * (Real.exp (L / 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq, show √L / (L + 1) * ((√(2 * Real.pi))⁻¹ * Real.exp (-L / 2)) =
        Real.exp (-L / 2) * (√L / (L + 1) * (√(2 * Real.pi))⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _),
      show √L / (L + 1) * (√(2 * Real.pi))⁻¹ * Real.exp (L / 2) =
        g L * (√(2 * Real.pi))⁻¹ by dsimp only [g]; ring]
    rw [le_mul_inv_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
    exact hgL.le
  exact hcomp.trans_lt hQ_gt

/-- Repaired standard normal lower quantile bound: for `0 < α ≤ exp (-4)`,
`√(log (1 / α)) ≤ (gaussianReal 0 1).quantile (1 - α)`. -/
theorem sqrt_log_one_div_le_gaussianReal_quantile_one_sub {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ Real.exp (-4)) :
    √(Real.log (1 / α)) ≤ (gaussianReal 0 1).quantile (1 - α) := by
  have hα_lt1 : α < 1 := hα1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hQ := alpha_lt_gaussianQ_sqrt_log hα0 hα1
  rw [gaussianQ_eq_one_sub_cdf] at hQ
  exact ((Measure.lt_quantile_iff _ (sub_pos.mpr hα_lt1) (sub_lt_self 1 hα0)).mpr
    (by linarith)).le

/-- Repaired `n = 1` noncentral chi-squared lower quantile bound: for `0 < α ≤ exp (-4)` and
`l : ℝ≥0`, `2 * √(log (1 / α) * l) + l + log (1 / α)` is at most
`(noncentralChiSquaredMeasure 1 l).quantile (1 - α)`. -/
theorem le_noncentralChiSquared_quantile_one_one_sub {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ Real.exp (-4)) (l : ℝ≥0) :
    (1 : ℝ) - 1 + 2 * √(Real.log (1 / α) * (l : ℝ)) + (l : ℝ) + Real.log (1 / α) ≤
      (noncentralChiSquaredMeasure 1 l).quantile (1 - α) := by
  have hα_lt1 : α < 1 := hα1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  let L : ℝ := Real.log (1 / α)
  have hL_nonneg : 0 ≤ L :=
    Real.log_nonneg ((one_le_div hα0).mpr hα_lt1.le)
  let q : ℝ := √L
  let m : ℝ := √(l : ℝ)
  have hT_eq : (1 : ℝ) - 1 + 2 * √(L * (l : ℝ)) + (l : ℝ) + L = (q + m) ^ 2 := by
    dsimp only [q, m]
    rw [Real.sqrt_mul hL_nonneg]
    nlinarith [Real.sq_sqrt hL_nonneg, Real.sq_sqrt l.coe_nonneg]
  have hlaw : noncentralChiSquaredMeasure 1 l = (gaussianReal m 1).map (fun x : ℝ ↦ x ^ 2) := by
    have hsq := gaussianReal_map_sq_noncentral m
    have hnn : ‖m‖₊ ^ 2 = l := by
      apply NNReal.eq
      simp [m, Real.sq_sqrt l.coe_nonneg]
    rw [hnn] at hsq
    exact hsq.symm
  have hprob : IsProbabilityMeasure (gaussianReal m 1) := inferInstance
  have hcdf_lt : cdf (noncentralChiSquaredMeasure 1 l) ((q + m) ^ 2) < 1 - α := by
    rw [hlaw, cdf_eq_real, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
    have hsub : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic ((q + m) ^ 2) ⊆ Iic (q + m) := by
      intro x hx
      simp only [mem_preimage, mem_Iic] at hx ⊢
      nlinarith [Real.sqrt_nonneg L, Real.sqrt_nonneg (l : ℝ)]
    have h1 : (gaussianReal m 1).real ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic ((q + m) ^ 2)) ≤
        (gaussianReal m 1).real (Iic (q + m)) := measureReal_mono hsub
    have h2 : (gaussianReal m 1).real (Iic (q + m)) = 1 - gaussianQ q := by
      rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one, add_sub_cancel_right,
        gaussianQ_eq_one_sub_cdf, sub_sub_cancel]
    have hQ := alpha_lt_gaussianQ_sqrt_log hα0 hα1
    linarith
  rw [hT_eq]
  exact ((Measure.lt_quantile_iff _ (sub_pos.mpr hα_lt1) (sub_lt_self 1 hα0)).mpr hcdf_lt).le

private lemma half_mul_gaussianQ_sqrt_log_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ Real.exp (-8)) :
    α < (1 / 2) * gaussianQ √(Real.log (1 / α) + 2 / 3) := by
  let L : ℝ := Real.log (1 / α)
  have hL : 8 ≤ L := by
    have hexp : Real.exp 8 ≤ 1 / α := (le_div_iff₀ hα0).mpr <| by
      calc Real.exp 8 * α ≤ Real.exp 8 * Real.exp (-8) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; norm_num
    exact (Real.le_log_iff_exp_le (div_pos one_pos hα0)).mpr hexp
  let u : ℝ := √(L + 2 / 3)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hmills := div_add_one_lt_millsRatio u
  have hQ_gt : u / (L + 5 / 3) * gaussianPDFReal 0 1 u < gaussianQ u := by
    have hu2 : u ^ 2 + 1 = L + 5 / 3 := by
      dsimp only [u]
      rw [Real.sq_sqrt (by linarith)]
      ring
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, ← hu2]
    exact mul_lt_mul_of_pos_right hmills (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  let h : ℝ → ℝ := fun x ↦ Real.exp (x / 2) * √(x + 2 / 3) / (x + 5 / 3)
  have hh_mono : MonotoneOn h (Ici 8) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 8) ?_ ?_ ?_
    · intro x (hx : 8 ≤ x)
      have hc1 : ContinuousAt (fun y : ℝ ↦ Real.exp (y / 2) * √(y + 2 / 3)) x :=
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const 2)).mul
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_id.add continuousAt_const))
      have hc2 : ContinuousAt (fun y : ℝ ↦ y + 5 / 3) x :=
        continuousAt_id.add continuousAt_const
      exact (hc1.div hc2 (by linarith)).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx8 : 8 < x := hx
      have harg : HasDerivAt (fun y : ℝ ↦ y + 2 / 3) 1 x := (hasDerivAt_id' x).add_const _
      exact ((((hasDerivAt_id' x).div_const 2).exp.mul
        (harg.sqrt (by linarith))).div ((hasDerivAt_id' x).add_const (5 / 3))
        (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx8 : 8 < x := hx
      have hx_pos : 0 < x + 2 / 3 := by linarith
      have harg : HasDerivAt (fun y : ℝ ↦ y + 2 / 3) 1 x := (hasDerivAt_id' x).add_const _
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (y / 2)) (Real.exp (x / 2) * (1 / 2)) x := by
        simpa using ((hasDerivAt_id' x).div_const 2).exp
      have hd : HasDerivAt h
          (((Real.exp (x / 2) * (1 / 2) * √(x + 2 / 3) +
            Real.exp (x / 2) * (1 / (2 * √(x + 2 / 3)))) * (x + 5 / 3) -
            Real.exp (x / 2) * √(x + 2 / 3) * 1) / (x + 5 / 3) ^ 2) x :=
        (he.mul (harg.sqrt hx_pos.ne')).div ((hasDerivAt_id' x).add_const (5 / 3)) (by linarith)
      rw [hd.deriv]
      set s := √(x + 2 / 3)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hs2 : s ^ 2 = x + 2 / 3 := Real.sq_sqrt hx_pos.le
      have hnum_eq : ((Real.exp (x / 2) * (1 / 2) * s +
            Real.exp (x / 2) * (1 / (2 * s))) * (x + 5 / 3) -
          Real.exp (x / 2) * s * 1) =
          Real.exp (x / 2) * (x ^ 2 + 4 / 3 * x + 13 / 9) / (2 * s) := by
        field_simp [hs0]
        rw [hs2]
        ring
      rw [hnum_eq]
      have hx0 : 0 ≤ x := by linarith
      positivity
  have hh8_gt : 2 * √(2 * Real.pi) * Real.exp (1 / 3) < h 8 := by
    have hsp : √(2 * Real.pi) < 26 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 10)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
    have he13 : Real.exp (1 / 3 : ℝ) < 14 / 10 := by
      have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 < (14 / 10 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]
        have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
        norm_num
        linarith
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
    have hrhs_ub : 2 * √(2 * Real.pi) * Real.exp (1 / 3) < 2 * (26 / 10) * (14 / 10) := by
      have h1 : 2 * √(2 * Real.pi) < 2 * (26 / 10) := by linarith
      exact mul_lt_mul' h1.le he13 (Real.exp_pos _).le (by norm_num)
    have he4 : (53 : ℝ) < Real.exp (8 / 2 : ℝ) := by
      rw [show (8 / 2 : ℝ) = 4 by norm_num,
        show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (53 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := by gcongr
    have hsq8 : (29 / 10 : ℝ) < √(8 + 2 / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlhs_lb : (159 / 10 : ℝ) < h 8 := by
      dsimp only [h]
      rw [lt_div_iff₀ (by norm_num)]
      nlinarith [Real.exp_pos (8 / 2 : ℝ)]
    linarith
  have hhL : 2 * √(2 * Real.pi) * Real.exp (1 / 3) < h L :=
    hh8_gt.trans_le (hh_mono (by simp) hL hL)
  have hpdf_eq : gaussianPDFReal 0 1 u =
      (√(2 * Real.pi))⁻¹ * (Real.exp (-L / 2) * (Real.exp (1 / 3))⁻¹) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt (by linarith),
      ← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring
  have hα_eq : α = Real.exp (-L) := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hα0), one_div, inv_inv]
  have hcomp : α ≤ (1 / 2) * (u / (L + 5 / 3) * gaussianPDFReal 0 1 u) := by
    rw [hα_eq, hpdf_eq]
    have hexp_eq : Real.exp (-L) = Real.exp (-L / 2) * (Real.exp (L / 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq, show (1 / 2) * (u / (L + 5 / 3) *
        ((√(2 * Real.pi))⁻¹ * (Real.exp (-L / 2) * (Real.exp (1 / 3))⁻¹))) =
        Real.exp (-L / 2) * ((1 / 2) * (u / (L + 5 / 3)) * (√(2 * Real.pi))⁻¹ *
          (Real.exp (1 / 3))⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hden_pos : 0 < 2 * √(2 * Real.pi) * Real.exp (1 / 3) := by positivity
    rw [show (1 / 2) * (u / (L + 5 / 3)) * (√(2 * Real.pi))⁻¹ * (Real.exp (1 / 3))⁻¹ *
        Real.exp (L / 2) = h L * (2 * √(2 * Real.pi) * Real.exp (1 / 3))⁻¹ by
      dsimp only [h, u]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
        (Real.exp_pos (1 / 3 : ℝ)).ne']]
    rw [le_mul_inv_iff₀ hden_pos, one_mul]
    exact hhL.le
  exact hcomp.trans_lt (mul_lt_mul_of_pos_left hQ_gt (by norm_num))

/-- Repaired noncentral chi-squared lower quantile bound: for every `n ≥ 1`, `l : ℝ≥0`, and
`0 < α ≤ exp (-8)`, `n - 1 + 2 * √(log (1 / α) * l) + l + log (1 / α)` is at most
`(noncentralChiSquaredMeasure n l).quantile (1 - α)`. -/
theorem le_noncentralChiSquared_quantile_one_sub {n : ℕ} (hn : 1 ≤ n) (l : ℝ≥0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ Real.exp (-8)) :
    (n : ℝ) - 1 + 2 * √(Real.log (1 / α) * (l : ℝ)) + (l : ℝ) + Real.log (1 / α) ≤
      (noncentralChiSquaredMeasure n l).quantile (1 - α) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hα4 : α ≤ Real.exp (-4) := hα1.trans (Real.exp_le_exp.mpr (by norm_num))
    simpa only [Nat.cast_one] using le_noncentralChiSquared_quantile_one_one_sub hα0 hα4 l
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hα_lt1 : α < 1 := hα1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  let L : ℝ := Real.log (1 / α)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hα0).mpr hα_lt1.le)
  let Y_law : Measure ℝ := chiSquaredMeasure ((n : ℝ) - 1)
  let W_law : Measure ℝ := noncentralChiSquaredMeasure 1 l
  have hY_prob : IsProbabilityMeasure Y_law :=
    isProbabilityMeasure_chiSquaredMeasure (by linarith)
  have hW_prob : IsProbabilityMeasure W_law :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one l
  let a : ℝ := ((n : ℝ) - 1) - 2 / 3
  let u : ℝ := √(L + 2 / 3)
  let m : ℝ := √(l : ℝ)
  let b : ℝ := (u + m) ^ 2
  let T : ℝ := (n : ℝ) - 1 + 2 * √(L * (l : ℝ)) + (l : ℝ) + L
  have hTab : T ≤ a + b := by
    have hL_le : √(L * (l : ℝ)) ≤ √((L + 2 / 3) * (l : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) l.coe_nonneg)
    have hmul : √((L + 2 / 3) * (l : ℝ)) = u * m := by
      dsimp only [u, m]; rw [Real.sqrt_mul (by linarith)]
    have hu2 : u ^ 2 = L + 2 / 3 := Real.sq_sqrt (by linarith)
    have hm2 : m ^ 2 = (l : ℝ) := Real.sq_sqrt l.coe_nonneg
    dsimp only [T, a, b]
    linarith [hL_le, hmul, show (u + m) ^ 2 = u ^ 2 + 2 * (u * m) + m ^ 2 by ring]
  have hY_tail : 1 / 2 < Y_law.real (Ioi a) := by
    have hcr := sub_one_third_div_lt_quantile_gammaMeasure_one_half
      (α := ((n : ℝ) - 1) / 2) (r := 1 / 2) (by linarith) one_half_pos
    rw [← chiSquaredMeasure_eq_gammaMeasure (by linarith : 0 < (n : ℝ) - 1)] at hcr
    have ha_eq : ((((n : ℝ) - 1) / 2 - 1 / 3) / (1 / 2)) = a := by
      dsimp only [a]; ring
    rw [ha_eq] at hcr
    have hcdf := (Measure.lt_quantile_iff Y_law (by norm_num) (by norm_num)).mp hcr
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  have hW_tail : gaussianQ u ≤ W_law.real (Ioi b) := by
    have hlaw : W_law = (gaussianReal m 1).map (fun x : ℝ ↦ x ^ 2) := by
      dsimp only [W_law]
      have hsq := gaussianReal_map_sq_noncentral m
      have hnn : ‖m‖₊ ^ 2 = l := by
        apply NNReal.eq
        simp [m, Real.sq_sqrt l.coe_nonneg]
      rw [hnn] at hsq
      exact hsq.symm
    have hprob_g : IsProbabilityMeasure (gaussianReal m 1) := inferInstance
    have hsub : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic b ⊆ Iic (u + m) := by
      intro x hx
      simp only [mem_preimage, mem_Iic] at hx ⊢
      dsimp only [b] at hx
      nlinarith [Real.sqrt_nonneg (L + 2 / 3), Real.sqrt_nonneg (l : ℝ)]
    have hcdf_le : cdf W_law b ≤ 1 - gaussianQ u := by
      dsimp only [W_law] at *
      rw [hlaw, cdf_eq_real, measureReal_def,
        Measure.map_apply (by fun_prop) measurableSet_Iic, ← measureReal_def]
      calc (gaussianReal m 1).real ((fun x : ℝ ↦ x ^ 2) ⁻¹' Iic b)
          ≤ (gaussianReal m 1).real (Iic (u + m)) := measureReal_mono hsub
        _ = 1 - gaussianQ u := by
            rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero]
            simp only [NNReal.coe_one, Real.sqrt_one, div_one, add_sub_cancel_right,
              gaussianQ_eq_one_sub_cdf, sub_sub_cancel]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  have hconv : noncentralChiSquaredMeasure n l = Y_law ∗ W_law := by
    dsimp only [Y_law, W_law]
    rw [← noncentralChiSquaredMeasure_zero_noncentrality ((n : ℝ) - 1),
      noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure (by linarith) zero_le_one]
    congr 1
    · ring
    · simp
  have hcdf_T : cdf (noncentralChiSquaredMeasure n l) T < 1 - α := by
    rw [hconv, Measure.cdf_conv]
    have hmeas : Measurable (fun y : ℝ ↦ cdf W_law (T - y)) :=
      (monotone_cdf W_law).measurable.comp (by fun_prop)
    have hint : Integrable (fun y : ℝ ↦ cdf W_law (T - y)) Y_law :=
      Integrable.of_bound hmeas.aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    have hsplit := integral_add_compl (s := Ioi a) measurableSet_Ioi hint
    have h1 : ∫ y in Ioi a, cdf W_law (T - y) ∂Y_law ≤ Y_law.real (Ioi a) * cdf W_law b := by
      calc ∫ y in Ioi a, cdf W_law (T - y) ∂Y_law
          ≤ ∫ _ in Ioi a, cdf W_law b ∂Y_law := by
            refine setIntegral_mono_on (hint.integrableOn)
              (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioi fun y hy ↦ ?_
            exact monotone_cdf W_law (by linarith [show a < y from hy, hTab])
        _ = Y_law.real (Ioi a) * cdf W_law b := by
            rw [setIntegral_const, smul_eq_mul]
    have h2 : ∫ y in (Ioi a)ᶜ, cdf W_law (T - y) ∂Y_law ≤ Y_law.real (Ioi a)ᶜ := by
      calc ∫ y in (Ioi a)ᶜ, cdf W_law (T - y) ∂Y_law
          ≤ ∫ _ in (Ioi a)ᶜ, (1 : ℝ) ∂Y_law := by
            refine setIntegral_mono_on (hint.integrableOn)
              (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioi.compl fun y _ ↦
              cdf_le_one _ _
        _ = Y_law.real (Ioi a)ᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
    have hcompl : Y_law.real (Ioi a)ᶜ = 1 - Y_law.real (Ioi a) := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    have hcdfW : cdf W_law b = 1 - W_law.real (Ioi b) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; ring
    have hprod_pos : α < Y_law.real (Ioi a) * W_law.real (Ioi b) := by
      have hQ := half_mul_gaussianQ_sqrt_log_add hα0 hα1
      have hQ_pos : 0 < gaussianQ u := gaussianQ_pos u
      have hmul1 : (1 / 2) * gaussianQ u < Y_law.real (Ioi a) * gaussianQ u :=
        mul_lt_mul_of_pos_right hY_tail hQ_pos
      have hmul2 : Y_law.real (Ioi a) * gaussianQ u ≤ Y_law.real (Ioi a) * W_law.real (Ioi b) :=
        mul_le_mul_of_nonneg_left hW_tail (by linarith)
      exact hQ.trans (hmul1.trans_le hmul2)
    rw [hcdfW, mul_sub, mul_one] at h1
    rw [hcompl] at h2
    linarith
  exact ((Measure.lt_quantile_iff _ (sub_pos.mpr hα_lt1) (sub_lt_self 1 hα0)).mpr hcdf_T).le

end Papers.arxiv_2307_10888
