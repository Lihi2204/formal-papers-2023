module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Complex Laplace Transform, Laplace Uniqueness, and Absolute Bromwich Inversion

Formalizes the analytic continuation of the Laplace transform of `chiSquaredLinCombPDFReal`
(`eqn:dens`), absolute Bromwich inversion when `3 ≤ ∑ i, n i`, and Laplace uniqueness helpers on
`Ioi (0 : ℝ)` for `arXiv:2305.07434v1` (`Univariate_integral_reduced.tex:296-302`).

## Main declarations

* `Papers.«arxiv-2305.07434».integrable_exp_neg_mul_chiSquaredLinCombPDFReal`
* `Papers.«arxiv-2305.07434».integral_Ioi_cexp_neg_mul_chiSquaredLinCombPDFReal`
* `Papers.«arxiv-2305.07434».norm_naiveIntegrand_le`,
  `Papers.«arxiv-2305.07434».hasDerivAt_naiveIntegrand_vertical`,
  `Papers.«arxiv-2305.07434».fourier_tilted_chiSquaredLinCombPDFReal`
* `Papers.«arxiv-2305.07434».chiSquaredLinCombPDFReal_eq_bromwich_integral`
* `Papers.«arxiv-2305.07434».eqOn_Ioi_zero_of_withDensity_eq`,
  `Papers.«arxiv-2305.07434».eqOn_Ioi_zero_of_forall_integral_exp_neg_natCast_mul_eq_zero`

## Source correspondence

* `Univariate_integral_reduced.tex:296-302` (`eqn:dens`): complex Laplace transform and absolute
  Bromwich inversion (`∑ i, n i ≥ 3`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology FourierTransform

namespace Papers.arxiv_2305_07434

/-! ### 1. Exponential Tilt Integrability and Complex Laplace Continuation (`eqn:dens`) -/

section ComplexLaplace

/-- Integrability of the exponentially tilted density `exp (-t * s) * f(s)` on `ℝ` whenever
`∀ i, -(θ i) < t`. -/
theorem integrable_exp_neg_mul_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {t : ℝ} (ht : ∀ i, -(θ i) < t) :
    Integrable (fun s : ℝ ↦ Real.exp (-t * s) * chiSquaredLinCombPDFReal θ n γ s) := by
  have hint := integrable_exp_neg_mul_chiSquaredLinCombMeasure hθ (fun i ↦ Nat.cast_nonneg (n i))
    (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩) ht
  change Integrable (fun s : ℝ ↦ Real.exp (-t * s)) (chiSquaredLinCombMeasure _ _ _) at hint
  rw [chiSquaredLinCombMeasure_eq_withDensity hθ hn γ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_chiSquaredLinCombPDFReal θ n γ).aemeasurable
      (Filter.Eventually.of_forall (chiSquaredLinCombPDFReal_nonneg θ n γ))] at hint
  exact hint.congr (Filter.Eventually.of_forall fun s ↦ by simp [smul_eq_mul, mul_comm])

/-- **Equation (2) (`eqn:dens`), complex Laplace transform**: for every `z : ℂ` in the open
right half-plane `∀ i, -(θ i) < z.re`, the Laplace transform of `chiSquaredLinCombPDFReal`
equals `(kappa θ n γ : ℂ) * naiveIntegrand θ n γ z` (`Univariate_integral_reduced.tex:299`). -/
theorem integral_Ioi_cexp_neg_mul_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {z : ℂ} (hz : ∀ i, -(θ i) < z.re) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (-z * s) * (chiSquaredLinCombPDFReal θ n γ s : ℂ) =
      (kappa θ n γ : ℂ) * naiveIntegrand θ n γ z := by
  let U : Set ℂ := {w : ℂ | ∀ i : ι, -(θ i) < w.re}
  have hU_open : IsOpen U := (show U = ⋂ i : ι, {w : ℂ | -(θ i) < w.re} by ext; simp [U]) ▸
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab i ↦ by
    simpa [Complex.real_smul] using lt_of_eq_of_lt
      (show -θ i = a * (-θ i) + b * (-θ i) by rw [← add_mul, hab, one_mul])
      (add_lt_add (mul_lt_mul_of_pos_left (hx i) ha) (mul_lt_mul_of_pos_left (hy i) hb))
  let L : ℂ → ℂ := fun w ↦
    ∫ s in Ioi (0 : ℝ), Complex.exp (-w * s) * (chiSquaredLinCombPDFReal θ n γ s : ℂ)
  let R : ℂ → ℂ := fun w ↦ (kappa θ n γ : ℂ) * naiveIntegrand θ n γ w
  have hL_diff : DifferentiableOn ℂ L U := fun w₀ hw₀ ↦ by
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -(θ i)
    obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : ι ↦ -(θ i)
    have hM : M < w₀.re := by dsimp [M]; rw [hiM]; exact hw₀ iM
    let δ : ℝ := (w₀.re - M) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let t₁ : ℝ := M + δ
    have ht₁ : ∀ i : ι, -(θ i) < t₁ := fun i ↦ lt_of_le_of_lt
      (Finset.le_sup' (fun j : ι ↦ -(θ j)) (Finset.mem_univ i)) (by dsimp [t₁]; linarith)
    let F : ℂ → ℝ → ℂ := fun w s ↦ Complex.exp (-w * s) * (chiSquaredLinCombPDFReal θ n γ s : ℂ)
    let F' : ℂ → ℝ → ℂ := fun w s ↦
      -(s : ℂ) * Complex.exp (-w * s) * (chiSquaredLinCombPDFReal θ n γ s : ℂ)
    have hint_t1 := (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ ht₁).integrableOn
      (s := Ioi (0 : ℝ))
    have hpdf_m : Measurable fun s : ℝ ↦ (chiSquaredLinCombPDFReal θ n γ s : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_chiSquaredLinCombPDFReal θ n γ)
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := fun w ↦
      (((Complex.continuous_exp.comp (continuous_const_mul (-w))).comp
        Complex.continuous_ofReal).measurable.mul hpdf_m).aestronglyMeasurable.restrict
    have hF_int : Integrable (F w₀) (volume.restrict (Ioi 0)) := by
      refine hint_t1.mono' (hF_meas w₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _),
        show (-w₀ * (s : ℂ)).re = -w₀.re * s by simp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by have := mem_Ioi.mp hs; dsimp [t₁, δ]; nlinarith))
        (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 0)) :=
      ((Complex.continuous_ofReal.neg.measurable.mul ((Complex.continuous_exp.comp
        (continuous_const_mul (-w₀))).comp Complex.continuous_ofReal).measurable).mul
        hpdf_m).aestronglyMeasurable.restrict
    have h_bound : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ w ∈ ball w₀ δ,
        ‖F' w s‖ ≤ δ⁻¹ * (Real.exp (-t₁ * s) * chiSquaredLinCombPDFReal θ n γ s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hre_abs := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (w - w₀))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hw))).1
      rw [Complex.sub_re] at hre_abs
      have hre : t₁ + δ ≤ w.re := by dsimp [t₁, δ] at *; linarith
      have hs_exp : s ≤ δ⁻¹ * Real.exp (δ * s) :=
        (show s = δ⁻¹ * (δ * s) by field_simp [hδ.ne']).trans_le (mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (δ * s)]) (inv_nonneg.mpr hδ.le))
      have hexp_w : Real.exp (-w.re * s) ≤ Real.exp (-δ * s) * Real.exp (-t₁ * s) :=
        (Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr (by nlinarith)
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _),
        show (-w * (s : ℂ)).re = -w.re * s by simp]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hs_exp hexp_w (Real.exp_pos _).le
        (by positivity)) (chiSquaredLinCombPDFReal_nonneg θ n γ s)).trans_eq ?_
      rw [mul_assoc δ⁻¹, ← mul_assoc (Real.exp (δ * s)), ← Real.exp_add,
        show δ * s + -δ * s = 0 by ring, Real.exp_zero, one_mul]; ring
    have h_diff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ w ∈ ball w₀ δ,
        HasDerivAt (fun x ↦ F x s) (F' w s) w := Filter.Eventually.of_forall fun s w _ ↦
      (((by simpa using (hasDerivAt_id w).neg.mul_const (s : ℂ) :
        HasDerivAt (fun x : ℂ ↦ -x * (s : ℂ)) (-(s : ℂ)) w).cexp).mul_const
        (chiSquaredLinCombPDFReal θ n γ s : ℂ)).congr_deriv (by simp only [F']; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hδ)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
      (hint_t1.const_mul δ⁻¹) h_diff).2.differentiableAt.differentiableWithinAt
  have hR_diff : DifferentiableOn ℂ R U := fun w hw ↦ by
    have hslit : ∀ i : ι, (θ i : ℂ) + w ∈ Complex.slitPlane := fun i ↦
      Or.inl (by simp; linarith [hw i])
    have hden : ∏ i : ι, ((θ i : ℂ) + w) ^ ((n i : ℂ) / 2) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun i _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero (hslit i)))
    have hnum : DifferentiableAt ℂ
        (fun x : ℂ ↦ Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + x)))) w :=
      DifferentiableAt.cexp (DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_const _).div
        ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id))
        (mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero (hslit i))))
    have hprod : DifferentiableAt ℂ (fun x : ℂ ↦ ∏ i : ι, ((θ i : ℂ) + x) ^ ((n i : ℂ) / 2)) w :=
      DifferentiableAt.fun_finsetProd fun i _ ↦
        ((differentiableAt_const _).add differentiableAt_id).cpow_const (hslit i)
    rw [show R = fun x ↦ (kappa θ n γ : ℂ) * (Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) /
        (4 * ((θ i : ℂ) + x))) / ∏ i : ι, ((θ i : ℂ) + x) ^ ((n i : ℂ) / 2)) from
      funext fun x ↦ by simp only [R, naiveIntegrand_def]]
    exact ((hnum.div hprod hden).const_mul (kappa θ n γ : ℂ)).differentiableWithinAt
  have hreal : ∀ t : ℝ, 0 < t → L (t : ℂ) = R (t : ℂ) := fun t ht ↦ by
    have ht' : ∀ i : ι, -(θ i) < t := fun i ↦ lt_trans (neg_lt_zero.mpr (hθ i)) ht
    have hrew : (fun s : ℝ ↦
        Complex.exp (-(t : ℂ) * (s : ℂ)) * (chiSquaredLinCombPDFReal θ n γ s : ℂ)) =
        fun s ↦ Complex.ofRealCLM (Real.exp (-t * s) * chiSquaredLinCombPDFReal θ n γ s) :=
      funext fun s ↦ by
        rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast; ring
    have hL_eq : L (t : ℂ) =
        ((∫ s in Ioi (0 : ℝ), Real.exp (-t * s) * chiSquaredLinCombPDFReal θ n γ s : ℝ) : ℂ) := by
      change ∫ s in Ioi (0 : ℝ), _ = _
      rw [hrew, Complex.ofRealCLM.integral_comp_comm
        (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ ht').integrableOn]; rfl
    rw [hL_eq, integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ ht',
      Complex.ofReal_prod, ← naiveIntegrand_ofReal hθ n γ ht']
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), L w = R w := by
    rw [Filter.frequently_iff]; intro S hS
    rcases Metric.mem_nhdsWithin_iff.mp hS with ⟨ε, hε, hsub⟩
    let t : ℝ := 1 + min ε 1 / 2
    have hε' : 0 < min ε 1 / 2 := div_pos (lt_min hε zero_lt_one) two_pos
    refine ⟨(t : ℂ), hsub ⟨?_, by
      simpa [Complex.ofReal_inj] using ne_of_gt (by dsimp [t]; linarith)⟩,
      hreal t (by dsimp [t]; linarith)⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by dsimp [t]; linarith)]
    dsimp [t]; linarith [min_le_left ε 1]
  exact (hL_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hR_diff.analyticOnNhd hU_open) hU_conv.isPreconnected
    (fun i ↦ by simp; linarith [hθ i]) hfreq hz

/-- Vertical-line uniform and polynomial decay bounds on `naiveIntegrand θ n γ (t₀ + i y)`
whenever `∀ i, -(θ i) < t₀`. -/
theorem norm_naiveIntegrand_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ) {t₀ : ℝ} (ht₀ : ∀ i, -(θ i) < t₀) :
    ∃ C_flat C_tail : ℝ, 0 < C_flat ∧ 0 < C_tail ∧
      (∀ y : ℝ, ‖naiveIntegrand θ n γ (t₀ + Complex.I * y)‖ ≤ C_flat) ∧
      (∀ y : ℝ, 1 ≤ |y| → ‖naiveIntegrand θ n γ (t₀ + Complex.I * y)‖ ≤
        C_tail * |y| ^ (-((∑ i : ι, (n i : ℝ)) / 2))) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ θ i + t₀
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i : ι ↦ θ i + t₀
  have hm : 0 < m := by dsimp [m]; rw [hj]; linarith [ht₀ j]
  have hw_m : ∀ (i : ι) (y : ℝ), m ≤ ‖(θ i : ℂ) + (t₀ + Complex.I * y)‖ := fun i y ↦ by
    have hre : ((θ i : ℂ) + (t₀ + Complex.I * y)).re = θ i + t₀ := by simp
    exact (hre ▸ Finset.inf'_le (fun k : ι ↦ θ k + t₀) (Finset.mem_univ i)).trans
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  let C_exp : ℝ := Real.exp (∑ i : ι, γ i ^ 2 / (4 * m))
  let C_den : ℝ := ∏ i : ι, m ^ ((n i : ℝ) / 2)
  have hC_den : 0 < C_den := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos hm _
  have hnum : ∀ y : ℝ, ‖Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) /
      (4 * ((θ i : ℂ) + (t₀ + Complex.I * y))))‖ ≤ C_exp := fun y ↦ by
    rw [Complex.norm_exp, Complex.re_sum]
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans ?_)
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      sq_abs]; have := hw_m i y; gcongr
  refine ⟨C_exp / C_den, C_exp, div_pos (Real.exp_pos _) hC_den, Real.exp_pos _,
    fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [naiveIntegrand_def, norm_div]
    refine div_le_div₀ (Real.exp_pos _).le (hnum y) hC_den ?_
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos hm _).le) fun i _ ↦ ?_
    rw [show ((n i : ℂ) / 2) = (((n i : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow hm.le (hw_m i y) (by positivity)
  · have hypos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    rw [naiveIntegrand_def, norm_div, Real.rpow_neg hypos.le, ← div_eq_mul_inv]
    refine div_le_div₀ (Real.exp_pos _).le (hnum y) (Real.rpow_pos_of_pos hypos _) ?_
    rw [Finset.sum_div, Real.rpow_sum_of_pos hypos, norm_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos hypos _).le) fun i _ ↦ ?_
    have him : |y| ≤ ‖(θ i : ℂ) + (t₀ + Complex.I * y)‖ := by
      simpa using Complex.abs_im_le_norm ((θ i : ℂ) + (t₀ + Complex.I * y))
    rw [show ((n i : ℂ) / 2) = (((n i : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
    exact Real.rpow_le_rpow hypos.le him (by positivity)

/-- Derivative of `y ↦ naiveIntegrand θ n γ (t₀ + i y)` along the vertical line `∀ i, -θ i < t₀`.
-/
theorem hasDerivAt_naiveIntegrand_vertical {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} (n : ι → ℕ) (γ : ι → ℝ) {t₀ : ℝ} (ht₀ : ∀ i, -(θ i) < t₀) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ naiveIntegrand θ n γ (t₀ + Complex.I * x))
      (Complex.I * naiveIntegrand θ n γ (t₀ + Complex.I * y) *
        (-∑ i : ι, (((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + (t₀ + Complex.I * y)) ^ 2) +
          ((n i : ℂ) / (2 * ((θ i : ℂ) + (t₀ + Complex.I * y))))))) y := by
  classical
  let z : ℂ := t₀ + Complex.I * y
  have hslit : ∀ i : ι, (θ i : ℂ) + z ∈ Complex.slitPlane := fun i ↦
    Or.inl (by simp [z]; linarith [ht₀ i])
  have hden : ∀ i : ι, (θ i : ℂ) + z ≠ 0 := fun i ↦ Complex.slitPlane_ne_zero (hslit i)
  let N : ℂ → ℂ := fun w ↦ ∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + w))
  let N' : ℂ := -∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + z) ^ 2)
  have hN : HasDerivAt N N' z := by
    refine (HasDerivAt.fun_sum (u := Finset.univ)
      (A' := fun i ↦ -((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + z) ^ 2)) fun i _ ↦ ?_).congr_deriv ?_
    · have hd1 : HasDerivAt (fun w : ℂ ↦ 4 * ((θ i : ℂ) + w)) 4 z := by
        simpa using ((hasDerivAt_id z).const_add (θ i : ℂ)).const_mul 4
      rw [show (fun w : ℂ ↦ ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + w))) =
        fun w ↦ ((γ i : ℂ) ^ 2) * (4 * ((θ i : ℂ) + w))⁻¹ from funext fun w ↦ div_eq_mul_inv _ _]
      exact ((hd1.inv (mul_ne_zero (by norm_num) (hden i))).const_mul _).congr_deriv
        (by have hdi := hden i; field_simp [hdi])
    · simp only [N', neg_div, ← Finset.sum_neg_distrib]
  let P : ℂ → ℂ := fun w ↦ ∏ i : ι, ((θ i : ℂ) + w) ^ (-((n i : ℂ) / 2))
  have hP : HasDerivAt P ((-∑ i : ι, (n i : ℂ) / (2 * ((θ i : ℂ) + z))) * P z) z := by
    let f : ι → ℂ → ℂ := fun i w ↦ ((θ i : ℂ) + w) ^ (-((n i : ℂ) / 2))
    let f' : ι → ℂ := fun i ↦ -((n i : ℂ) / (2 * ((θ i : ℂ) + z))) * f i z
    refine (HasDerivAt.fun_finsetProd (f := f) (f' := f') (u := Finset.univ) fun i _ ↦ by
      have hd1 := ((hasDerivAt_id z).const_add (θ i : ℂ)).cpow_const
        (c := -((n i : ℂ) / 2)) (hslit i)
      dsimp only [id_eq] at hd1; rw [Complex.cpow_sub _ _ (hden i), Complex.cpow_one] at hd1
      exact hd1.congr_deriv (by have hdi := hden i; dsimp [f, f']; field_simp [hdi])).congr_deriv ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp [f', P]; rw [mul_left_comm, Finset.prod_erase_mul Finset.univ (fun j ↦ f j z) hi]
  have hnai : naiveIntegrand θ n γ = fun w ↦ Complex.exp (N w) * P w := funext fun w ↦ by
    rw [naiveIntegrand_def, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ (Complex.cpow_neg _ _).symm)
  have hdz : HasDerivAt (naiveIntegrand θ n γ) (Complex.exp (N z) * P z * (N' +
      (-∑ i : ι, (n i : ℂ) / (2 * ((θ i : ℂ) + z))))) z :=
    hnai ▸ (hN.cexp.fun_mul hP).congr_deriv (by ring)
  have hyz : HasDerivAt (fun x : ℝ ↦ (t₀ : ℂ) + Complex.I * (x : ℂ)) Complex.I y := by
    simpa using (((hasDerivAt_id y).ofReal_comp).const_mul Complex.I).const_add (t₀ : ℂ)
  refine (hdz.comp y hyz).congr_deriv ?_
  rw [show Complex.exp (N z) * P z = naiveIntegrand θ n γ z from by rw [hnai]]
  simp only [N', z, Finset.sum_add_distrib, neg_add]; ring

/-- Fourier transform of the exponentially tilted density `s ↦ exp (-t₀ * s) * f(s)`. -/
theorem fourier_tilted_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {t₀ : ℝ} (ht₀ : ∀ i, -(θ i) < t₀) (ξ : ℝ) :
    𝓕 (fun s : ℝ ↦ ((Real.exp (-t₀ * s) * chiSquaredLinCombPDFReal θ n γ s : ℝ) : ℂ)) ξ =
      (kappa θ n γ : ℂ) * naiveIntegrand θ n γ (t₀ + Complex.I * (2 * Real.pi * ξ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) •
        ((Real.exp (-t₀ * s) * chiSquaredLinCombPDFReal θ n γ s : ℝ) : ℂ)) =
      fun s : ℝ ↦ Complex.exp (-(t₀ + Complex.I * (2 * Real.pi * ξ)) * (s : ℂ)) *
        (chiSquaredLinCombPDFReal θ n γ s : ℂ) from funext fun s ↦ by
      rw [smul_eq_mul, Complex.ofReal_mul (Real.exp (-t₀ * s)), Complex.ofReal_exp, ← mul_assoc,
        ← Complex.exp_add]; congr 2; push_cast; ring,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun s hs ↦ by
      simp [chiSquaredLinCombPDFReal_of_nonpos θ n γ (not_lt.mp (by simpa [mem_Ioi] using hs))]]
  exact integral_Ioi_cexp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ fun i ↦ by simpa using ht₀ i

/-- Cancellation identity `exp (t₀ * s) * (exp (-t₀ * s) * f(s)) = f(s)` in `ℂ`. -/
theorem exp_mul_tilted_pdf {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ)
    (γ : ι → ℝ) (t₀ s : ℝ) :
    Complex.exp ((t₀ * s : ℝ) : ℂ) *
        ((Real.exp (-t₀ * s) * chiSquaredLinCombPDFReal θ n γ s : ℝ) : ℂ) =
      (chiSquaredLinCombPDFReal θ n γ s : ℂ) := by
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [← mul_assoc, ← Complex.exp_add, show (t₀ : ℂ) * s + -(t₀ : ℂ) * s = 0 by ring,
    Complex.exp_zero, one_mul]

/-- **Equation (2) (`eqn:dens`), absolute Bromwich inversion**: when `3 ≤ ∑ i, n i`, the
vertical-line integrand is Lebesgue integrable on `ℝ` and recovers `chiSquaredLinCombPDFReal`
for all `s > 0` (`Univariate_integral_reduced.tex:299-302`). -/
theorem chiSquaredLinCombPDFReal_eq_bromwich_integral {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    (hsum : 3 ≤ ∑ i : ι, n i) {t₀ : ℝ} (ht₀ : ∀ i, -(θ i) < t₀) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : ℝ ↦
        naiveIntegrand θ n γ (t₀ + Complex.I * y) * Complex.exp (s * (t₀ + Complex.I * y))) ∧
      (chiSquaredLinCombPDFReal θ n γ s : ℂ) =
        ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) *
          ∫ y : ℝ, naiveIntegrand θ n γ (t₀ + Complex.I * y) *
            Complex.exp (s * (t₀ + Complex.I * y)) * Complex.I := by
  rcases norm_naiveIntegrand_le θ n γ ht₀ with ⟨C_flat, C_tail, hC_flat, hC_tail, hflat, htail⟩
  have hcont_nai : Continuous fun y : ℝ ↦ naiveIntegrand θ n γ (t₀ + Complex.I * y) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_naiveIntegrand_vertical n γ ht₀ y).continuousAt
  have hint_nai : Integrable fun y : ℝ ↦ naiveIntegrand θ n γ (t₀ + Complex.I * y) := by
    let B₁ : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun _ ↦ C_flat
    let B₂ : ℝ → ℝ := (Ioi (1 : ℝ)).indicator fun y ↦ C_tail * y ^ (-(3 / 2 : ℝ))
    have hB₁ : Integrable B₁ :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hB₂ : Integrable B₂ := IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) zero_lt_one).const_mul
        C_tail) measurableSet_Ioi
    refine ((hB₁.add hB₂).add hB₂.comp_neg).mono' hcont_nai.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hb1 : 0 ≤ B₁ y := Set.indicator_nonneg (fun _ _ ↦ hC_flat.le) y
    have hb2 : ∀ z, 0 ≤ B₂ z := fun z ↦ Set.indicator_nonneg (fun x hx ↦
      mul_nonneg hC_tail.le (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)) z
    change ‖naiveIntegrand θ n γ (t₀ + Complex.I * y)‖ ≤ B₁ y + B₂ y + B₂ (-y)
    by_cases hy : |y| ≤ 1
    · have := Set.indicator_of_mem (mem_Icc.mpr (abs_le.mp hy)) (fun _ : ℝ ↦ C_flat)
      linarith [hflat y, hb2 y, hb2 (-y)]
    · have hy1 : 1 < |y| := lt_of_not_ge hy
      have hexp : -((∑ i : ι, (n i : ℝ)) / 2) ≤ -(3 / 2 : ℝ) := by
        have : (3 : ℝ) ≤ ∑ i : ι, (n i : ℝ) := by exact_mod_cast hsum
        linarith
      have htail' := (htail y hy1.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1.le hexp) hC_tail.le)
      rcases le_total 0 y with hy0 | hy0
      · have hmem : y ∈ Ioi (1 : ℝ) := by rwa [abs_of_nonneg hy0] at hy1
        have hB : C_tail * |y| ^ (-(3 / 2 : ℝ)) ≤ B₂ y + B₂ (-y) := by
          simpa [B₂, hmem, abs_of_nonneg hy0] using le_add_of_nonneg_right (a := B₂ y) (hb2 (-y))
        linarith [hb1]
      · have hmem : -y ∈ Ioi (1 : ℝ) := by rwa [abs_of_nonpos hy0] at hy1
        have hB : C_tail * |y| ^ (-(3 / 2 : ℝ)) ≤ B₂ y + B₂ (-y) := by
          simpa [B₂, hmem, abs_of_nonpos hy0] using le_add_of_nonneg_left (a := B₂ (-y)) (hb2 y)
        linarith [hb1]
  have hint_prod : Integrable fun y : ℝ ↦
      naiveIntegrand θ n γ (t₀ + Complex.I * y) * Complex.exp (s * (t₀ + Complex.I * y)) := by
    refine (hint_nai.norm.const_mul (Real.exp (s * t₀))).mono'
      ((hcont_nai.mul (by fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, show ‖Complex.exp ((s : ℂ) * ((t₀ : ℂ) + Complex.I * (y : ℂ)))‖ =
      Real.exp (s * t₀) by rw [Complex.norm_exp]; simp [mul_add], mul_comm _ (Real.exp (s * t₀))]
  refine ⟨hint_prod, ?_⟩
  let f_t0 : ℝ → ℂ := fun x ↦ ((Real.exp (-t₀ * x) * chiSquaredLinCombPDFReal θ n γ x : ℝ) : ℂ)
  have hf_int : Integrable f_t0 :=
    Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ hn γ ht₀)
  have hFf_eq : 𝓕 f_t0 = fun ξ : ℝ ↦
      (kappa θ n γ : ℂ) * naiveIntegrand θ n γ (t₀ + Complex.I * (2 * Real.pi * ξ)) :=
    funext (fourier_tilted_chiSquaredLinCombPDFReal hθ hn γ ht₀)
  have hFf_int : Integrable (𝓕 f_t0) := by
    rw [hFf_eq]
    simpa [Complex.ofReal_mul] using
      (hint_nai.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)).const_mul
        (kappa θ n γ : ℂ)
  have hcont_f : ContinuousAt f_t0 s := Complex.continuous_ofReal.continuousAt.comp
    (((Real.continuous_exp.comp (continuous_const_mul (-t₀))).continuousAt).mul
      ((continuousOn_chiSquaredLinCombPDFReal_Ioi θ n γ).continuousAt (Ioi_mem_nhds hs)))
  have hinv := hf_int.fourierInv_fourier_eq hFf_int hcont_f
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [RCLike.inner_apply, conj_trivial] at hinv
  have hrew : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * (s * ξ)) * Complex.I) • 𝓕 f_t0 ξ) =
      fun ξ : ℝ ↦ (kappa θ n γ : ℂ) * (Complex.exp (Complex.I * s * (2 * Real.pi * ξ)) *
        naiveIntegrand θ n γ (t₀ + Complex.I * (2 * Real.pi * ξ))) := funext fun ξ ↦ by
    rw [hFf_eq, smul_eq_mul]
    rw [show ((2 * Real.pi * (s * ξ) : ℝ) : ℂ) * Complex.I =
      Complex.I * s * (2 * Real.pi * ξ) by push_cast; ring]; ring
  have hmc := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (Complex.I * s * y) * naiveIntegrand θ n γ (t₀ + Complex.I * y))
    (2 * Real.pi)
  push_cast at hmc
  rw [hrew, integral_const_mul, hmc, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)] at hinv
  have hinv_mul := congrArg (Complex.exp ((t₀ * s : ℝ) : ℂ) * ·) hinv
  rw [exp_mul_tilted_pdf, Complex.real_smul] at hinv_mul
  rw [← hinv_mul, integral_mul_const]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show Complex.exp ((t₀ * s : ℝ) : ℂ) * ((kappa θ n γ : ℂ) *
      (((2 * Real.pi)⁻¹ : ℝ) * ∫ y : ℝ, Complex.exp (Complex.I * s * y) *
        naiveIntegrand θ n γ (t₀ + Complex.I * y))) =
    ((kappa θ n γ : ℂ) / (2 * Real.pi * Complex.I)) *
      ((Complex.exp ((t₀ * s : ℝ) : ℂ) * ∫ y : ℝ, Complex.exp (Complex.I * s * y) *
        naiveIntegrand θ n γ (t₀ + Complex.I * y)) * Complex.I) by
    push_cast; field_simp [Complex.I_ne_zero, hpi], ← integral_const_mul]
  congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [show (s : ℂ) * ((t₀ : ℂ) + Complex.I * y) = ((t₀ * s : ℝ) : ℂ) + Complex.I * s * y by
    push_cast; ring, Complex.exp_add]; ring

end ComplexLaplace

/-! ### 2. Positive-Axis Density Uniqueness and Laplace Determinacy -/

section LaplaceUniqueness

private lemma nonposOn_Ioi_of_setIntegral_Ioo_le_zero {h : ℝ → ℝ} (hcont : ContinuousOn h (Ioi 0))
    (hint : ∀ a b : ℝ, 0 < a → a < b → ∫ s in Ioo a b, h s ≤ 0) :
    ∀ s : ℝ, 0 < s → h s ≤ 0 := fun s hs ↦ by
  by_contra! hpos
  rcases Metric.mem_nhds_iff.mp ((hcont.continuousAt (Ioi_mem_nhds hs)).preimage_mem_nhds
    (Ioi_mem_nhds (by linarith : h s / 2 < h s))) with ⟨δ, hδ, hball⟩
  let δ' := min δ (s / 2)
  have ha : 0 < s - δ' := by linarith [min_le_right δ (s / 2)]
  have hab : s - δ' < s + δ' := by linarith [lt_min hδ (by positivity : 0 < s / 2)]
  have hint_le : ∫ _ in Ioo (s - δ') (s + δ'), (h s / 2) ≤ ∫ x in Ioo (s - δ') (s + δ'), h x :=
    setIntegral_mono_on (integrableOn_const (by simp)) ((hcont.mono fun x (hx : x ∈
      Icc (s - δ') (s + δ')) ↦ lt_of_lt_of_le ha hx.1).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) measurableSet_Ioo fun x hx ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, min_le_left δ (s / 2)])).le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le] at hint_le
  nlinarith [hint _ _ ha hab, lt_min hδ (by positivity : 0 < s / 2)]

private lemma eqOn_Ioi_zero_of_setIntegral_Ioo_eq_zero {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0))
    (hint : ∀ a b : ℝ, 0 < a → a < b → ∫ s in Ioo a b, h s = 0) :
    ∀ s : ℝ, 0 < s → h s = 0 := fun s hs ↦
  le_antisymm
    (nonposOn_Ioi_of_setIntegral_Ioo_le_zero hcont (fun a b ha hab ↦ (hint a b ha hab).le) s hs)
    (neg_nonpos.mp (nonposOn_Ioi_of_setIntegral_Ioo_le_zero hcont.neg
      (fun a b ha hab ↦ by simp only [Pi.neg_apply]; rw [integral_neg, hint a b ha hab, neg_zero])
      s hs))

/-- Two continuous nonnegative densities on `Ioi 0` inducing equal `volume.withDensity` measures
agree pointwise on `Ioi 0`. -/
theorem eqOn_Ioi_zero_of_withDensity_eq {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : ContinuousOn f₁ (Ioi 0)) (hf₂_cont : ContinuousOn f₂ (Ioi 0))
    (hf₁_nn : ∀ z ∈ Ioi 0, 0 ≤ f₁ z) (hf₂_nn : ∀ z ∈ Ioi 0, 0 ≤ f₂ z)
    (hwith : volume.withDensity (fun z ↦ ENNReal.ofReal (f₁ z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (f₂ z))) :
    ∀ z : ℝ, 0 < z → f₁ z = f₂ z := fun z hz ↦ by
  refine sub_eq_zero.mp (eqOn_Ioi_zero_of_setIntegral_Ioo_eq_zero (hf₁_cont.sub hf₂_cont)
    (fun a b ha hab ↦ ?_) z hz)
  have hi₁ : IntegrableOn f₁ (Ioo a b) := (hf₁_cont.mono fun x (hx : x ∈ Icc a b) ↦
    lt_of_lt_of_le ha hx.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi₂ : IntegrableOn f₂ (Ioo a b) := (hf₂_cont.mono fun x (hx : x ∈ Icc a b) ↦
    lt_of_lt_of_le ha hx.1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm := congrArg (fun m : Measure ℝ ↦ (m (Ioo a b)).toReal) hwith
  rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hi₁
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ hf₁_nn z (lt_trans ha hz.1)),
    ← ofReal_integral_eq_lintegral_ofReal hi₂
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ hf₂_nn z (lt_trans ha hz.1)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun z hz ↦
      hf₁_nn z (lt_trans ha hz.1)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun z hz ↦
      hf₂_nn z (lt_trans ha hz.1))] at hm
  simp_rw [Pi.sub_apply]; rw [integral_sub hi₁ hi₂, hm, sub_self]

/-- Laplace transform uniqueness on `Ioi 0`: an integrable function continuous on `(0, ∞)` whose
Laplace transform vanishes at every `n : ℕ` vanishes identically on `(0, ∞)`. -/
theorem eqOn_Ioi_zero_of_forall_integral_exp_neg_natCast_mul_eq_zero {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0)) (hint : IntegrableOn h (Ioi 0))
    (hmom : ∀ n : ℕ, ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * h s = 0) :
    ∀ s : ℝ, 0 < s → h s = 0 := by
  let hp : ℝ → ℝ := fun s ↦ max (h s) 0
  let hm : ℝ → ℝ := fun s ↦ max (-h s) 0
  have hp_nn : ∀ s, 0 ≤ hp s := fun s ↦ le_max_right _ _
  have hm_nn : ∀ s, 0 ≤ hm s := fun s ↦ le_max_right _ _
  have hpm : ∀ s, hp s - hm s = h s := fun s ↦ by
    dsimp [hp, hm]; rcases le_total 0 (h s) with hs | hs <;> simp [hs]
  have hp_meas : AEStronglyMeasurable hp (volume.restrict (Ioi 0)) :=
    (continuous_max.comp_continuousOn (hcont.prodMk continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioi
  have hm_meas : AEStronglyMeasurable hm (volume.restrict (Ioi 0)) :=
    (continuous_max.comp_continuousOn (hcont.neg.prodMk continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioi
  have hp_int : IntegrableOn hp (Ioi 0) := hint.norm.mono' hp_meas
    (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (hp_nn s), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hm_int : IntegrableOn hm (Ioi 0) := hint.norm.mono' hm_meas
    (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (hm_nn s), Real.norm_eq_abs, ← abs_neg]
      exact max_le (le_abs_self _) (abs_nonneg _))
  let νp : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (hp s)
  let νm : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (hm s)
  let μp : Measure ℝ≥0 := νp.map Real.toNNReal
  let μm : Measure ℝ≥0 := νm.map Real.toNNReal
  have heq_mom : ∀ n : ℕ,
      ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μp =
        ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μm := fun n ↦ by
    have hbd : ∀ {q : ℝ → ℝ}, (∀ s, 0 ≤ q s) → IntegrableOn q (Ioi 0) →
        AEStronglyMeasurable q (volume.restrict (Ioi 0)) →
        ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂((volume.restrict (Ioi 0)).withDensity
          fun s ↦ ENNReal.ofReal (q s)).map Real.toNNReal =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * q s := by
      intro q hq_nn hq_int hq_meas
      have hν_fin : IsFiniteMeasure
          ((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (q s)) := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hq_int (Filter.Eventually.of_forall hq_nn)]
        exact ENNReal.ofReal_lt_top⟩
      have hint_exp : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (x : ℝ)))
          (((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (q s)).map
            Real.toNNReal) := by
        have : IsFiniteMeasure
            (((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (q s)).map
              Real.toNNReal) := Measure.isFiniteMeasure_map _ _
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg n)) x.2
      rw [integral_map measurable_real_toNNReal.aemeasurable hint_exp.aestronglyMeasurable]
      have hdens := TauCeti.Probability.integral_withDensity_ofReal (μ := volume.restrict (Ioi 0))
        hq_meas.aemeasurable (Filter.Eventually.of_forall hq_nn)
        (fun s : ℝ ↦ Real.exp (-(n : ℝ) * (Real.toNNReal s : ℝ)))
      change _ = ∫ s in Ioi (0 : ℝ), q s • Real.exp (-(n : ℝ) * (Real.toNNReal s : ℝ)) at hdens
      rw [hdens]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      simp [Real.coe_toNNReal s (mem_Ioi.1 hs).le, smul_eq_mul, mul_comm]
    have hint_exp_mul : ∀ {q : ℝ → ℝ}, IntegrableOn q (Ioi 0) →
        AEStronglyMeasurable q (volume.restrict (Ioi 0)) →
        IntegrableOn (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * q s) (Ioi 0) := by
      intro q hq_int hq_meas
      refine hq_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hq_meas)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg n)) (mem_Ioi.1 hs).le))
    rw [hbd hp_nn hp_int hp_meas, hbd hm_nn hm_int hm_meas, ← sub_eq_zero,
      ← integral_sub (hint_exp_mul hp_int hp_meas) (hint_exp_mul hm_int hm_meas)]
    simp_rw [← mul_sub, hpm]
    exact hmom n
  have : IsFiniteMeasure νp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (Filter.Eventually.of_forall hp_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure νm := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm_int (Filter.Eventually.of_forall hm_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μp := Measure.isFiniteMeasure_map νp Real.toNNReal
  have : IsFiniteMeasure μm := Measure.isFiniteMeasure_map νm Real.toNNReal
  have hμ_eq : μp = μm := TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq heq_mom
  refine eqOn_Ioi_zero_of_setIntegral_Ioo_eq_zero hcont fun a b ha hab ↦ ?_
  let B : Set ℝ≥0 := {x : ℝ≥0 | a < (x : ℝ) ∧ (x : ℝ) < b}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const NNReal.continuous_coe.measurable).inter
      (measurableSet_lt NNReal.continuous_coe.measurable measurable_const)
  have hpre : Real.toNNReal ⁻¹' B = Ioo a b := by
    ext s; simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, B]
    constructor
    · rintro ⟨h1, h2⟩
      have hs0 : 0 < s := by
        by_contra hle
        simp [Real.toNNReal_of_nonpos (not_lt.1 hle)] at h1
        linarith
      rw [Real.coe_toNNReal s hs0.le] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [Real.coe_toNNReal s (ha.trans h1).le]
      exact ⟨h1, h2⟩
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha.trans hx.1
  have hmeas_eq : ∀ {q : ℝ → ℝ}, (∀ s, 0 ≤ q s) → IntegrableOn q (Ioi 0) →
      (((volume.restrict (Ioi 0)).withDensity fun s ↦ ENNReal.ofReal (q s)).map
          Real.toNNReal B).toReal = ∫ s in Ioo a b, q s := by
    intro q hq_nn hq_int
    rw [Measure.map_apply measurable_real_toNNReal hB, hpre,
      withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hsub, ← ofReal_integral_eq_lintegral_ofReal (hq_int.mono_set hsub)
        (Filter.Eventually.of_forall hq_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hq_nn s)]
  have hint_eq : ∫ s in Ioo a b, hp s = ∫ s in Ioo a b, hm s := by
    rw [← hmeas_eq hp_nn hp_int, ← hmeas_eq hm_nn hm_int]
    exact congrArg (fun m : Measure ℝ≥0 ↦ (m B).toReal) hμ_eq
  have hi_eq : (∫ s in Ioo a b, h s) = (∫ s in Ioo a b, hp s) - ∫ s in Ioo a b, hm s := by
    rw [← integral_sub (hp_int.mono_set hsub) (hm_int.mono_set hsub)]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (hpm s).symm
  rw [hi_eq, hint_eq, sub_self]

end LaplaceUniqueness

end Papers.arxiv_2305_07434
