module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2303_05888.Defs
public import Papers.arxiv_2303_05888.Duality
public import Papers.arxiv_2303_05888.RumAndDivergence
public import TauCeti.Analysis.Convex.Differentiability

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Robust Williams–Daly–Zachary Theorem for `arxiv-2303.05888`

This module formalizes Section 3.3 (`\label{Robust_WDZ}` and surrounding lemmas/examples) of
*A Distributionally Robust Random Utility Model* (`arXiv:2303.05888v1`) inside
`Papers.«arxiv-2303.05888»`.

## Main declarations

* **Automatic dominated-convergence bounds & dual partial derivatives**:
  `deriv_le_slope_of_convexOn`, `abs_mul_deriv_le_of_convexOn`, `integrable_deriv_dualPhi`,
  `integrable_scaled_deriv_dualPhi`, `hasDerivAt_realDualObj_mu`, `hasDerivAt_realDualObj_lam`.
* **Strict convexity & uniqueness of dual solution (Lemma 2, `\label{uniqueness_convexity_RSCM}`)**:
  `strictConvexOn_realDualObj`, `unique_minimizer_realDualObj`.
* **Optimal robust density and measure (Lemma 3, `\label{optimal_mu}`, `\label{Optimal_Density}`)**:
  `robustDensity`, `robustLaw`, `fenchel_equality_of_isSmoothDualPhiGen`, `lemma_optimal_mu`.
* **Kullback–Leibler divergence example (Example 1, `\label{example:kld}`)**:
  `klPhi`, `klPhiStar`, `isPhiDivGen_klPhi`, `isSmoothDualPhiGen_klPhi`, `example_kld_mu_star`,
  `example_kld_reduced_dual`, `example_kld_robustDensity`.
* **Robust Williams–Daly–Zachary Theorem (Theorem 1, `\label{Robust_WDZ}`)**:
  `hasGradientAt_realDualObj_u`, `robust_wdz_surplus`, `hasGradientAt_droSurplus_toReal`,
  `gradient_droSurplus_toReal_eq_choiceProbVec`.

## Source correspondence

Compiled source `Robust_RUM_March_2023_copy.tex`
(`arXiv:2303.05888v1`):
* Sec. 3.3: Assumption 2 (`\label{phi_diffferentiable_Assumption}`),
  Lemma 2 (`\label{uniqueness_convexity_RSCM}`), Lemma 3 (`\label{optimal_mu}`,
  `\label{Optimal_Density}`), Example 1 (`\label{example:kld}`, `\label{KL_Divergence}`–
  `\label{eq:kld.dens}`), Theorem 1 (`\label{Robust_WDZ}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05888

/-! ### Section 1: Automatic Dominated-Convergence Bounds & Partial Derivatives of `realDualObj` -/

section DualDifferentiability

private lemma convex_epigraph_coe {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ { p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2 } := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
  have hconv := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hconv
  nlinarith

private lemma tangent_le_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (s t : ℝ) : f s + deriv f s * (t - s) ≤ f t := by
  have hsub := TauCeti.mem_subdifferential_of_hasFDerivAt
    (B := LinearMap.mul ℝ ℝ) (f := fun x : ℝ ↦ (f x : EReal)) (y := deriv f s)
    (f' := ContinuousLinearMap.toSpanSingleton ℝ (deriv f s))
    (convex_epigraph_coe hf) (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    ((hdiff s).hasDerivAt.hasFDerivAt) (fun v ↦ by simp)
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub
  have h1 := hsub t; simp only [LinearMap.mul_apply'] at h1; linarith

private lemma monotone_deriv_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) : Monotone (deriv f) := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have h1 := tangent_le_of_convexOn hf hdiff x y
    have h2 := tangent_le_of_convexOn hf hdiff y x
    have hprod : 0 ≤ (deriv f y - deriv f x) * (y - x) := by nlinarith
    linarith [nonneg_of_mul_nonneg_left hprod (sub_pos.mpr hlt)]

/-- Forward difference-quotient upper bound for the derivative of a differentiable convex function
on `ℝ` with nonnegative derivative. -/
theorem deriv_le_slope_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (hnonneg : ∀ s : ℝ, 0 ≤ deriv f s) (s : ℝ) {r : ℝ}
    (hr : 0 < r) :
    0 ≤ deriv f s ∧ deriv f s ≤ (f (s + r) - f s) / r :=
  ⟨hnonneg s, (le_div_iff₀ hr).mpr (by linarith [tangent_le_of_convexOn hf hdiff s (s + r)])⟩

/-- Uniform difference bound for `|s * deriv f s|` when `f : ℝ → ℝ` is differentiable and convex
with `0 ≤ deriv f` and `1 < c`. -/
theorem abs_mul_deriv_le_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (hnonneg : ∀ s : ℝ, 0 ≤ deriv f s) (s : ℝ) {c : ℝ}
    (hc : 1 < c) :
    |s * deriv f s| ≤ max ((c - 1)⁻¹ * (f (c * s) - f s)) (f 0 - f s) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg (mul_nonneg hs (hnonneg s))]
    refine le_max_of_le_left ?_
    have hc1 : 0 < c - 1 := sub_pos.mpr hc
    have htan := tangent_le_of_convexOn hf hdiff s (c * s)
    have hmul : (c - 1) * (s * deriv f s) ≤ f (c * s) - f s := by nlinarith
    calc s * deriv f s = (c - 1)⁻¹ * ((c - 1) * (s * deriv f s)) := by field_simp [hc1.ne']
      _ ≤ (c - 1)⁻¹ * (f (c * s) - f s) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc1.le)
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs.le (hnonneg s))]
    exact le_max_of_le_right (by linarith [tangent_le_of_convexOn hf hdiff s 0])

/-- Automatic `F`-integrability of `ε ↦ deriv φStar ((surplusKernel u ε - mu) / lam)` for
`lam > lam₀ ≥ 0` under Assumption 2 (`IsSmoothDualPhiGen φ φStar`). -/
theorem integrable_deriv_dualPhi {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (mu : ℝ)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F) :
    Integrable (fun ε ↦ deriv φStar ((surplusKernel u ε - mu) / lam)) F := by
  have _ := hF.isProb; have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  refine ((hint lam (mu - lam) hlam).sub (hint lam mu hlam)).mono'
    ((measurable_deriv φStar).comp (((measurable_surplusKernel_right u).sub
      measurable_const).div_const lam)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_of_nonneg (hdual.deriv_nonneg _)]
  have hsl := (deriv_le_slope_of_convexOn hdual.strictConvex.convexOn hdual.differentiable
    hdual.deriv_nonneg ((surplusKernel u ε - mu) / lam) zero_lt_one).2
  have harg : (surplusKernel u ε - mu) / lam + 1 = (surplusKernel u ε - (mu - lam)) / lam := by
    field_simp [hlam_pos.ne']; ring
  rwa [div_one, harg] at hsl

/-- Automatic `F`-integrability of
`ε ↦ ((surplusKernel u ε - mu) / lam) * deriv φStar ((surplusKernel u ε - mu) / lam)` for
`lam > lam₀ ≥ 0` under Assumption 2 (`IsSmoothDualPhiGen φ φStar`). -/
theorem integrable_scaled_deriv_dualPhi {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (mu : ℝ)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F) :
    Integrable (fun ε ↦
      ((surplusKernel u ε - mu) / lam) * deriv φStar ((surplusKernel u ε - mu) / lam)) F := by
  have : IsProbabilityMeasure F := hF.isProb
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  let l' : ℝ := (lam + lam₀) / 2
  have hl'_gt : lam₀ < l' := by dsimp [l']; linarith
  have hl'_pos : 0 < l' := lt_of_le_of_lt hlam₀ hl'_gt
  let c : ℝ := lam / l'
  have hc : 1 < c := (one_lt_div hl'_pos).mpr (by dsimp [l']; linarith)
  refine ((((hint l' mu hl'_gt).sub (hint lam mu hlam)).const_mul (c - 1)⁻¹).sup
    ((integrable_const (φStar 0)).sub (hint lam mu hlam))).mono'
    ((((measurable_surplusKernel_right u).sub measurable_const).div_const lam).mul
      ((measurable_deriv φStar).comp
        (((measurable_surplusKernel_right u).sub measurable_const).div_const
          lam))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs := abs_mul_deriv_le_of_convexOn hdual.strictConvex.convexOn hdual.differentiable
    hdual.deriv_nonneg ((surplusKernel u ε - mu) / lam) hc
  have hcarg : c * ((surplusKernel u ε - mu) / lam) = (surplusKernel u ε - mu) / l' := by
    dsimp [c]; field_simp [hl'_pos.ne', hlam_pos.ne']
  rwa [hcarg] at habs

/-- Partial derivative of `mu ↦ realDualObj φStar F ρ u lam mu` for `lam > lam₀ ≥ 0`. -/
theorem hasDerivAt_realDualObj_mu {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (mu : ℝ)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F) :
    HasDerivAt (fun m : ℝ ↦ realDualObj φStar F ρ u lam m)
      (1 - ∫ ε, deriv φStar ((surplusKernel u ε - mu) / lam) ∂F) mu := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  let f : ℝ → EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun m ε ↦ φStar ((surplusKernel u ε - m) / lam)
  let f' : ℝ → EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun m ε ↦ deriv φStar ((surplusKernel u ε - m) / lam) * (-lam⁻¹)
  have hint_deriv : HasDerivAt (fun m : ℝ ↦ ∫ ε, f m ε ∂F) (∫ ε, f' mu ε ∂F) mu := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds mu zero_lt_one)
      (Filter.Eventually.of_forall fun m ↦ (hint lam m hlam).aestronglyMeasurable)
      (hint lam mu hlam)
      (((integrable_deriv_dualPhi hF hdual u hlam₀ hlam mu hint).mul_const
        (-lam⁻¹)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ε m hm ↦ ?_)
      ((integrable_deriv_dualPhi hF hdual u hlam₀ hlam (mu - 1) hint).const_mul lam⁻¹)
      (Filter.Eventually.of_forall fun ε m _ ↦ ?_)).2
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
      change |deriv φStar ((surplusKernel u ε - m) / lam) * -lam⁻¹| ≤
        lam⁻¹ * deriv φStar ((surplusKernel u ε - (mu - 1)) / lam)
      rw [abs_mul, abs_of_nonneg (hdual.deriv_nonneg _), abs_neg,
        abs_of_pos (inv_pos.mpr hlam_pos), mul_comm]
      exact mul_le_mul_of_nonneg_left (monotone_deriv_of_convexOn hdual.strictConvex.convexOn
        hdual.differentiable (div_le_div_of_nonneg_right (by linarith [hm.1]) hlam_pos.le))
        (inv_nonneg.mpr hlam_pos.le)
    · exact (hdual.differentiable.differentiableAt.hasDerivAt).comp m (by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id m).const_sub (surplusKernel u ε)).mul_const lam⁻¹)
  have hfull : HasDerivAt (fun m : ℝ ↦ lam * ρ + m + lam * ∫ ε, f m ε ∂F)
      (1 + lam * ∫ ε, f' mu ε ∂F) mu :=
    ((hasDerivAt_id mu).const_add (lam * ρ)).add (hint_deriv.const_mul lam)
  rw [show (fun m : ℝ ↦ lam * ρ + m + lam * ∫ ε, f m ε ∂F) =
      fun m : ℝ ↦ realDualObj φStar F ρ u lam m from funext fun m ↦ by
    simp [realDualObj_def, f]] at hfull
  refine hfull.congr_deriv ?_
  dsimp [f']; rw [integral_mul_const]; field_simp [hlam_pos.ne']; ring

private lemma abs_scaled_deriv_le_uniform {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    (hdual : IsSmoothDualPhiGen φ φStar) {l₁ l : ℝ} (hl₁ : 0 < l₁) (hl₁_le : l₁ ≤ l) (y : ℝ) :
    |(y / l) * deriv φStar (y / l)| ≤
      max ((y / l₁) * deriv φStar (y / l₁)) ((|y| / l₁) * deriv φStar 0) := by
  have hl_pos : 0 < l := lt_of_lt_of_le hl₁ hl₁_le
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg (mul_nonneg (div_nonneg hy hl_pos.le) (hdual.deriv_nonneg _))]
    have hdiv : y / l ≤ y / l₁ := div_le_div_of_nonneg_left hy hl₁ hl₁_le
    exact le_max_of_le_left (mul_le_mul hdiv
      (monotone_deriv_of_convexOn hdual.strictConvex.convexOn hdual.differentiable hdiv)
      (hdual.deriv_nonneg _) (div_nonneg hy hl₁.le))
  · have hdiv_neg : y / l < 0 := div_neg_of_neg_of_pos hy hl_pos
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hdiv_neg.le (hdual.deriv_nonneg _))]
    refine le_max_of_le_right ?_
    have hneg_div : -(y / l) ≤ |y| / l₁ := by
      rw [abs_of_neg hy, ← neg_div]
      exact div_le_div_of_nonneg_left (neg_nonneg.mpr hy.le) hl₁ hl₁_le
    have hder_le : deriv φStar (y / l) ≤ deriv φStar 0 :=
      monotone_deriv_of_convexOn hdual.strictConvex.convexOn hdual.differentiable hdiv_neg.le
    calc -((y / l) * deriv φStar (y / l)) = -(y / l) * deriv φStar (y / l) := by ring
      _ ≤ (|y| / l₁) * deriv φStar 0 :=
        mul_le_mul hneg_div hder_le (hdual.deriv_nonneg _) (div_nonneg (abs_nonneg y) hl₁.le)

/-- Partial derivative of `lam ↦ realDualObj φStar F ρ u lam mu` for `lam > lam₀ ≥ 0`. -/
theorem hasDerivAt_realDualObj_lam {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (mu : ℝ)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F) :
    HasDerivAt (fun l : ℝ ↦ realDualObj φStar F ρ u l mu)
      (ρ + ∫ ε, φStar ((surplusKernel u ε - mu) / lam) ∂F -
        ∫ ε, ((surplusKernel u ε - mu) / lam) *
          deriv φStar ((surplusKernel u ε - mu) / lam) ∂F) lam := by
  have : IsProbabilityMeasure F := hF.isProb
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  let l₁ : ℝ := (lam + lam₀) / 2
  have hl₁_gt : lam₀ < l₁ := by dsimp [l₁]; linarith
  have hl₁_pos : 0 < l₁ := lt_of_le_of_lt hlam₀ hl₁_gt
  let δ : ℝ := min (lam - l₁) 1
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr (by dsimp [l₁]; linarith)) zero_lt_one
  have hδ_le : δ ≤ lam - l₁ := min_le_left _ _
  let f : ℝ → EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun l ε ↦ φStar ((surplusKernel u ε - mu) / l)
  let f' : ℝ → EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun l ε ↦ deriv φStar ((surplusKernel u ε - mu) / l) * (-(surplusKernel u ε - mu) / l ^ 2)
  have hf'_eq_fn : ∀ l > 0, f' l = fun ε ↦ (-l⁻¹) * (((surplusKernel u ε - mu) / l) *
      deriv φStar ((surplusKernel u ε - mu) / l)) := fun l hl ↦ by
    funext ε; dsimp [f']; field_simp [hl.ne']
  have hint_deriv : HasDerivAt (fun l : ℝ ↦ ∫ ε, f l ε ∂F) (∫ ε, f' lam ε ∂F) lam := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds lam hδ_pos)
      ?_ (hint lam mu hlam) ?_ ?_
      (((integrable_scaled_deriv_dualPhi hF hdual u hlam₀ hl₁_gt mu hint).sup
        ((((((integrable_surplusKernel_of_coords F hF.integrable_coord u).sub
          (integrable_const mu)).abs).div_const l₁).mul_const (deriv φStar 0)))).const_mul l₁⁻¹)
      ?_).2
    · filter_upwards [Metric.ball_mem_nhds lam hδ_pos] with l hl
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
      exact (hint l mu (by linarith [hl.1])).aestronglyMeasurable
    · rw [hf'_eq_fn lam hlam_pos]
      exact ((integrable_scaled_deriv_dualPhi hF hdual u hlam₀ hlam mu hint).const_mul
        (-lam⁻¹)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ε l hl ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
      have hl₁_le : l₁ ≤ l := by linarith [hl.1]
      have hl_pos : 0 < l := lt_of_lt_of_le hl₁_pos hl₁_le
      rw [hf'_eq_fn l hl_pos, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (inv_pos.mpr hl_pos)]
      exact mul_le_mul (inv_anti₀ hl₁_pos hl₁_le)
        (abs_scaled_deriv_le_uniform hdual hl₁_pos hl₁_le _) (abs_nonneg _)
        (inv_nonneg.mpr hl₁_pos.le)
    · refine Filter.Eventually.of_forall fun ε l hl ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
      have hl_ne : l ≠ 0 := (lt_of_lt_of_le hl₁_pos (by linarith [hl.1])).ne'
      exact (hdual.differentiable.differentiableAt.hasDerivAt).comp l
        ((((hasDerivAt_id l).inv hl_ne).const_mul (surplusKernel u ε - mu)).congr_deriv
          (by dsimp; field_simp [hl_ne]))
  have hfull : HasDerivAt (fun l : ℝ ↦ l * ρ + mu + l * ∫ ε, f l ε ∂F)
      (1 * ρ + (1 * (∫ ε, f lam ε ∂F) + lam * (∫ ε, f' lam ε ∂F))) lam :=
    (((hasDerivAt_id lam).mul_const ρ).add_const mu).add ((hasDerivAt_id lam).mul hint_deriv)
  rw [show (fun l : ℝ ↦ l * ρ + mu + l * ∫ ε, f l ε ∂F) =
      fun l : ℝ ↦ realDualObj φStar F ρ u l mu from funext fun l ↦ by
    simp [realDualObj_def, f]] at hfull
  refine hfull.congr_deriv ?_
  rw [hf'_eq_fn lam hlam_pos, integral_const_mul]; dsimp [f]; field_simp [hlam_pos.ne']; ring

end DualDifferentiability

/-! ### Section 2: Strict Convexity & Uniqueness of Dual Solution (Lemma 2) -/

section DualUniqueness

private def coordKernelSubmodule (J : ℕ) (j : Fin (J + 1)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (J + 1))) where
  carrier := { ε | ε j = 0 }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢; simp [hx]

private lemma volume_coordHyperplane_eq_zero {J : ℕ} (j : Fin (J + 1)) (c : ℝ) :
    volume ({ ε : EuclideanSpace ℝ (Fin (J + 1)) | ε j = c }) = 0 := by
  classical
  have hne_top : coordKernelSubmodule J j ≠ ⊤ := fun htop ↦ by
    have hmem : (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin (J + 1))) j = 0 := by
      change WithLp.toLp 2 (Pi.single j (1 : ℝ)) ∈ coordKernelSubmodule J j; rw [htop]; trivial
    simp only [Pi.single_eq_same] at hmem; exact one_ne_zero hmem
  let ε₀ : EuclideanSpace ℝ (Fin (J + 1)) := WithLp.toLp 2 (Pi.single j c)
  have hpre : { ε : EuclideanSpace ℝ (Fin (J + 1)) | ε j = c } = (fun ε ↦ (-ε₀) + ε) ⁻¹'
      (coordKernelSubmodule J j : Set (EuclideanSpace ℝ (Fin (J + 1)))) := by
    ext ε; change ε j = c ↔ ((-ε₀) + ε) j = 0
    simp only [PiLp.add_apply, PiLp.neg_apply, ε₀, Pi.single_eq_same]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hpre, measure_preimage_add volume (-ε₀), Measure.addHaar_submodule volume _ hne_top]

private lemma measure_surplusKernel_eq_zero {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (c : ℝ) :
    F { ε | surplusKernel u ε = c } = 0 :=
  measure_mono_null (fun ε hε ↦ by
      obtain ⟨j, hj⟩ := exists_eq_surplusKernel u ε
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change ε j = c - u j; have heq : surplusKernel u ε = c := hε; linarith)
    (measure_iUnion_null_iff.mpr fun j ↦ hF.ac_volume (volume_coordHyperplane_eq_zero j (c - u j)))

private lemma perspective_combo_bounds {φStar : ℝ → ℝ} (hsc : StrictConvexOn ℝ Set.univ φStar)
    {p₁ p₂ : ℝ × ℝ} (hp1 : 0 < p₁.1) (hp2 : 0 < p₂.1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : ℝ) :
    let p := a • p₁ + b • p₂
    p.1 * φStar ((h - p.2) / p.1) ≤
      a * (p₁.1 * φStar ((h - p₁.2) / p₁.1)) + b * (p₂.1 * φStar ((h - p₂.2) / p₂.1)) ∧
    ((h - p₁.2) / p₁.1 ≠ (h - p₂.2) / p₂.1 →
      p.1 * φStar ((h - p.2) / p.1) <
        a * (p₁.1 * φStar ((h - p₁.2) / p₁.1)) + b * (p₂.1 * φStar ((h - p₂.2) / p₂.1))) := by
  intro p
  have hp_pos : 0 < p.1 := by
    change 0 < (a • p₁ + b • p₂).1; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
  let q₁ : ℝ × ℝ := (h - p₁.2, p₁.1); let q₂ : ℝ × ℝ := (h - p₂.2, p₂.1)
  have hq₁ : q₁ ∈ { q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ } := ⟨hp1, trivial⟩
  have hq₂ : q₂ ∈ { q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ } := ⟨hp2, trivial⟩
  have hq_combo : a • q₁ + b • q₂ = (h - p.2, p.1) := by
    ext
    · simp only [q₁, q₂, p, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc a * (h - p₁.2) + b * (h - p₂.2) = (a + b) * h - (a * p₁.2 + b * p₂.2) := by ring
        _ = h - (a * p₁.2 + b * p₂.2) := by rw [hab, one_mul]
    · simp [q₁, q₂, p]
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hle := (TauCeti.convexOn_realPerspective hsc.convexOn).2 hq₁ hq₂ ha.le hb.le hab
    rw [hq_combo, TauCeti.realPerspective_of_pos _ hp_pos,
      TauCeti.realPerspective_of_pos _ hp1, TauCeti.realPerspective_of_pos _ hp2] at hle
    simpa [q₁, q₂, smul_eq_mul, inv_mul_eq_div] using hle
  · have hlt := TauCeti.strictConvex_realPerspective_of_ne hsc hq₁ hq₂
      (by simpa [q₁, q₂, smul_eq_mul, inv_mul_eq_div] using hne) ha hb hab
    rw [hq_combo, TauCeti.realPerspective_of_pos _ hp_pos,
      TauCeti.realPerspective_of_pos _ hp1, TauCeti.realPerspective_of_pos _ hp2] at hlt
    simpa [q₁, q₂, smul_eq_mul, inv_mul_eq_div] using hlt

/-- **Lemma 2 (`\label{uniqueness_convexity_RSCM}`, strict convexity)**: under Assumptions 1 and 2,
`p ↦ realDualObj φStar F ρ u p.1 p.2` is strictly convex on `{p : ℝ × ℝ | lam₀ < p.1}`. -/
theorem strictConvexOn_realDualObj {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F) :
    StrictConvexOn ℝ { p : ℝ × ℝ | lam₀ < p.1 }
      (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2) := by
  have : IsProbabilityMeasure F := hF.isProb
  have hconv_dom : Convex ℝ { p : ℝ × ℝ | lam₀ < p.1 } := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hp₁ hp₂ ⊢
    rcases lt_or_eq_of_le ha with ha_pos | ha0
    · nlinarith [mul_pos ha_pos (sub_pos.mpr hp₁), mul_nonneg hb (sub_nonneg.mpr hp₂.le), hab]
    · rw [← ha0, zero_add] at hab; rw [← ha0, zero_mul, zero_add, hab, one_mul]; exact hp₂
  refine ⟨hconv_dom, fun p₁ hp₁ p₂ hp₂ hp_ne a b ha hb hab ↦ ?_⟩
  have hp_gt : lam₀ < (a • p₁ + b • p₂).1 := hconv_dom hp₁ hp₂ ha.le hb.le hab
  simp only [mem_ofPred_eq] at hp₁ hp₂
  have hp1_pos : 0 < p₁.1 := lt_of_le_of_lt hlam₀ hp₁
  have hp2_pos : 0 < p₂.1 := lt_of_le_of_lt hlam₀ hp₂
  let p := a • p₁ + b • p₂
  let f : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ p.1 * φStar ((surplusKernel u ε - p.2) / p.1)
  let g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ a * (p₁.1 * φStar ((surplusKernel u ε - p₁.2) / p₁.1)) +
      b * (p₂.1 * φStar ((surplusKernel u ε - p₂.2) / p₂.1))
  have hpt_le : ∀ ε, f ε ≤ g ε := fun ε ↦
    (perspective_combo_bounds hdual.strictConvex hp1_pos hp2_pos ha hb hab _).1
  let E_eq : Set (EuclideanSpace ℝ (Fin (J + 1))) :=
    { ε | (surplusKernel u ε - p₁.2) / p₁.1 = (surplusKernel u ε - p₂.2) / p₂.1 }
  have hE_null : F E_eq = 0 := by
    by_cases hlam_eq : p₁.1 = p₂.1
    · rw [show E_eq = ∅ by
        ext ε; simp only [E_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq; rw [hlam_eq, div_left_inj₀ hp2_pos.ne'] at heq
        exact hp_ne (Prod.ext hlam_eq (by linarith)), measure_empty]
    · let c : ℝ := (p₂.1 * p₁.2 - p₁.1 * p₂.2) / (p₂.1 - p₁.1)
      exact measure_mono_null (fun ε hε ↦ by
          change (surplusKernel u ε - p₁.2) / p₁.1 = (surplusKernel u ε - p₂.2) / p₂.1 at hε
          rw [div_eq_div_iff hp1_pos.ne' hp2_pos.ne'] at hε; change surplusKernel u ε = c
          rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hlam_eq))]; linarith)
        (measure_surplusKernel_eq_zero hF u c)
  have hae_lt : ∀ᵐ ε ∂F, f ε < g ε := by
    have hae_notMem : ∀ᵐ ε ∂F, ε ∉ E_eq := by rw [ae_iff]; convert hE_null using 2; ext ε; simp
    filter_upwards [hae_notMem] with ε hε
    exact (perspective_combo_bounds hdual.strictConvex hp1_pos hp2_pos ha hb hab _).2 hε
  have hf_int : Integrable f F := (hint _ _ hp_gt).const_mul _
  have hg_int : Integrable g F :=
    ((hint _ _ hp₁).const_mul p₁.1 |>.const_mul a).add
      ((hint _ _ hp₂).const_mul p₂.1 |>.const_mul b)
  have hdiff_pos : 0 < ∫ ε, (g ε - f ε) ∂F := by
    refine lt_of_le_of_ne (integral_nonneg fun ε ↦ sub_nonneg.mpr (hpt_le ε)) fun h0 ↦ ?_
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ε ↦ sub_nonneg.mpr (hpt_le ε))
      (hg_int.sub hf_int)).mp h0.symm
    have habsurd : ∀ᵐ ε ∂F, False := by
      filter_upwards [hae_lt, hae0] with ε hlt heq; simp only [Pi.zero_apply] at heq; linarith
    rw [ae_iff] at habsurd; simp at habsurd
  rw [integral_sub hg_int hf_int] at hdiff_pos
  have hg_eq : ∫ ε, g ε ∂F =
      a * (p₁.1 * ∫ ε, φStar ((surplusKernel u ε - p₁.2) / p₁.1) ∂F) +
        b * (p₂.1 * ∫ ε, φStar ((surplusKernel u ε - p₂.2) / p₂.1) ∂F) := by
    dsimp [g]; rw [integral_add ((hint _ _ hp₁).const_mul p₁.1 |>.const_mul a)
      ((hint _ _ hp₂).const_mul p₂.1 |>.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hf_eq : ∫ ε, f ε ∂F = p.1 * ∫ ε, φStar ((surplusKernel u ε - p.2) / p.1) ∂F := by
    dsimp [f]; rw [integral_const_mul]
  simp only [realDualObj_def, p, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hdiff_pos hf_eq hg_eq ⊢
  linarith

/-- **Lemma 2 (`\label{uniqueness_convexity_RSCM}`, uniqueness)**: any two minimizers of
`realDualObj φStar F ρ u` on `{p : ℝ × ℝ | lam₀ < p.1}` coincide. -/
theorem unique_minimizer_realDualObj {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : lam₀ < p₁.1) (hp₂ : lam₀ < p₂.1)
    (hmin₁ : IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } p₁)
    (hmin₂ : IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } p₂) :
    p₁ = p₂ := by
  by_contra hne
  let mid : ℝ × ℝ := ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂)
  have hmid_mem : mid ∈ { p : ℝ × ℝ | lam₀ < p.1 } := by
    change lam₀ < ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
  have hlt := (strictConvexOn_realDualObj hF hdual ρ u hlam₀ hint).2 hp₁ hp₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 := hmin₁ hmid_mem; have hle2 := hmin₂ hmid_mem
  dsimp [mid] at hle1 hle2
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hlt
  linarith

end DualUniqueness

/-! ### Section 3: Optimal Robust Density and Measure (Lemma 3) -/

section OptimalDensity

/-- The robust likelihood ratio `g^\star(ε) / f(ε) = φ*′((H(u, ε) - μ) / λ)`
(`\label{Optimal_Density}`). -/
def robustDensity {J : ℕ} (φStar : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (lam mu : ℝ) (ε : EuclideanSpace ℝ (Fin (J + 1))) : ℝ :=
  deriv φStar ((surplusKernel u ε - mu) / lam)

theorem robustDensity_def {J : ℕ} (φStar : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (lam mu : ℝ) :
    robustDensity φStar u lam mu =
      fun ε ↦ deriv φStar ((surplusKernel u ε - mu) / lam) := by rfl

@[simp]
theorem robustDensity_apply {J : ℕ} (φStar : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (lam mu : ℝ) (ε : EuclideanSpace ℝ (Fin (J + 1))) :
    robustDensity φStar u lam mu ε = deriv φStar ((surplusKernel u ε - mu) / lam) := by rfl

/-- The robust probability measure `G^\star` with density `robustDensity φStar u lam mu`
with respect to nominal law `F`. -/
def robustLaw {J : ℕ} (φStar : ℝ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (lam mu : ℝ) : Measure (EuclideanSpace ℝ (Fin (J + 1))) :=
  F.withDensity (fun ε ↦ ENNReal.ofReal (robustDensity φStar u lam mu ε))

theorem robustLaw_def {J : ℕ} (φStar : ℝ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (lam mu : ℝ) :
    robustLaw φStar F u lam mu =
      F.withDensity (fun ε ↦ ENNReal.ofReal (robustDensity φStar u lam mu ε)) := by rfl

/-- Fenchel-Young equality `φ(φ*′(s)) = s * φ*′(s) - φ*(s)` for `IsPhiDivGen φ` and
`IsSmoothDualPhiGen φ φStar`. -/
theorem fenchel_equality_of_isSmoothDualPhiGen {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    (hφ : IsPhiDivGen φ) (hdual : IsSmoothDualPhiGen φ φStar) (s : ℝ) :
    φ (deriv φStar s) ≠ ⊤ ∧
      (φ (deriv φStar s)).toReal = s * deriv φStar s - φStar s := by
  let B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, B x y = ℓ x := fun ℓ ↦
    ⟨ℓ 1, fun x ↦ by
      have hx : ℓ x = x * ℓ 1 := by simpa [smul_eq_mul] using ℓ.map_smul x (1 : ℝ)
      simp [B, hx]⟩
  have hbiconj : TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B φ) = φ :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hφ.convex_epigraph hφ.closed_lsc
      fun t ↦ ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ.nonneg t))
  have hconj_eq : TauCeti.fenchelConjugate B φ = fun z : ℝ ↦ (φStar z : EReal) := by
    funext z; rw [← phiConj_def, hdual.conj_eq z]
  have hsub_phi : s ∈ TauCeti.subdifferential B φ (deriv φStar s) := by
    refine (TauCeti.mem_subdifferential_fenchelConjugate_iff B
      (congrFun hbiconj (deriv φStar s))).mp ?_
    rw [hconj_eq]
    exact TauCeti.mem_subdifferential_of_hasFDerivAt
      (B := B.flip) (f := fun x : ℝ ↦ (φStar x : EReal))
      (convex_epigraph_coe hdual.strictConvex.convexOn)
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (hdual.differentiable.differentiableAt.hasDerivAt.hasFDerivAt) (fun v ↦ by simp [B])
  refine ⟨TauCeti.ne_top_of_mem_subdifferential (B := B) hsub_phi, ?_⟩
  have heq :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (B := B) hsub_phi
  rw [hconj_eq] at heq; simp only [EReal.toReal_coe, B, LinearMap.mul_apply'] at heq; linarith

/-- **Lemma 3 (`\label{optimal_mu}`, `\label{Optimal_Density}`)**: at an interior dual minimizer
`(lamStar, muStar)` with `lam₀ < lamStar`, the induced `robustLaw φStar F u lamStar muStar` is a
probability measure in `uncertaintySet φ F ρ` attaining `D_φ(G^\star ‖ F) = ρ` and
`realDualObj φStar F ρ u lamStar muStar = rumSurplus G^\star u`. -/
theorem lemma_optimal_mu {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lam₀ lamStar muStar : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hlam : lam₀ < lamStar)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F)
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } (lamStar, muStar)) :
    (∫ ε, robustDensity φStar u lamStar muStar ε ∂F = 1) ∧
      (ρ + ∫ ε, φStar ((surplusKernel u ε - muStar) / lamStar) ∂F =
        ∫ ε, ((surplusKernel u ε - muStar) / lamStar) *
          robustDensity φStar u lamStar muStar ε ∂F) ∧
      IsProbabilityMeasure (robustLaw φStar F u lamStar muStar) ∧
      robustLaw φStar F u lamStar muStar ≪ F ∧
      phiDivergence φ (robustLaw φStar F u lamStar muStar) F = ENNReal.ofReal ρ ∧
      robustLaw φStar F u lamStar muStar ∈ uncertaintySet φ F ρ ∧
      Integrable (surplusKernel 0) (robustLaw φStar F u lamStar muStar) ∧
      realDualObj φStar F ρ u lamStar muStar =
        rumSurplus (robustLaw φStar F u lamStar muStar) u := by
  have : IsProbabilityMeasure F := hF.isProb
  have hlam_pos : 0 < lamStar := lt_of_le_of_lt hlam₀ hlam
  have hloc_mu : IsLocalMin (fun m : ℝ ↦ realDualObj φStar F ρ u lamStar m) muStar :=
    Filter.Eventually.of_forall fun m ↦
      hmin (show (lamStar, m) ∈ { p : ℝ × ℝ | lam₀ < p.1 } from hlam)
  have hloc_lam : IsLocalMin (fun l : ℝ ↦ realDualObj φStar F ρ u l muStar) lamStar := by
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    exact hmin (show (l, muStar) ∈ { p : ℝ × ℝ | lam₀ < p.1 } from hl)
  have hfoc_mu_zero :=
    hloc_mu.hasDerivAt_eq_zero (hasDerivAt_realDualObj_mu hF hdual ρ u hlam₀ hlam muStar hint)
  have hfoc_mu : ∫ ε, robustDensity φStar u lamStar muStar ε ∂F = 1 := by
    simp only [robustDensity_apply]; linarith
  have hfoc_lam_zero :=
    hloc_lam.hasDerivAt_eq_zero (hasDerivAt_realDualObj_lam hF hdual ρ u hlam₀ hlam muStar hint)
  have hfoc_lam :
      ρ + ∫ ε, φStar ((surplusKernel u ε - muStar) / lamStar) ∂F =
        ∫ ε, ((surplusKernel u ε - muStar) / lamStar) *
          robustDensity φStar u lamStar muStar ε ∂F := by
    simp only [robustDensity_apply]; linarith
  let L : EuclideanSpace ℝ (Fin (J + 1)) → ℝ := robustDensity φStar u lamStar muStar
  let GStar : Measure (EuclideanSpace ℝ (Fin (J + 1))) := robustLaw φStar F u lamStar muStar
  have hL_meas : Measurable L :=
    (measurable_deriv φStar).comp
      (((measurable_surplusKernel_right u).sub measurable_const).div_const lamStar)
  have hL_nonneg : ∀ ε, 0 ≤ L ε := fun ε ↦ hdual.deriv_nonneg _
  have hL_int : Integrable L F := integrable_deriv_dualPhi hF hdual u hlam₀ hlam muStar hint
  have hG_prob : IsProbabilityMeasure GStar := ⟨by
    dsimp [GStar]; rw [robustLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hL_int (Filter.Eventually.of_forall hL_nonneg),
      hfoc_mu, ENNReal.ofReal_one]⟩
  have hG_ac : GStar ≪ F := withDensity_absolutelyContinuous F _
  have hrn : GStar.rnDeriv F =ᵐ[F] fun ε ↦ ENNReal.ofReal (L ε) :=
    F.rnDeriv_withDensity (ENNReal.measurable_ofReal.comp hL_meas)
  have hfench := fun ε ↦
    fenchel_equality_of_isSmoothDualPhiGen hφ hdual ((surplusKernel u ε - muStar) / lamStar)
  have hscaled_int : Integrable (fun ε ↦ ((surplusKernel u ε - muStar) / lamStar) * L ε) F :=
    integrable_scaled_deriv_dualPhi hF hdual u hlam₀ hlam muStar hint
  have hphiStar_int := hint lamStar muStar hlam
  have hphi_fn : (fun ε ↦ (φ (L ε)).toReal) = fun ε ↦
      ((surplusKernel u ε - muStar) / lamStar) * L ε -
        φStar ((surplusKernel u ε - muStar) / lamStar) := funext fun ε ↦ (hfench ε).2
  have hdiv : phiDivergence φ GStar F = ENNReal.ofReal ρ := by
    rw [phiDivergence_of_ac φ hG_ac]
    have hae : (fun ε ↦ erealToENNReal (φ (GStar.rnDeriv F ε).toReal)) =ᵐ[F]
        fun ε ↦ ENNReal.ofReal ((φ (L ε)).toReal) := by
      filter_upwards [hrn] with ε hε
      rw [hε, ENNReal.toReal_ofReal (hL_nonneg ε), erealToENNReal_def]
      split_ifs with htop
      · exact absurd htop (hfench ε).1
      · rfl
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (hphi_fn ▸ hscaled_int.sub hphiStar_int)
        (Filter.Eventually.of_forall fun ε ↦ EReal.toReal_nonneg (hφ.nonneg (L ε)))]
    congr 1; rw [hphi_fn, integral_sub hscaled_int hphiStar_int]; linarith
  have hG_mem : GStar ∈ uncertaintySet φ F ρ := by
    rw [mem_uncertaintySet_iff]; exact ⟨hG_prob, hG_ac, hdiv.le⟩
  have hLH_eq_fn : (fun ε ↦ L ε * surplusKernel u ε) =
      fun ε ↦ lamStar * (((surplusKernel u ε - muStar) / lamStar) * L ε) + muStar * L ε := by
    funext ε; field_simp [hlam_pos.ne']; ring
  have hLH_int : Integrable (fun ε ↦ L ε * surplusKernel u ε) F :=
    hLH_eq_fn ▸ (hscaled_int.const_mul lamStar).add (hL_int.const_mul muStar)
  have hG0 : Integrable (surplusKernel 0) GStar := by
    dsimp [GStar]
    rw [robustLaw_def, show (fun ε ↦ ENNReal.ofReal (robustDensity φStar u lamStar muStar ε)) =
      ENNReal.ofReal ∘ L from rfl,
      integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hL_meas) (by simp)]
    refine (hLH_int.abs.add (hL_int.const_mul ‖u‖)).mono'
      ((measurable_surplusKernel_right 0).mul
        ((ENNReal.measurable_ofReal.comp hL_meas).ennreal_toReal)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ε ↦ ?_)
    dsimp [Function.comp]
    rw [ENNReal.toReal_ofReal (hL_nonneg ε), abs_mul, abs_of_nonneg (hL_nonneg ε),
      abs_mul, abs_of_nonneg (hL_nonneg ε)]
    have h1 := abs_le.mp (abs_surplusKernel_sub_le 0 u ε)
    rw [zero_sub, norm_neg] at h1
    have hdiff : |surplusKernel 0 ε| ≤ |surplusKernel u ε| + ‖u‖ :=
      abs_le.mpr ⟨by linarith [h1.1, neg_abs_le (surplusKernel u ε)],
        by linarith [h1.2, le_abs_self (surplusKernel u ε)]⟩
    nlinarith [hL_nonneg ε]
  have hrum : rumSurplus GStar u = realDualObj φStar F ρ u lamStar muStar := by
    dsimp [GStar]
    rw [rumSurplus_apply, robustLaw_def,
      show (fun ε ↦ ENNReal.ofReal (robustDensity φStar u lamStar muStar ε)) =
        ENNReal.ofReal ∘ L from rfl,
      integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hL_meas)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (surplusKernel u),
      show (fun ε ↦ ((ENNReal.ofReal ∘ L) ε).toReal • surplusKernel u ε) =
        fun ε ↦ L ε * surplusKernel u ε from
        funext fun ε ↦ by simp [ENNReal.toReal_ofReal (hL_nonneg ε), smul_eq_mul],
      hLH_eq_fn, integral_add (hscaled_int.const_mul lamStar) (hL_int.const_mul muStar),
      integral_const_mul, integral_const_mul]
    change lamStar * (∫ ε, ((surplusKernel u ε - muStar) / lamStar) *
      robustDensity φStar u lamStar muStar ε ∂F) +
      muStar * (∫ ε, robustDensity φStar u lamStar muStar ε ∂F) = _
    rw [hfoc_mu, ← hfoc_lam, realDualObj_def]; ring
  exact ⟨hfoc_mu, hfoc_lam, hG_prob, hG_ac, hdiv, hG_mem, hG0, hrum.symm⟩

end OptimalDensity

/-! ### Section 4: Kullback–Leibler Divergence Example (Example 1) -/

section KLDivergenceExample

/-- Normalized Kullback–Leibler divergence generator `φ(t) = t log t - t + 1` for `t ≥ 0` and
`⊤` for `t < 0` (`\label{example:kld}`, `\label{KL_Divergence}`). -/
def klPhi (t : ℝ) : EReal :=
  if 0 ≤ t then ((t * Real.log t - t + 1 : ℝ) : EReal) else ⊤

theorem klPhi_def (t : ℝ) :
    klPhi t = if 0 ≤ t then ((t * Real.log t - t + 1 : ℝ) : EReal) else ⊤ := by rfl

/-- Convex conjugate `φ*(s) = e^s - 1` of the normalized Kullback–Leibler generator `klPhi`. -/
def klPhiStar (s : ℝ) : ℝ := Real.exp s - 1

theorem klPhiStar_def (s : ℝ) : klPhiStar s = Real.exp s - 1 := by rfl

private lemma kl_real_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * Real.log t - t + 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hmul := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hpos) hpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at hmul; linarith

private lemma kl_real_tangent_le (s t : ℝ) (ht : 0 ≤ t) :
    s * t - (t * Real.log t - t + 1) ≤ Real.exp s - 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp only [mul_zero, Real.log_zero, sub_self, zero_add, zero_sub,
      neg_le_sub_iff_le_add, le_add_iff_nonneg_left]
    exact (Real.exp_pos s).le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos s) hpos)
    rw [Real.log_div (Real.exp_pos s).ne' hpos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hmul' : s * t - t * Real.log t ≤ Real.exp s - t := by
      calc s * t - t * Real.log t = t * (s - Real.log t) := by ring
        _ ≤ t * (Real.exp s / t - 1) := hmul
        _ = Real.exp s - t := by field_simp [hpos.ne']
    linarith

/-- `klPhi` belongs to the class `Φ` of $\phi$-divergence generators (`IsPhiDivGen`). -/
theorem isPhiDivGen_klPhi : IsPhiDivGen klPhi where
  convex_epigraph := by
    rintro ⟨t₁, y₁⟩ h₁ ⟨t₂, y₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, klPhi_def] at h₁ h₂ ⊢
    have ht₁ : 0 ≤ t₁ := by by_contra! hlt; rw [ite_eq_right (not_le.mpr hlt)] at h₁; simp at h₁
    have ht₂ : 0 ≤ t₂ := by by_contra! hlt; rw [ite_eq_right (not_le.mpr hlt)] at h₂; simp at h₂
    rw [ite_eq_left ht₁, EReal.coe_le_coe_iff] at h₁
    rw [ite_eq_left ht₂, EReal.coe_le_coe_iff] at h₂
    have ht_nn : 0 ≤ (a • (t₁, y₁) + b • (t₂, y₂)).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    rw [ite_eq_left ht_nn, EReal.coe_le_coe_iff]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at ht_nn ⊢
    have hconv := Real.convexOn_mul_log.2 (by exact ht₁) (by exact ht₂) ha hb hab
    simp only [smul_eq_mul] at hconv
    have hlin : -(a * t₁ + b * t₂) + 1 = a * (-t₁ + 1) + b * (-t₂ + 1) := by
      calc -(a * t₁ + b * t₂) + 1 = -(a * t₁ + b * t₂) + (a + b) := by rw [hab]
        _ = a * (-t₁ + 1) + b * (-t₂ + 1) := by ring
    nlinarith [h₁, h₂, hconv, hlin]
  closed_lsc := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · rw [show klPhi ⁻¹' Set.Ioi ⊤ = ∅ by ext t; simp]; exact isOpen_empty
    · rcases eq_or_ne y ⊥ with rfl | hy_bot
      · rw [show klPhi ⁻¹' Set.Ioi ⊥ = Set.univ by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true, klPhi_def]
          split_ifs; exacts [EReal.bot_lt_coe _, bot_lt_top]]
        exact isOpen_univ
      · set r : ℝ := y.toReal; rw [← EReal.coe_toReal hy_top hy_bot]
        have hopen_pos : IsOpen { t : ℝ | r < t * Real.log t - t + 1 } :=
          isOpen_lt continuous_const
            ((Real.continuous_mul_log.sub continuous_id).add continuous_const)
        by_cases hr_lt : r < 1
        · rw [show klPhi ⁻¹' Set.Ioi (r : EReal) =
              Set.Iio 0 ∪ { t : ℝ | r < t * Real.log t - t + 1 } by
            ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_Iio,
              Set.mem_ofPred_eq, klPhi_def]
            by_cases ht : 0 ≤ t
            · rw [ite_eq_left ht, EReal.coe_lt_coe_iff]
              exact ⟨Or.inr, fun h ↦ h.elim (fun hlt ↦ absurd ht (not_le.mpr hlt)) id⟩
            · rw [ite_eq_right ht]
              exact ⟨fun _ ↦ Or.inl (not_le.mp ht), fun _ ↦ EReal.coe_lt_top _⟩]
          exact isOpen_Iio.union hopen_pos
        · rw [show klPhi ⁻¹' Set.Ioi (r : EReal) =
              Set.Iio 0 ∪ (Set.Ioi 0 ∩ { t : ℝ | r < t * Real.log t - t + 1 }) by
            ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_Iio,
              Set.mem_inter_iff, Set.mem_ofPred_eq, klPhi_def]
            by_cases ht : 0 ≤ t
            · rw [ite_eq_left ht, EReal.coe_lt_coe_iff]
              rcases eq_or_lt_of_le ht with rfl | hpos
              · simp [hr_lt]
              · exact ⟨fun h ↦ Or.inr ⟨hpos, h⟩,
                  fun h ↦ h.elim (fun hlt ↦ absurd ht (not_le.mpr hlt)) And.right⟩
            · rw [ite_eq_right ht]
              exact ⟨fun _ ↦ Or.inl (not_le.mp ht), fun _ ↦ EReal.coe_lt_top _⟩]
          exact isOpen_Iio.union (isOpen_Ioi.inter hopen_pos)
  nonneg := fun t ↦ by
    rw [klPhi_def]; split_ifs with ht; exacts [EReal.coe_nonneg.mpr (kl_real_nonneg ht), le_top]
  map_one := by simp [klPhi_def]
  dom_nonneg := fun t ht ↦ by rw [klPhi_def, ite_eq_right (not_le.mpr ht)]
  one_mem_interior_dom := mem_interior.mpr ⟨Set.Ioi 0, fun t ht ↦ by
    change klPhi t ≠ ⊤; rw [klPhi_def, ite_eq_left ht.le]; exact EReal.coe_ne_top _,
    isOpen_Ioi, zero_lt_one⟩
  finite_at_zero := by rw [klPhi_def, ite_eq_left le_rfl]; exact EReal.coe_ne_top _

private lemma deriv_klPhiStar_eq (s : ℝ) : deriv klPhiStar s = Real.exp s :=
  ((Real.hasDerivAt_exp s).sub_const (1 : ℝ)).deriv

/-- `(klPhi, klPhiStar)` satisfies Assumption 2 (`IsSmoothDualPhiGen`). -/
theorem isSmoothDualPhiGen_klPhi : IsSmoothDualPhiGen klPhi klPhiStar where
  conj_eq := fun s ↦ by
    rw [phiConj_apply]
    refine le_antisymm (iSup_le fun t ↦ ?_) (le_iSup_of_le (Real.exp s) ?_)
    · rw [klPhi_def]; split_ifs with ht
      · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, klPhiStar_def, mul_comm t s]
        exact kl_real_tangent_le s t ht
      · rw [EReal.sub_top]; exact bot_le
    · rw [klPhi_def, ite_eq_left (Real.exp_pos s).le, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        klPhiStar_def, Real.log_exp]; linarith
  strictConvex := strictConvexOn_exp.add_const (-1)
  differentiable := fun _ ↦ Real.differentiableAt_exp.sub (differentiableAt_const 1)
  deriv_nonneg := fun s ↦ by rw [deriv_klPhiStar_eq]; exact (Real.exp_pos s).le

private lemma integral_exp_surplus_pos {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lam : ℝ}
    (hint : Integrable (fun ε ↦ Real.exp (surplusKernel u ε / lam)) F) :
    0 < ∫ ε, Real.exp (surplusKernel u ε / lam) ∂F := by
  have : IsProbabilityMeasure F := hF.isProb
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun h0 ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint).mp h0.symm
  have habsurd : ∀ᵐ ε ∂F, False := by
    filter_upwards [hae0] with ε hε; exact (Real.exp_pos _).ne' hε
  rw [ae_iff] at habsurd; simp at habsurd

private lemma realDualObj_klPhiStar_eq {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (lam m : ℝ)
    (hint : Integrable (fun ε ↦ Real.exp (surplusKernel u ε / lam)) F) :
    realDualObj klPhiStar F ρ u lam m =
      lam * ρ + m +
        lam * (Real.exp (-m / lam) * (∫ ε, Real.exp (surplusKernel u ε / lam) ∂F) - 1) := by
  have : IsProbabilityMeasure F := hF.isProb
  rw [realDualObj_def,
    show (fun ε ↦ klPhiStar ((surplusKernel u ε - m) / lam)) =
      fun ε ↦ Real.exp (-m / lam) * Real.exp (surplusKernel u ε / lam) - 1 from
      funext fun ε ↦ by
        rw [klPhiStar_def, sub_div, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm,
          neg_div],
    integral_sub (hint.const_mul _) (integrable_const (1 : ℝ)), integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- **Example 1 (`\label{example:kld}`, optimal `μ^\star`)**: for Kullback–Leibler divergence and
`λ > 0`, `μ^\star = λ log E_F[exp(H(u, ε) / λ)]` is the unique global minimizer of
`μ ↦ realDualObj klPhiStar F ρ u λ μ`. -/
theorem example_kld_mu_star {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ε ↦ Real.exp (surplusKernel u ε / lam)) F) :
    let muStar : ℝ := lam * Real.log (∫ ε, Real.exp (surplusKernel u ε / lam) ∂F)
    IsMinOn (fun m : ℝ ↦ realDualObj klPhiStar F ρ u lam m) Set.univ muStar ∧
      ∀ m : ℝ, realDualObj klPhiStar F ρ u lam m = realDualObj klPhiStar F ρ u lam muStar →
        m = muStar := by
  intro muStar
  set Z : ℝ := ∫ ε, Real.exp (surplusKernel u ε / lam) ∂F
  have hZ_pos : 0 < Z := integral_exp_surplus_pos hF u hint
  have hexp_mu : Real.exp (muStar / lam) = Z := by
    dsimp [muStar]; rw [mul_div_cancel_left₀ _ hlam.ne', Real.exp_log hZ_pos]
  have hdiff_eq : ∀ m : ℝ,
      realDualObj klPhiStar F ρ u lam m - realDualObj klPhiStar F ρ u lam muStar =
        lam * (Real.exp ((muStar - m) / lam) - 1 - (muStar - m) / lam) := by
    intro m
    rw [realDualObj_klPhiStar_eq hF ρ u lam m hint, realDualObj_klPhiStar_eq hF ρ u lam muStar hint,
      show Real.exp (-m / lam) * Z = Real.exp ((muStar - m) / lam) by
        rw [← hexp_mu, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-muStar / lam) * Z = 1 by
        rw [← hexp_mu, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]]
    field_simp [hlam.ne']; ring
  refine ⟨fun m _ ↦ ?_, fun m hm ↦ ?_⟩
  · have hexp_ge := Real.add_one_le_exp ((muStar - m) / lam)
    have hge : 0 ≤ realDualObj klPhiStar F ρ u lam m - realDualObj klPhiStar F ρ u lam muStar := by
      rw [hdiff_eq m]; exact mul_nonneg hlam.le (by linarith)
    change realDualObj klPhiStar F ρ u lam muStar ≤ realDualObj klPhiStar F ρ u lam m; linarith
  · have hzero : lam * (Real.exp ((muStar - m) / lam) - 1 - (muStar - m) / lam) = 0 := by
      rw [← hdiff_eq m, hm, sub_self]
    have harg0 : (muStar - m) / lam = 0 := by
      have h1 : Real.exp ((muStar - m) / lam) = (muStar - m) / lam + 1 := by
        rcases mul_eq_zero.mp hzero with hlam0 | h0; exacts [absurd hlam0 hlam.ne', by linarith]
      by_contra hne; linarith [Real.add_one_lt_exp hne]
    linarith [(div_eq_zero_iff.mp harg0).resolve_right hlam.ne']

/-- **Example 1 (`\label{KL_RSCM_1}`, reduced dual objective)**: plugging `μ^\star` into the
Kullback–Leibler dual objective gives `λ ρ + λ log E_F[exp(H(u, ε) / λ)]`. -/
theorem example_kld_reduced_dual {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ε ↦ Real.exp (surplusKernel u ε / lam)) F) :
    let muStar : ℝ := lam * Real.log (∫ ε, Real.exp (surplusKernel u ε / lam) ∂F)
    realDualObj klPhiStar F ρ u lam muStar =
      lam * ρ + lam * Real.log (∫ ε, Real.exp (surplusKernel u ε / lam) ∂F) := by
  intro muStar
  set Z : ℝ := ∫ ε, Real.exp (surplusKernel u ε / lam) ∂F
  have hZ_pos : 0 < Z := integral_exp_surplus_pos hF u hint
  rw [realDualObj_klPhiStar_eq hF ρ u lam muStar hint,
    show Real.exp (-muStar / lam) * Z = 1 by
      dsimp [muStar]; rw [neg_div, mul_div_cancel_left₀ _ hlam.ne', Real.exp_neg,
        Real.exp_log hZ_pos, inv_mul_cancel₀ hZ_pos.ne'],
    sub_self, mul_zero, add_zero]

/-- **Example 1 (`\label{eq:kld.dens}`, robust KL likelihood ratio)**: at `(λ^\star, μ^\star)`,
`robustDensity klPhiStar u λ^\star μ^\star ε` equals
`exp(H(u, ε) / λ^\star) / E_F[exp(H(u, ε) / λ^\star)]`. -/
theorem example_kld_robustDensity {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (u : EuclideanSpace ℝ (Fin (J + 1))) {lamStar : ℝ} (hlam : 0 < lamStar)
    (hint : Integrable (fun ε ↦ Real.exp (surplusKernel u ε / lamStar)) F)
    (ε : EuclideanSpace ℝ (Fin (J + 1))) :
    let muStar : ℝ := lamStar * Real.log (∫ ε', Real.exp (surplusKernel u ε' / lamStar) ∂F)
    robustDensity klPhiStar u lamStar muStar ε =
      Real.exp (surplusKernel u ε / lamStar) /
        ∫ ε', Real.exp (surplusKernel u ε' / lamStar) ∂F := by
  intro muStar
  set Z : ℝ := ∫ ε', Real.exp (surplusKernel u ε' / lamStar) ∂F
  have hZ_pos : 0 < Z := integral_exp_surplus_pos hF u hint
  rw [robustDensity_apply, deriv_klPhiStar_eq, sub_div, Real.exp_sub]
  congr 1; dsimp [muStar]; rw [mul_div_cancel_left₀ _ hlam.ne', Real.exp_log hZ_pos]

end KLDivergenceExample

/-! ### Section 5: Robust Williams–Daly–Zachary Theorem (Theorem 1) -/

section RobustWDZTheorem

private def eqCoordSubmodule (J : ℕ) (j k : Fin (J + 1)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (J + 1))) where
  carrier := { ε | ε j = ε k }
  zero_mem' := rfl
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]

private def allTiesSet {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    Set (EuclideanSpace ℝ (Fin (J + 1))) :=
  ⋃ (j : Fin (J + 1)) (k : Fin (J + 1)) (_ : j ≠ k), { ε | u j + ε j = u k + ε k }

private lemma ae_notMem_allTiesSet {J : ℕ}
    {G : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hG : G ≪ volume)
    (u : EuclideanSpace ℝ (Fin (J + 1))) : ∀ᵐ ε ∂G, ε ∉ allTiesSet u := by
  classical
  have hnull : G (allTiesSet u) = 0 := by
    simp only [allTiesSet, measure_iUnion_null_iff]; intro j k hjk; refine hG ?_
    have hne_top : eqCoordSubmodule J j k ≠ ⊤ := fun htop ↦ by
      have hmem : WithLp.toLp 2 (Pi.single j (1 : ℝ)) ∈ eqCoordSubmodule J j k := by
        rw [htop]; trivial
      have hmem' : (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin (J + 1))) j =
          (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin (J + 1))) k := hmem
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm] at hmem'; exact one_ne_zero hmem'
    let ε₀ : EuclideanSpace ℝ (Fin (J + 1)) := WithLp.toLp 2 (Pi.single j (u k - u j))
    have hpre : { ε : EuclideanSpace ℝ (Fin (J + 1)) | u j + ε j = u k + ε k } =
        (fun ε ↦ (-ε₀) + ε) ⁻¹'
          (eqCoordSubmodule J j k : Set (EuclideanSpace ℝ (Fin (J + 1)))) := by
      ext ε; change u j + ε j = u k + ε k ↔ ((-ε₀) + ε) j = ((-ε₀) + ε) k
      simp only [PiLp.add_apply, PiLp.neg_apply, ε₀, Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, measure_preimage_add volume (-ε₀), Measure.addHaar_submodule volume _ hne_top]
  rw [ae_iff]; convert hnull using 2; ext ε; simp

private lemma isOpen_strictChoiceEvent' {J : ℕ}
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) : IsOpen (strictChoiceEvent u j) := by
  classical
  rw [show strictChoiceEvent u j = ⋂ k ∈ (Finset.univ.erase j : Finset (Fin (J + 1))),
      { ε | u k + ε k < u j + ε j } from by
    ext ε; simp [mem_strictChoiceEvent_iff, Finset.mem_erase]]
  exact isOpen_biInter_finset fun k _ ↦ isOpen_lt
    (continuous_const.add (PiLp.continuous_apply 2 _ k))
    (continuous_const.add (PiLp.continuous_apply 2 _ j))

private lemma isOpen_strictChoiceEvent_left {J : ℕ}
    (ε : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    IsOpen { z : EuclideanSpace ℝ (Fin (J + 1)) | ε ∈ strictChoiceEvent z j } := by
  classical
  rw [show { z : EuclideanSpace ℝ (Fin (J + 1)) | ε ∈ strictChoiceEvent z j } =
      ⋂ k ∈ (Finset.univ.erase j : Finset (Fin (J + 1))),
        { z | z k + ε k < z j + ε j } from by
    ext z; simp [mem_strictChoiceEvent_iff, Finset.mem_erase]]
  exact isOpen_biInter_finset fun k _ ↦ isOpen_lt
    ((PiLp.continuous_apply 2 _ k).add continuous_const)
    ((PiLp.continuous_apply 2 _ j).add continuous_const)

private lemma strictChoiceEvent_pairwiseDisjoint' {J : ℕ} (u : EuclideanSpace ℝ (Fin (J + 1))) :
    ((Finset.univ : Finset (Fin (J + 1))) : Set (Fin (J + 1))).PairwiseDisjoint
      (strictChoiceEvent u) :=
  fun j _ k _ hjk ↦ Set.disjoint_left.mpr fun ε hj hk ↦ by
    rw [mem_strictChoiceEvent_iff] at hj hk; linarith [hj k hjk.symm, hk j hjk]

private lemma exists_unique_strictChoiceEvent_of_notMem_allTies {J : ℕ}
    {u ε : EuclideanSpace ℝ (Fin (J + 1))} (hε : ε ∉ allTiesSet u) :
    ∃ j : Fin (J + 1), ε ∈ strictChoiceEvent u j ∧
      ∀ k : Fin (J + 1), k ≠ j → ε ∉ strictChoiceEvent u k := by
  obtain ⟨j, hj_eq⟩ := exists_eq_surplusKernel u ε
  have hj : ε ∈ strictChoiceEvent u j := mem_strictChoiceEvent_iff.mpr fun k hkj ↦
    lt_of_le_of_ne (hj_eq ▸ le_surplusKernel u ε k) fun heq ↦
      hε (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hkj, heq⟩⟩⟩)
  exact ⟨j, hj, fun k hkj hk ↦ Set.disjoint_left.mp (strictChoiceEvent_pairwiseDisjoint' u
    (Finset.mem_coe.mpr (Finset.mem_univ j)) (Finset.mem_coe.mpr (Finset.mem_univ k)) hkj.symm)
    hj hk⟩

private lemma choiceProb_eq_real_strictChoiceEvent_of_ac {J : ℕ}
    {G : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hG : G ≪ volume)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (j : Fin (J + 1)) :
    choiceProb G u j = G.real (strictChoiceEvent u j) := by
  have hnull : G (allTiesSet u) = 0 := by
    have h1 := ae_notMem_allTiesSet hG u; rw [ae_iff] at h1; convert h1 using 2; ext ε; simp
  have hce : G (choiceEvent u j) = G (strictChoiceEvent u j) := by
    refine le_antisymm ?_ (measure_mono (strictChoiceEvent_subset_choiceEvent u j))
    calc G (choiceEvent u j)
        ≤ G (strictChoiceEvent u j ∪ allTiesSet u) := measure_mono fun ε hε ↦ by
          by_cases htie : ε ∈ allTiesSet u
          · exact Or.inr htie
          · refine Or.inl (mem_strictChoiceEvent_iff.mpr fun k hkj ↦ ?_)
            rw [mem_choiceEvent_iff] at hε
            exact lt_of_le_of_ne (hε ▸ le_surplusKernel u ε k) fun heq ↦
              htie (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hkj, heq⟩⟩⟩)
      _ ≤ G (strictChoiceEvent u j) + G (allTiesSet u) := measure_union_le _ _
      _ = G (strictChoiceEvent u j) := by rw [hnull, add_zero]
  simp only [choiceProb_apply, Measure.real, hce]

/-- Differentiability of `z ↦ realDualObj φStar F ρ z lamStar muStar` at `u`, with gradient equal to
`choiceProbVec (robustLaw φStar F u lamStar muStar) u`. -/
theorem hasGradientAt_realDualObj_u {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    {lam₀ lamStar muStar : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lamStar)
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin (J + 1)) ↦
        realDualObj φStar F ρ z lamStar muStar)
      (choiceProbVec (robustLaw φStar F u lamStar muStar) u) u := by
  classical
  have : IsProbabilityMeasure F := hF.isProb
  have hlam_pos : 0 < lamStar := lt_of_le_of_lt hlam₀ hlam
  let f : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun z ε ↦ φStar ((surplusKernel z ε - muStar) / lamStar)
  let Lproj : Fin (J + 1) → (EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin (J + 1) ↦ ℝ) j
  let w : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ lamStar⁻¹ * robustDensity φStar u lamStar muStar ε
  let f' : EuclideanSpace ℝ (Fin (J + 1)) → (EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] ℝ) :=
    fun ε ↦ ∑ j : Fin (J + 1), ((strictChoiceEvent u j).indicator w ε) • Lproj j
  have hw_int : Integrable w F :=
    (integrable_deriv_dualPhi hF hdual u hlam₀ hlam muStar hint).const_mul lamStar⁻¹
  have hf'_int : Integrable f' F := integrable_finsetSum Finset.univ fun j _ ↦
    (hw_int.indicator (isOpen_strictChoiceEvent' u j).measurableSet).smul_const (Lproj j)
  have h_lipsch : ∀ᵐ ε ∂F, ∀ z ∈ Metric.ball u 1,
      ‖f z ε - f u ε‖ ≤ (lamStar⁻¹ * deriv φStar ((surplusKernel u ε - (muStar - 1)) / lamStar)) *
        ‖z - u‖ := by
    refine Filter.Eventually.of_forall fun ε z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    let sz := (surplusKernel z ε - muStar) / lamStar
    let su := (surplusKernel u ε - muStar) / lamStar
    let s_hi := (surplusKernel u ε - (muStar - 1)) / lamStar
    have h1 := (abs_le.mp (abs_surplusKernel_sub_le z u ε)).2
    have hder_z : deriv φStar sz ≤ deriv φStar s_hi :=
      monotone_deriv_of_convexOn hdual.strictConvex.convexOn hdual.differentiable
        (div_le_div_of_nonneg_right (by linarith) hlam_pos.le)
    have hder_u : deriv φStar su ≤ deriv φStar s_hi :=
      monotone_deriv_of_convexOn hdual.strictConvex.convexOn hdual.differentiable
        (div_le_div_of_nonneg_right (by linarith) hlam_pos.le)
    have hs_diff : |sz - su| ≤ lamStar⁻¹ * ‖z - u‖ := by
      dsimp [sz, su]; rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hlam_pos,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (abs_surplusKernel_sub_le z u ε) (inv_nonneg.mpr hlam_pos.le)
    have hphi_diff : |φStar sz - φStar su| ≤ deriv φStar s_hi * |sz - su| := by
      have htan1 := tangent_le_of_convexOn hdual.strictConvex.convexOn hdual.differentiable sz su
      have htan2 := tangent_le_of_convexOn hdual.strictConvex.convexOn hdual.differentiable su sz
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have hle := (mul_le_mul_of_nonneg_left
          ((le_abs_self (su - sz)).trans_eq (abs_sub_comm su sz))
          (hdual.deriv_nonneg _)).trans (mul_le_mul_of_nonneg_right hder_u (abs_nonneg _))
        nlinarith
      · have hle := (mul_le_mul_of_nonneg_left (le_abs_self (sz - su)) (hdual.deriv_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hder_z (abs_nonneg _))
        nlinarith
    change |φStar sz - φStar su| ≤ (lamStar⁻¹ * deriv φStar s_hi) * ‖z - u‖
    calc |φStar sz - φStar su| ≤ deriv φStar s_hi * |sz - su| := hphi_diff
      _ ≤ deriv φStar s_hi * (lamStar⁻¹ * ‖z - u‖) :=
        mul_le_mul_of_nonneg_left hs_diff (hdual.deriv_nonneg _)
      _ = (lamStar⁻¹ * deriv φStar s_hi) * ‖z - u‖ := by ring
  have h_diff : ∀ᵐ ε ∂F, HasFDerivAt (f · ε) (f' ε) u := by
    filter_upwards [ae_notMem_allTiesSet hF.ac_volume u] with ε hε
    obtain ⟨j, hj, huniq⟩ := exists_unique_strictChoiceEvent_of_notMem_allTies hε
    have hj_eq : u j + ε j = surplusKernel u ε :=
      mem_choiceEvent_iff.mp (strictChoiceEvent_subset_choiceEvent u j hj)
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (J + 1)) ↦
        (z j + ε j - muStar) / lamStar) (lamStar⁻¹ • Lproj j) u := by
      simpa [div_eq_inv_mul] using
        (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin (J + 1) ↦ ℝ) 2 u j).add_const
          (ε j)).sub_const muStar).const_mul lamStar⁻¹
    have hcomp := (hdual.differentiable.differentiableAt.hasDerivAt).comp_hasFDerivAt u hlin
    have hev_eq : ∀ᶠ z in 𝓝 u, f z ε = φStar ((z j + ε j - muStar) / lamStar) := by
      filter_upwards [(isOpen_strictChoiceEvent_left ε j).mem_nhds hj] with z hz
      simp [f, (mem_choiceEvent_iff.mp (strictChoiceEvent_subset_choiceEvent z j hz)).symm]
    rw [show f' ε = deriv φStar ((u j + ε j - muStar) / lamStar) • (lamStar⁻¹ • Lproj j) by
      dsimp [f']; rw [Finset.sum_eq_single j]
      · simp [Set.indicator_of_mem hj, w, robustDensity_apply, hj_eq, smul_smul, mul_comm]
      · intro k _ hkj; simp [Set.indicator_of_notMem (huniq k hkj)]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot]
    exact hcomp.congr_of_eventuallyEq hev_eq
  have hint_fderiv :=
    (hasFDerivAt_integral_of_dominated_loc_of_lip' (Metric.ball_mem_nhds u zero_lt_one)
      (fun z _ ↦ (hdual.differentiable.continuous.comp
        (((continuous_surplusKernel_right z).sub continuous_const).div_const
          lamStar)).measurable.aestronglyMeasurable)
      (hint lamStar muStar hlam) hf'_int.aestronglyMeasurable h_lipsch
      ((integrable_deriv_dualPhi hF hdual u hlam₀ hlam (muStar - 1) hint).const_mul lamStar⁻¹)
      h_diff).2
  have hfull : HasFDerivAt (fun z ↦ realDualObj φStar F ρ z lamStar muStar)
      (lamStar • ∫ ε, f' ε ∂F) u := by
    simpa [realDualObj_def, f] using
      (hint_fderiv.const_mul lamStar).const_add (lamStar * ρ + muStar)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  let GStar := robustLaw φStar F u lamStar muStar
  have hprob_eq : ∀ j : Fin (J + 1),
      choiceProb GStar u j =
        ∫ ε in strictChoiceEvent u j, robustDensity φStar u lamStar muStar ε ∂F := fun j ↦ by
    dsimp [GStar]; rw [robustLaw_def, choiceProb_eq_real_strictChoiceEvent_of_ac
      ((withDensity_absolutelyContinuous F _).trans hF.ac_volume) u j, Measure.real,
      withDensity_apply _ (isOpen_strictChoiceEvent' u j).measurableSet]
    simp only [robustDensity_def]
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_deriv_dualPhi hF hdual u hlam₀ hlam muStar hint).integrableOn)
        (Filter.Eventually.of_forall fun ε ↦ hdual.deriv_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg (isOpen_strictChoiceEvent' u j).measurableSet
        fun ε _ ↦ hdual.deriv_nonneg _)]
  rw [toDual_apply_apply, PiLp.inner_apply, smul_apply, smul_eq_mul]
  dsimp [f']; rw [integral_finsetSum Finset.univ (fun j _ ↦
    (hw_int.indicator (isOpen_strictChoiceEvent' u j).measurableSet).smul_const (Lproj j)),
    sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_const, smul_apply, smul_eq_mul,
    integral_indicator (isOpen_strictChoiceEvent' u j).measurableSet]
  dsimp [w, Lproj]; rw [integral_const_mul, ← hprob_eq j]
  simp only [conj_trivial, choiceProbVec_apply]; field_simp [hlam_pos.ne']; ring

private lemma hasGradientAt_rumSurplus_of_ac_volume {J : ℕ}
    {G : Measure (EuclideanSpace ℝ (Fin (J + 1)))}
    (_hG_prob : IsProbabilityMeasure G) (hG_ac : G ≪ volume)
    (hG0 : Integrable (surplusKernel 0) G) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    HasGradientAt (rumSurplus G) (choiceProbVec G u) u := by
  classical
  have hcont_prob : ∀ j : Fin (J + 1),
      Continuous (fun z : EuclideanSpace ℝ (Fin (J + 1)) ↦ choiceProb G z j) := fun j ↦ by
    rw [continuous_iff_seqContinuous]; intro zseq z₀ hz
    simp_rw [show ∀ z, choiceProb G z j =
        ∫ ε, (strictChoiceEvent z j).indicator (fun _ ↦ (1 : ℝ)) ε ∂G from fun z ↦ by
      rw [choiceProb_eq_real_strictChoiceEvent_of_ac hG_ac z j,
        integral_indicator_const (1 : ℝ) (isOpen_strictChoiceEvent' z j).measurableSet]; simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator
        (isOpen_strictChoiceEvent' (zseq n) j).measurableSet).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun _ ↦ Filter.Eventually.of_forall fun ε ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)) ?_
    filter_upwards [ae_notMem_allTiesSet hG_ac z₀] with ε hε
    by_cases hmem : ε ∈ strictChoiceEvent z₀ j
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz.eventually ((isOpen_strictChoiceEvent_left ε j).mem_nhds hmem)] with n hn
      simp [Set.indicator_of_mem hn, Set.indicator_of_mem hmem]
    · rw [mem_strictChoiceEvent_iff] at hmem; push Not at hmem; obtain ⟨k, hkj, hnotlt⟩ := hmem
      have hlt0 : z₀ j + ε j < z₀ k + ε k := lt_of_le_of_ne hnotlt fun heq ↦
        hε (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkj.symm, heq⟩⟩⟩)
      have hopen : IsOpen { z : EuclideanSpace ℝ (Fin (J + 1)) | z j + ε j < z k + ε k } :=
        isOpen_lt ((PiLp.continuous_apply 2 _ j).add continuous_const)
          ((PiLp.continuous_apply 2 _ k).add continuous_const)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz.eventually (hopen.mem_nhds hlt0)] with n hn
      simp [Set.indicator_of_notMem (fun hmemn ↦
          not_lt.mpr hn.le ((mem_strictChoiceEvent_iff.mp hmemn) k hkj)),
        Set.indicator_of_notMem (fun h0 ↦
          not_lt.mpr hlt0.le ((mem_strictChoiceEvent_iff.mp h0) k hkj))]
  have hcont_vec : Continuous (choiceProbVec G) := by
    rw [show choiceProbVec G = fun z ↦ (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm
        (choiceProb G z) from funext fun z ↦ choiceProbVec_def G z]
    exact (PiLp.homeomorph 2 (fun _ : Fin (J + 1) ↦ ℝ)).symm.continuous.comp
      (continuous_pi hcont_prob)
  have hsub : ∀ z : EuclideanSpace ℝ (Fin (J + 1)),
      choiceProbVec G z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (J + 1))))
        (fun w ↦ (rumSurplus G w : EReal)) z := by
    intro z; rw [TauCeti.mem_subdifferential_coe_iff]; intro z'
    rw [show innerₗ (EuclideanSpace ℝ (Fin (J + 1))) (z' - z) (choiceProbVec G z) =
        ∑ j : Fin (J + 1), (z' j - z j) * choiceProb G z j from by
      simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        PiLp.sub_apply, choiceProbVec_apply]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    simp_rw [show ∀ j : Fin (J + 1), (z' j - z j) * choiceProb G z j =
        ∫ ε, (strictChoiceEvent z j).indicator (fun _ ↦ z' j - z j) ε ∂G from fun j ↦ by
      rw [choiceProb_eq_real_strictChoiceEvent_of_ac hG_ac z j,
        integral_indicator_const _ (isOpen_strictChoiceEvent' z j).measurableSet,
        smul_eq_mul, mul_comm]]
    have hint_ind : ∀ j : Fin (J + 1),
        Integrable (fun ε ↦ (strictChoiceEvent z j).indicator (fun _ ↦ z' j - z j) ε) G :=
      fun j ↦ (integrable_const (z' j - z j)).indicator
        (isOpen_strictChoiceEvent' z j).measurableSet
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_ind j), rumSurplus_apply, rumSurplus_apply,
      ← integral_add ((integrable_surplusKernel_iff_zero G z).2 hG0)
        (integrable_finsetSum Finset.univ fun j _ ↦ hint_ind j)]
    refine integral_mono_ae (((integrable_surplusKernel_iff_zero G z).2 hG0).add
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_ind j))
      ((integrable_surplusKernel_iff_zero G z').2 hG0) ?_
    filter_upwards [ae_notMem_allTiesSet hG_ac z] with ε hε
    obtain ⟨j, hj, huniq⟩ := exists_unique_strictChoiceEvent_of_notMem_allTies hε
    have hj_eq : z j + ε j = surplusKernel z ε :=
      mem_choiceEvent_iff.mp (strictChoiceEvent_subset_choiceEvent z j hj)
    have hsum_eq : ∑ k : Fin (J + 1),
        (strictChoiceEvent z k).indicator (fun _ ↦ z' k - z k) ε = z' j - z j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ Set.indicator_of_notMem (huniq k hkj) _)
        (fun hnotmem ↦ False.elim (hnotmem (Finset.mem_univ j)))]
      exact Set.indicator_of_mem hj _
    change surplusKernel z ε + ∑ k : Fin (J + 1),
      (strictChoiceEvent z k).indicator (fun _ ↦ z' k - z k) ε ≤ surplusKernel z' ε
    rw [hsum_eq, ← hj_eq]
    exact (show z j + ε j + (z' j - z j) = z' j + ε j by ring).trans_le (le_surplusKernel z' ε j)
  have hgrad := TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient
    (f := fun w ↦ (rumSurplus G w : EReal)) (x := u) hcont_vec.continuousAt
    (Filter.Eventually.of_forall hsub)
  rwa [show (fun w ↦ ((rumSurplus G w : EReal)).toReal) = rumSurplus G from
    funext fun w ↦ EReal.toReal_coe (rumSurplus G w)] at hgrad

private lemma hasFDerivAt_of_squeeze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f f₂ : E → ℝ} {f' : E →L[ℝ] ℝ} {u : E}
    (hsqueeze : ∀ᶠ z in 𝓝 u, f₁ z ≤ f z ∧ f z ≤ f₂ z)
    (heq₁ : f₁ u = f u) (heq₂ : f₂ u = f u)
    (hd₁ : HasFDerivAt f₁ f' u) (hd₂ : HasFDerivAt f₂ f' u) : HasFDerivAt f f' u := by
  rw [hasFDerivAt_iff_tendsto] at hd₁ hd₂ ⊢
  have h0 := hd₁.max hd₂; rw [max_self] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Filter.Eventually.of_forall fun z ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _)) ?_
  filter_upwards [hsqueeze] with z ⟨hlo, hhi⟩
  rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have h1 := abs_le.mp (show |f₁ z - f₁ u - f' (z - u)| ≤
      max |f₁ z - f₁ u - f' (z - u)| |f₂ z - f₂ u - f' (z - u)| from le_max_left _ _)
  have h2 := abs_le.mp (show |f₂ z - f₂ u - f' (z - u)| ≤
      max |f₁ z - f₁ u - f' (z - u)| |f₂ z - f₂ u - f' (z - u)| from le_max_right _ _)
  rw [heq₁, heq₂] at h1 h2 ⊢; exact ⟨by linarith [h1.1], by linarith [h2.2]⟩

/-- **Theorem 1(i) (`\label{Robust_WDZ}`)**: under Assumptions 1 and 2 and interior dual
attainment `(lamStar, muStar)`, the distributionally robust social surplus equals the expected
maximum utility under the optimal robust law `G^\star = robustLaw φStar F u lamStar muStar`. -/
theorem robust_wdz_surplus {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ lamStar muStar : ℝ} (hρ : 0 ≤ ρ)
    (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lamStar) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F)
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } (lamStar, muStar))
    (hattain : droSurplus φ F ρ u = (realDualObj φStar F ρ u lamStar muStar : EReal)) :
    droSurplus φ F ρ u = (rumSurplus (robustLaw φStar F u lamStar muStar) u : EReal) := by
  rw [hattain, (lemma_optimal_mu hφ hF hdual hρ u hlam₀ hlam hint hmin).2.2.2.2.2.2.2]

/-- **Theorem 1(ii) (`\label{Robust_WDZ}`, Robust Williams–Daly–Zachary Theorem)**: under
Assumptions 1 and 2 and interior dual attainment `(lamStar, muStar)` at `u`, the real-valued
DRO social surplus `z ↦ (droSurplus φ F ρ z).toReal` is differentiable at `u` with gradient
equal to the robust choice probability vector `choiceProbVec G^\star u`. -/
theorem hasGradientAt_droSurplus_toReal {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ lamStar muStar : ℝ} (hρ : 0 ≤ ρ)
    (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lamStar) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F)
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } (lamStar, muStar))
    (hattain : droSurplus φ F ρ u = (realDualObj φStar F ρ u lamStar muStar : EReal)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin (J + 1)) ↦ (droSurplus φ F ρ z).toReal)
      (choiceProbVec (robustLaw φStar F u lamStar muStar) u) u := by
  have : IsProbabilityMeasure F := hF.isProb
  let GStar := robustLaw φStar F u lamStar muStar
  have hlam_pos : 0 < lamStar := lt_of_le_of_lt hlam₀ hlam
  rcases lemma_optimal_mu hφ hF hdual hρ u hlam₀ hlam hint hmin with
    ⟨_, _, hG_prob, hG_ac, _, hG_mem, hG0, hval_eq⟩
  have hlo_grad := hasGradientAt_rumSurplus_of_ac_volume hG_prob (hG_ac.trans hF.ac_volume) hG0 u
  have hhi_grad := hasGradientAt_realDualObj_u (muStar := muStar) hF hdual ρ u hlam₀ hlam hint
  have hlo_u : rumSurplus GStar u = (droSurplus φ F ρ u).toReal := by
    rw [robust_wdz_surplus hφ hF hdual hρ hlam₀ hlam u hint hmin hattain, EReal.toReal_coe]
  have hhi_u : realDualObj φStar F ρ u lamStar muStar = (droSurplus φ F ρ u).toReal := by
    rw [hval_eq, hlo_u]
  have hsqueeze : ∀ᶠ z in 𝓝 u,
      rumSurplus GStar z ≤ (droSurplus φ F ρ z).toReal ∧
        (droSurplus φ F ρ z).toReal ≤ realDualObj φStar F ρ z lamStar muStar := by
    filter_upwards [Metric.ball_mem_nhds u zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hint_z : Integrable (fun ε ↦ φStar ((surplusKernel z ε - muStar) / lamStar)) F := by
      have hmono : Monotone φStar := fun a b hab ↦ by
        have := tangent_le_of_convexOn hdual.strictConvex.convexOn hdual.differentiable a b
        nlinarith [hdual.deriv_nonneg a]
      refine ((hint lamStar (muStar + 1) hlam).abs.add (hint lamStar (muStar - 1) hlam).abs).mono'
        (hdual.differentiable.continuous.comp
          (((continuous_surplusKernel_right z).sub continuous_const).div_const
            lamStar)).measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ε ↦ ?_)
      have hdiff := abs_le.mp (abs_surplusKernel_sub_le z u ε)
      have h1 : φStar ((surplusKernel u ε - (muStar + 1)) / lamStar) ≤
          φStar ((surplusKernel z ε - muStar) / lamStar) :=
        hmono (div_le_div_of_nonneg_right (by linarith [hdiff.1]) hlam_pos.le)
      have h2 : φStar ((surplusKernel z ε - muStar) / lamStar) ≤
          φStar ((surplusKernel u ε - (muStar - 1)) / lamStar) :=
        hmono (div_le_div_of_nonneg_right (by linarith [hdiff.2]) hlam_pos.le)
      dsimp; rw [abs_le]
      exact ⟨by linarith [h1, neg_abs_le (φStar ((surplusKernel u ε - (muStar + 1)) / lamStar)),
          abs_nonneg (φStar ((surplusKernel u ε - (muStar - 1)) / lamStar))],
        by linarith [h2, le_abs_self (φStar ((surplusKernel u ε - (muStar - 1)) / lamStar)),
          abs_nonneg (φStar ((surplusKernel u ε - (muStar + 1)) / lamStar))]⟩
    have hdro_ge : ((rumSurplus GStar z : ℝ) : EReal) ≤ droSurplus φ F ρ z := by
      rw [rumSurplus_apply, droSurplus_def]
      exact le_biSup (fun M : Measure (EuclideanSpace ℝ (Fin (J + 1))) ↦
        ((∫ ε, surplusKernel z ε ∂M : ℝ) : EReal)) ⟨hG_mem, hG0⟩
    have hdro_le : droSurplus φ F ρ z ≤ (realDualObj φStar F ρ z lamStar muStar : EReal) :=
      (droSurplus_le_dualObj hφ hF hρ z hlam_pos.le muStar).trans_eq
        (dualObj_eq_coe_realDualObj hφ hF hdual.conj_eq ρ z hlam_pos muStar hint_z)
    have hdro_bot : droSurplus φ F ρ z ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hdro_ge)
    have hdro_top : droSurplus φ F ρ z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hdro_le
    exact ⟨by rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hdro_top hdro_bot]; exact hdro_ge,
      by rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hdro_top hdro_bot]; exact hdro_le⟩
  rw [hasGradientAt_iff_hasFDerivAt] at hlo_grad hhi_grad ⊢
  exact hasFDerivAt_of_squeeze hsqueeze hlo_u hhi_u hlo_grad hhi_grad

/-- Gradient identity `∇(z ↦ (W^{DRO}(z)).toReal)(u) = p^\star(u)` (`\label{Robust_WDZ}`). -/
theorem gradient_droSurplus_toReal_eq_choiceProbVec {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ lamStar muStar : ℝ} (hρ : 0 ≤ ρ)
    (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lamStar) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F)
    (hmin : IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } (lamStar, muStar))
    (hattain : droSurplus φ F ρ u = (realDualObj φStar F ρ u lamStar muStar : EReal)) :
    gradient (fun z : EuclideanSpace ℝ (Fin (J + 1)) ↦ (droSurplus φ F ρ z).toReal) u =
      choiceProbVec (robustLaw φStar F u lamStar muStar) u :=
  (hasGradientAt_droSurplus_toReal hφ hF hdual hρ hlam₀ hlam u hint hmin hattain).gradient

end RobustWDZTheorem

end Papers.arxiv_2303_05888

end

end
