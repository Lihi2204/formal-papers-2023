module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Vexler, Alan D. Hutson, "A
   Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
   Applications", arXiv:2303.07986, https://arxiv.org/abs/2303.07986. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07986.SufficiencyPower
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Ancillary-Statistic Examples and Variance-Reduced Gaussian Testing

Formalizes Section 2.1 and the two- and three-sample heteroscedastic normal examples of Section
3.1 of Albert Vexler and Alan D. Hutson, *"A Characterization of
Most(More) Powerful Test Statistics with Simple Nonparametric Applications"*, `arXiv:2303.07986`,
verified under standard Lean axioms:

## Main declarations

- **Section 2.1**: `Papers.arxiv_2303_07986.twoStdGaussianMeasure`,
  `Papers.arxiv_2303_07986.twoSampleMean`, `Papers.arxiv_2303_07986.weightedTwoMean`,
  `Papers.arxiv_2303_07986.bivariateGaussianDensity`,
  `Papers.arxiv_2303_07986.isMostPowerfulStat_twoSampleMean`,
  `Papers.arxiv_2303_07986.map_weightedTwoMean_pair_eq_withDensity`,
  `Papers.arxiv_2303_07986.bivariateGaussianDensity_twoSampleMean_ratio`,
  `Papers.arxiv_2303_07986.bivariateGaussianDensity_weightedTwoMean_ratio_indep_iff`,
  `Papers.arxiv_2303_07986.twoSampleMean_weight_optimality_forall`,
  `Papers.arxiv_2303_07986.twoSampleMean_weight_optimality_of_ne`.
- **Section 3.1**: `Papers.arxiv_2303_07986.heteroTwoNormalMeasure`,
  `Papers.arxiv_2303_07986.heteroTwoOptCoeff`, `Papers.arxiv_2303_07986.twoSampleContrast`,
  `Papers.arxiv_2303_07986.isAncillaryStat_twoSampleContrast`,
  `Papers.arxiv_2303_07986.covariance_twoSampleMean_add_mul_contrast_eq_zero_iff`,
  `Papers.arxiv_2303_07986.variance_twoSampleMean_add_opt_contrast`,
  `Papers.arxiv_2303_07986.heteroTwoNormal_snr_le_opt`,
  `Papers.arxiv_2303_07986.isMorePowerfulStat_twoSampleOpt`,
  `Papers.arxiv_2303_07986.heteroThreeNormalMeasure`,
  `Papers.arxiv_2303_07986.threeSampleOptimalMean`,
  `Papers.arxiv_2303_07986.variance_threeSample_ordering`,
  `Papers.arxiv_2303_07986.isMorePowerfulStat_threeSample_ordering`.

## Source correspondence

- `Paper.tex` lines 202–244 and lines 331–415.

## Formalization Notes

In `Paper.tex` line 390, the running-text inline formula for the three-sample precision-weighted
optimal mean prints summation upper index `2` instead of `3` in the denominator
$\sum_{i=1}^2 (1/\sigma_i^2)$, while the caption of Figure 1(b) (`Paper.tex:406`) prints the
unbiased three-term denominator $1/\sigma_1^2 + 1/\sigma_2^2 + 1/\sigma_3^2$. Both are formalized
and compared in `threeSampleOptimalMean` and `ErrataVerification.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07986

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Gaussian Linear-Combination Moments and Product Coordinates -/

section GaussianHelpers

private lemma memLp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp X p P := by
  have hmap : MemLp (id : ℝ → ℝ) p (P.map X) := by
    rw [hX.map_eq]; exact memLp_id_gaussianReal' p hp
  exact (memLp_map_measure_iff hmap.aestronglyMeasurable hX.aemeasurable).mp hmap

private lemma integral_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ∂P = μ := by
  change ∫ ω, id (X ω) ∂P = μ
  rw [← integral_map hX.aemeasurable aestronglyMeasurable_id, hX.map_eq]
  exact integral_id_gaussianReal

private lemma variance_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    variance X P = v := by
  rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal]

private lemma variance_of_hasLaw_gaussianReal_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    variance X P = σ ^ 2 := by
  rw [variance_of_hasLaw_gaussianReal hX]
  rfl

private lemma covariance_linearComb_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ X₁ : Ω → ℝ} (hind : IndepFun X₀ X₁ P)
    (hX₀ : MemLp X₀ 2 P) (hX₁ : MemLp X₁ 2 P) (a₀ a₁ b₀ b₁ : ℝ) :
    cov[fun ω ↦ a₀ * X₀ ω + a₁ * X₁ ω, fun ω ↦ b₀ * X₀ ω + b₁ * X₁ ω; P] =
      a₀ * b₀ * variance X₀ P + a₁ * b₁ * variance X₁ P := by
  have hcov₀₁ : cov[X₀, X₁; P] = 0 := hind.covariance_eq_zero hX₀ hX₁
  have hcov₁₀ : cov[X₁, X₀; P] = 0 := by rw [covariance_comm, hcov₀₁]
  have ha₀ := hX₀.const_mul a₀
  have ha₁ := hX₁.const_mul a₁
  have hb₀ := hX₀.const_mul b₀
  have hb₁ := hX₁.const_mul b₁
  change cov[(fun ω ↦ a₀ * X₀ ω) + (fun ω ↦ a₁ * X₁ ω),
    (fun ω ↦ b₀ * X₀ ω) + (fun ω ↦ b₁ * X₁ ω); P] = _
  rw [covariance_add_left ha₀ ha₁ (hb₀.add hb₁),
    covariance_add_right ha₀ hb₀ hb₁, covariance_add_right ha₁ hb₀ hb₁,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_self hX₀.aemeasurable, covariance_self hX₁.aemeasurable, hcov₀₁, hcov₁₀]
  ring

private lemma variance_linearComb_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ X₁ : Ω → ℝ} (hind : IndepFun X₀ X₁ P)
    (hX₀ : MemLp X₀ 2 P) (hX₁ : MemLp X₁ 2 P) (a₀ a₁ : ℝ) :
    variance (fun ω ↦ a₀ * X₀ ω + a₁ * X₁ ω) P =
      a₀ ^ 2 * variance X₀ P + a₁ ^ 2 * variance X₁ P := by
  have ha : MemLp (fun ω ↦ a₀ * X₀ ω + a₁ * X₁ ω) 2 P :=
    (hX₀.const_mul a₀).add (hX₁.const_mul a₁)
  rw [← covariance_self ha.aemeasurable,
    covariance_linearComb_two hind hX₀ hX₁ a₀ a₁ a₀ a₁]
  ring

private lemma hasLaw_coord_pi_gaussianReal {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0) (i : Fin n) :
    HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal (μ i) (v i))
      (Measure.pi fun j ↦ gaussianReal (μ j) (v j)) :=
  (measurePreserving_eval (fun j ↦ gaussianReal (μ j) (v j)) i).hasLaw

private lemma indepFun_coord_pi_gaussianReal {n : ℕ} (μ : Fin n → ℝ) (v : Fin n → ℝ≥0)
    {i j : Fin n} (hij : i ≠ j) :
    IndepFun (fun x : Fin n → ℝ ↦ x i) (fun x : Fin n → ℝ ↦ x j)
      (Measure.pi fun k ↦ gaussianReal (μ k) (v k)) :=
  (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).indepFun hij

end GaussianHelpers

/-! ### 2. Section 2.1: One-Sample Test of the Mean -/

section BivariateGaussianExample

/-- Product law of two independent `N(μ, 1)` observations `(X₀, X₁)` on `Fin 2 → ℝ`. -/
@[expose] def twoStdGaussianMeasure (μ : ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal μ 1

private instance instIsProbabilityMeasureTwoStd (μ : ℝ) :
    IsProbabilityMeasure (twoStdGaussianMeasure μ) :=
  Measure.pi.instIsProbabilityMeasure _

lemma twoStdGaussianMeasure_def (μ : ℝ) :
    twoStdGaussianMeasure μ = Measure.pi fun _ : Fin 2 ↦ gaussianReal μ 1 := rfl

/-- Two-observation sample mean `X̄(x) = (x 0 + x 1) / 2`. -/
@[expose] def twoSampleMean (x : Fin 2 → ℝ) : ℝ :=
  (x 0 + x 1) / 2

lemma twoSampleMean_def : twoSampleMean = fun x : Fin 2 → ℝ ↦ (x 0 + x 1) / 2 := rfl

@[simp, grind =]
lemma twoSampleMean_apply (x : Fin 2 → ℝ) : twoSampleMean x = (x 0 + x 1) / 2 := rfl

/-- Weighted linear combination `A_w(x) = w * x 0 + (1 - w) * x 1`. -/
@[expose] def weightedTwoMean (w : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  w * x 0 + (1 - w) * x 1

lemma weightedTwoMean_def (w : ℝ) :
    weightedTwoMean w = fun x : Fin 2 → ℝ ↦ w * x 0 + (1 - w) * x 1 := rfl

@[simp, grind =]
lemma weightedTwoMean_apply (w : ℝ) (x : Fin 2 → ℝ) :
    weightedTwoMean w x = w * x 0 + (1 - w) * x 1 := rfl

/-- Explicit bivariate normal joint density `f(u, v)` with means `(μ₁, μ₂)`, variances
`(v₁, v₂)`, and covariance `c`. -/
@[expose] def bivariateGaussianDensity (μ₁ μ₂ v₁ v₂ c u v : ℝ) : ℝ :=
  (2 * Real.pi * Real.sqrt (v₁ * v₂ - c ^ 2))⁻¹ *
    Real.exp (-((v₂ * (u - μ₁) ^ 2 - 2 * c * (u - μ₁) * (v - μ₂) + v₁ * (v - μ₂) ^ 2) /
      (2 * (v₁ * v₂ - c ^ 2))))

lemma bivariateGaussianDensity_apply (μ₁ μ₂ v₁ v₂ c u v : ℝ) :
    bivariateGaussianDensity μ₁ μ₂ v₁ v₂ c u v =
      (2 * Real.pi * Real.sqrt (v₁ * v₂ - c ^ 2))⁻¹ *
        Real.exp (-((v₂ * (u - μ₁) ^ 2 - 2 * c * (u - μ₁) * (v - μ₂) + v₁ * (v - μ₂) ^ 2) /
          (2 * (v₁ * v₂ - c ^ 2)))) := rfl

private lemma hasLaw_twoStd_coord (μ : ℝ) (i : Fin 2) :
    HasLaw (fun x : Fin 2 → ℝ ↦ x i) (gaussianReal μ 1) (twoStdGaussianMeasure μ) :=
  hasLaw_coord_pi_gaussianReal (fun _ : Fin 2 ↦ μ) (fun _ ↦ 1) i

private lemma indepFun_twoStd_coords (μ : ℝ) :
    IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1)
      (twoStdGaussianMeasure μ) :=
  indepFun_coord_pi_gaussianReal (fun _ : Fin 2 ↦ μ) (fun _ ↦ 1) (by decide : (0 : Fin 2) ≠ 1)

private lemma integral_twoStd_linComb (μ a₀ a₁ : ℝ) :
    ∫ x : Fin 2 → ℝ, (a₀ * x 0 + a₁ * x 1) ∂twoStdGaussianMeasure μ = (a₀ + a₁) * μ := by
  have h0 := hasLaw_twoStd_coord μ 0
  have h1 := hasLaw_twoStd_coord μ 1
  have hint0 := (memLp_of_hasLaw_gaussianReal h0 (by simp : (1 : ℝ≥0∞) ≠ ∞)).integrable le_rfl
  have hint1 := (memLp_of_hasLaw_gaussianReal h1 (by simp : (1 : ℝ≥0∞) ≠ ∞)).integrable le_rfl
  rw [integral_add (hint0.const_mul a₀) (hint1.const_mul a₁),
    integral_const_mul, integral_const_mul,
    integral_of_hasLaw_gaussianReal h0, integral_of_hasLaw_gaussianReal h1]
  ring

private lemma covariance_twoStd_linComb (μ a₀ a₁ b₀ b₁ : ℝ) :
    cov[fun x : Fin 2 → ℝ ↦ a₀ * x 0 + a₁ * x 1, fun x : Fin 2 → ℝ ↦ b₀ * x 0 + b₁ * x 1;
      twoStdGaussianMeasure μ] = a₀ * b₀ + a₁ * b₁ := by
  have h0 := hasLaw_twoStd_coord μ 0
  have h1 := hasLaw_twoStd_coord μ 1
  have hm0 := memLp_of_hasLaw_gaussianReal h0 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm1 := memLp_of_hasLaw_gaussianReal h1 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  rw [covariance_linearComb_two (indepFun_twoStd_coords μ) hm0 hm1,
    variance_of_hasLaw_gaussianReal h0, variance_of_hasLaw_gaussianReal h1]
  norm_num

/-- `E_μ[X̄] = μ` for two i.i.d. `N(μ, 1)` observations. -/
theorem integral_twoSampleMean (μ : ℝ) :
    ∫ x, twoSampleMean x ∂twoStdGaussianMeasure μ = μ := by
  have heq : twoSampleMean = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := by
    ext x; simp [twoSampleMean]; ring
  rw [heq, integral_twoStd_linComb]; ring

/-- `E_μ[w X₀ + (1 - w) X₁] = μ` for two i.i.d. `N(μ, 1)` observations. -/
theorem integral_weightedTwoMean (μ w : ℝ) :
    ∫ x, weightedTwoMean w x ∂twoStdGaussianMeasure μ = μ := by
  change ∫ x : Fin 2 → ℝ, (w * x 0 + (1 - w) * x 1) ∂twoStdGaussianMeasure μ = μ
  rw [integral_twoStd_linComb]; ring

private lemma variance_twoStd_linComb (μ a₀ a₁ : ℝ) :
    variance (fun x : Fin 2 → ℝ ↦ a₀ * x 0 + a₁ * x 1) (twoStdGaussianMeasure μ) =
      a₀ ^ 2 + a₁ ^ 2 := by
  have h0 := hasLaw_twoStd_coord μ 0
  have h1 := hasLaw_twoStd_coord μ 1
  have hm0 := memLp_of_hasLaw_gaussianReal h0 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm1 := memLp_of_hasLaw_gaussianReal h1 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  rw [variance_linearComb_two (indepFun_twoStd_coords μ) hm0 hm1,
    variance_of_hasLaw_gaussianReal h0, variance_of_hasLaw_gaussianReal h1]
  norm_num

/-- `Var_μ(X̄) = 1 / 2` for two i.i.d. `N(μ, 1)` observations. -/
theorem variance_twoSampleMean (μ : ℝ) :
    variance twoSampleMean (twoStdGaussianMeasure μ) = 1 / 2 := by
  have heq : twoSampleMean = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := by
    ext x; simp [twoSampleMean]; ring
  rw [heq, variance_twoStd_linComb]; norm_num

/-- `Var_μ(w X₀ + (1 - w) X₁) = w ^ 2 + (1 - w) ^ 2` for two i.i.d. `N(μ, 1)` observations. -/
theorem variance_weightedTwoMean (μ w : ℝ) :
    variance (weightedTwoMean w) (twoStdGaussianMeasure μ) = w ^ 2 + (1 - w) ^ 2 := by
  change variance (fun x : Fin 2 → ℝ ↦ w * x 0 + (1 - w) * x 1) (twoStdGaussianMeasure μ) = _
  rw [variance_twoStd_linComb]

/-- `cov_μ(X̄, w X₀ + (1 - w) X₁) = 1 / 2` for two i.i.d. `N(μ, 1)` observations. -/
theorem covariance_twoSampleMean_weightedTwoMean (μ w : ℝ) :
    cov[twoSampleMean, weightedTwoMean w; twoStdGaussianMeasure μ] = 1 / 2 := by
  have heq : twoSampleMean = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := by
    ext x; simp [twoSampleMean]; ring
  change cov[twoSampleMean, fun x : Fin 2 → ℝ ↦ w * x 0 + (1 - w) * x 1;
    twoStdGaussianMeasure μ] = _
  rw [heq, covariance_twoStd_linComb]; ring

/-- Positivity of the bivariate Gaussian density whenever `v₁ * v₂ - c ^ 2 > 0`. -/
lemma bivariateGaussianDensity_pos {μ₁ μ₂ v₁ v₂ c : ℝ} (hdet : 0 < v₁ * v₂ - c ^ 2) (u v : ℝ) :
    0 < bivariateGaussianDensity μ₁ μ₂ v₁ v₂ c u v := by
  rw [bivariateGaussianDensity_apply]
  exact mul_pos (inv_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hdet)))
    (Real.exp_pos _)

/-- Optimality of `twoSampleMean` for testing $\mu = 0$ against $\mu = \delta > 0$ under
`twoStdGaussianMeasure`. -/
theorem isMostPowerfulStat_twoSampleMean {δ : ℝ} (hδ : 0 < δ) :
    IsMostPowerfulStat (twoStdGaussianMeasure 0) (twoStdGaussianMeasure δ) twoSampleMean := by
  let P₀ : Measure (Fin 2 → ℝ) := twoStdGaussianMeasure 0
  let P₁ : Measure (Fin 2 → ℝ) := twoStdGaussianMeasure δ
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
  let g : ℝ → ℝ := fun y ↦ Real.exp (δ * y - δ ^ 2 / 2)
  have hg_meas : Measurable g := by unfold g; fun_prop
  have h1d : gaussianReal δ 1 = (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
    have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    rw [gaussianReal_of_var_ne_zero δ hv, gaussianReal_of_var_ne_zero 0 hv,
      ← withDensity_mul volume (measurable_gaussianPDF 0 1) hg_meas.ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all volume fun y ↦ ?_)
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold g
    rw [show -(y - δ) ^ 2 / 2 = -y ^ 2 / 2 + (δ * y - δ ^ 2 / 2) by ring, Real.exp_add]; ring
  let Λ : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (2 * δ * twoSampleMean x - δ ^ 2)
  have hΛ_meas : Measurable Λ := by unfold Λ twoSampleMean; fun_prop
  have hΛ_pos : ∀ x, 0 < Λ x := fun _ ↦ Real.exp_pos _
  have hP₁_dens : P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x)) := by
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    let ge : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
    have hge : Measurable ge := hg_meas.ennreal_ofReal
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ ge p.1 * ge p.2) :=
      (hge.comp measurable_fst).mul (hge.comp measurable_snd)
    have h0 : P₀.map e = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
      (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
    have h1 : P₁.map e = (gaussianReal δ 1).prod (gaussianReal δ 1) :=
      (measurePreserving_finTwoArrow (gaussianReal δ 1)).map_eq
    have hfin : IsFiniteMeasure ((gaussianReal 0 1).withDensity ge) := by
      rw [← h1d]; infer_instance
    have hprod : ((gaussianReal 0 1).withDensity ge).prod ((gaussianReal 0 1).withDensity ge) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
          (fun p : ℝ × ℝ ↦ ge p.1 * ge p.2) := by
      refine Measure.prod_eq fun A B hA hB ↦ ?_
      rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ (hA.prod hB),
        setLIntegral_prod _ hm_prod.aemeasurable.restrict]
      simp_rw [lintegral_const_mul _ hge]
      rw [lintegral_mul_const _ hge]
    have hcomp : (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (Λ x)) =
        (fun p : ℝ × ℝ ↦ ge p.1 * ge p.2) ∘ e := by
      funext x
      simp only [Function.comp_apply, e, Λ, ge, g, twoSampleMean, MeasurableEquiv.finTwoArrow_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; congr 1; ring
    have hmap_eq : P₁.map e = (P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x))).map e := by
      rw [h1, h1d, hprod, ← h0, hcomp, ← Measure.map_withDensity_comp e.measurable hm_prod]
    calc P₁ = (P₁.map e).map e.symm := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      _ = ((P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x))).map e).map e.symm := by rw [hmap_eq]
      _ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x)) := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hmp_Λ : IsMostPowerfulStat P₀ P₁ Λ :=
    isMostPowerfulStat_of_withDensity hP₁_dens hΛ_meas (ae_of_all _ fun x ↦ (hΛ_pos x).le)
  have hc_pos : 0 < 2 * δ := by positivity
  refine ⟨fun C ↦ ?_, fun C ↦ ?_⟩
  · have hpre : twoSampleMean ⁻¹' Ioi C = Λ ⁻¹' Ioi (Real.exp (2 * δ * C - δ ^ 2)) := by
      ext x; simp [Λ, Real.exp_lt_exp, sub_lt_sub_iff_right, mul_lt_mul_iff_right₀ hc_pos]
    rw [hpre]; exact hmp_Λ.1 _
  · have hpre : twoSampleMean ⁻¹' Ici C = Λ ⁻¹' Ici (Real.exp (2 * δ * C - δ ^ 2)) := by
      ext x; simp [Λ, Real.exp_le_exp, mul_le_mul_iff_right₀ hc_pos]
    rw [hpre]; exact hmp_Λ.2 _

/-- Joint pushforward Lebesgue density of `(weightedTwoMean a, weightedTwoMean w)` (`a ≠ w`) under
`twoStdGaussianMeasure μ`. -/
theorem map_weightedTwoMean_pair_eq_withDensity (μ : ℝ) {a w : ℝ} (haw : a ≠ w) :
    (twoStdGaussianMeasure μ).map (fun x ↦ (weightedTwoMean a x, weightedTwoMean w x)) =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (bivariateGaussianDensity μ μ (a ^ 2 + (1 - a) ^ 2) (w ^ 2 + (1 - w) ^ 2)
          (a * w + (1 - a) * (1 - w)) p.1 p.2)) := by
  have hsub_ne : a - w ≠ 0 := sub_ne_zero.mpr haw
  let _ : IsProbabilityMeasure (gaussianReal μ 1) := instIsProbabilityMeasureGaussianReal _ _
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else 1 - a)
      else (if j = 0 then w else 1 - w)
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0
      then (if j = 0 then (1 - w) / (a - w) else -(1 - a) / (a - w))
      else (if j = 0 then -w / (a - w) else a / (a - w))
  have hdet : M.det = a - w := by
    rw [Matrix.det_fin_two]
    simp [M]
    ring
  have hdet_ne : M.det ≠ 0 := hdet ▸ hsub_ne
  have hlin_meas : Measurable (Matrix.toLin' M) :=
    LinearMap.continuous_on_pi (Matrix.toLin' M) |>.measurable
  have hlin_inv_meas : Measurable (Matrix.toLin' Minv) :=
    LinearMap.continuous_on_pi (Matrix.toLin' Minv) |>.measurable
  have hleft_inv : ∀ x : Fin 2 → ℝ, Matrix.toLin' Minv (Matrix.toLin' M x) = x := fun x ↦ by
    ext i
    fin_cases i <;>
      simp only [M, Minv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      (field_simp [hsub_ne]; ring)
  let g0 : (Fin 2 → ℝ) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (gaussianPDFReal μ 1 (x 0) * gaussianPDFReal μ 1 (x 1))
  have hg0_meas : Measurable g0 :=
    ((measurable_gaussianPDFReal μ 1).comp (measurable_pi_apply 0)).mul
      ((measurable_gaussianPDFReal μ 1).comp (measurable_pi_apply 1)) |>.ennreal_ofReal
  have hstd_wd : twoStdGaussianMeasure μ = (volume : Measure (Fin 2 → ℝ)).withDensity g0 := by
    have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    have hmp1 := (measurePreserving_finTwoArrow (gaussianReal μ 1)).map_eq
    have hmpv := (volume_preserving_finTwoArrow ℝ).map_eq
    have hprod : (gaussianReal μ 1).prod (gaussianReal μ 1) =
        (volume : Measure (ℝ × ℝ)).withDensity
          (fun p ↦ ENNReal.ofReal (gaussianPDFReal μ 1 p.1 * gaussianPDFReal μ 1 p.2)) := by
      rw [gaussianReal_of_var_ne_zero μ hv]
      have hfin : IsFiniteMeasure (volume.withDensity (gaussianPDF μ 1)) := by
        rw [← gaussianReal_of_var_ne_zero μ hv]; infer_instance
      have hm1 : Measurable (gaussianPDF μ 1) := measurable_gaussianPDF μ 1
      have hm_pdf2 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF μ 1 p.1 * gaussianPDF μ 1 p.2) :=
        (hm1.comp measurable_fst).mul (hm1.comp measurable_snd)
      have hprod' : (volume.withDensity (gaussianPDF μ 1)).prod
            (volume.withDensity (gaussianPDF μ 1)) =
          ((volume : Measure ℝ).prod volume).withDensity
            (fun p : ℝ × ℝ ↦ gaussianPDF μ 1 p.1 * gaussianPDF μ 1 p.2) := by
        refine Measure.prod_eq fun A B hA hB ↦ ?_
        rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ (hA.prod hB),
          setLIntegral_prod _ hm_pdf2.aemeasurable.restrict]
        simp_rw [lintegral_const_mul _ hm1]
        rw [lintegral_mul_const _ hm1]
      rw [hprod', Measure.volume_eq_prod]
      refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
      simp only [gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ 1 p.1)]
    have hm_pdf2_r : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal μ 1 p.1 * gaussianPDFReal μ 1 p.2)) :=
      (((measurable_gaussianPDFReal μ 1).comp measurable_fst).mul
        ((measurable_gaussianPDFReal μ 1).comp measurable_snd)).ennreal_ofReal
    have hmap_eq : (twoStdGaussianMeasure μ).map e =
        ((volume : Measure (Fin 2 → ℝ)).withDensity g0).map e := by
      dsimp only [twoStdGaussianMeasure, e]
      rw [hmp1, hprod]
      have hcomp : g0 = (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal μ 1 p.1 * gaussianPDFReal μ 1 p.2)) ∘ e := by
        funext x; simp [g0, e, MeasurableEquiv.finTwoArrow_apply]
      rw [hcomp, Measure.map_withDensity_comp e.measurable hm_pdf2_r, hmpv]
    calc twoStdGaussianMeasure μ = ((twoStdGaussianMeasure μ).map e).map e.symm := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      _ = (((volume : Measure (Fin 2 → ℝ)).withDensity g0).map e).map e.symm := by rw [hmap_eq]
      _ = (volume : Measure (Fin 2 → ℝ)).withDensity g0 := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hpair_comp : (fun x : Fin 2 → ℝ ↦ (weightedTwoMean a x, weightedTwoMean w x)) =
      e ∘ Matrix.toLin' M := by
    funext x
    simp [e, M, weightedTwoMean_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, MeasurableEquiv.finTwoArrow_apply]
  have hg0_comp : g0 = (g0 ∘ Matrix.toLin' Minv) ∘ Matrix.toLin' M := by
    funext x; dsimp only [Function.comp_apply]; rw [hleft_inv x]
  rw [hpair_comp, ← Measure.map_map e.measurable hlin_meas, hstd_wd, hg0_comp,
    Measure.map_withDensity_comp hlin_meas (hg0_meas.comp hlin_inv_meas),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, hdet]
  have hsmul_wd : ∀ (c : ℝ≥0∞) (ν : Measure (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ≥0∞),
      Measurable f → (c • ν).withDensity f = ν.withDensity (fun y ↦ c * f y) := by
    intro c ν f hf
    ext S hS
    rw [withDensity_apply _ hS, withDensity_apply _ hS, ← lintegral_indicator hS,
      ← lintegral_indicator hS, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul c (hf.indicator hS)]
    congr 1 with y; by_cases hy : y ∈ S <;> simp [hy]
  rw [hsmul_wd _ _ _ (hg0_meas.comp hlin_inv_meas)]
  let hdens : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal |(a - w)⁻¹| *
    g0 (Matrix.toLin' Minv (e.symm p))
  have hdens_meas : Measurable hdens :=
    measurable_const.mul (hg0_meas.comp (hlin_inv_meas.comp e.symm.measurable))
  have hcomp_e :
      (fun y : Fin 2 → ℝ ↦ ENNReal.ofReal |(a - w)⁻¹| * (g0 ∘ Matrix.toLin' Minv) y) =
        hdens ∘ e := by
    funext y; simp [hdens]
  rw [hcomp_e, Measure.map_withDensity_comp e.measurable hdens_meas,
    (volume_preserving_finTwoArrow ℝ).map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [hdens, g0]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have hy0 : Matrix.toLin' Minv (e.symm p) 0 =
      ((1 - w) * p.1 - (1 - a) * p.2) / (a - w) := by
    simp [Minv, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hy1 : Matrix.toLin' Minv (e.symm p) 1 =
      (-w * p.1 + a * p.2) / (a - w) := by
    simp [Minv, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hy0, hy1, gaussianPDFReal, gaussianPDFReal, bivariateGaussianDensity_apply]
  simp only [NNReal.coe_one, mul_one]
  have hdet_id : (a ^ 2 + (1 - a) ^ 2) * (w ^ 2 + (1 - w) ^ 2) -
      (a * w + (1 - a) * (1 - w)) ^ 2 = (a - w) ^ 2 := by ring
  rw [hdet_id, Real.sqrt_sq_eq_abs, abs_inv]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt_mul : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt hpi_pos.le
  have habs_ne : |a - w| ≠ 0 := abs_ne_zero.mpr hsub_ne
  have hpref : |a - w|⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) =
      (2 * Real.pi * |a - w|)⁻¹ := by
    rw [← mul_inv, hsqrt_mul, mul_comm, ← mul_inv]
  have hexp_eq : -(((1 - w) * p.1 - (1 - a) * p.2) / (a - w) - μ) ^ 2 / 2 +
        -((-w * p.1 + a * p.2) / (a - w) - μ) ^ 2 / 2 =
      -((w ^ 2 + (1 - w) ^ 2) * (p.1 - μ) ^ 2 -
          2 * (a * w + (1 - a) * (1 - w)) * (p.1 - μ) * (p.2 - μ) +
          (a ^ 2 + (1 - a) ^ 2) * (p.2 - μ) ^ 2) / (2 * (a - w) ^ 2) := by
    field_simp [hsub_ne]
    ring
  calc |a - w|⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((1 - w) * p.1 - (1 - a) * p.2) / (a - w) - μ) ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((-w * p.1 + a * p.2) / (a - w) - μ) ^ 2 / 2)))
      = (|a - w|⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)) *
          (Real.exp (-(((1 - w) * p.1 - (1 - a) * p.2) / (a - w) - μ) ^ 2 / 2) *
            Real.exp (-((-w * p.1 + a * p.2) / (a - w) - μ) ^ 2 / 2)) := by ring
    _ = (2 * Real.pi * |a - w|)⁻¹ *
          Real.exp (-((w ^ 2 + (1 - w) ^ 2) * (p.1 - μ) ^ 2 -
            2 * (a * w + (1 - a) * (1 - w)) * (p.1 - μ) * (p.2 - μ) +
            (a ^ 2 + (1 - a) ^ 2) * (p.2 - μ) ^ 2) / (2 * (a - w) ^ 2)) := by
          rw [hpref, ← Real.exp_add, hexp_eq]
    _ = _ := by rw [neg_div]

/-- For `(X̄, w X₀ + (1 - w) X₁)` with `w ≠ 1 / 2`, the bivariate normal joint density ratio
`f_δ(u, v) / f_0(u, v) = exp(2 δ u - δ ^ 2)` does not depend on `v`. -/
theorem bivariateGaussianDensity_twoSampleMean_ratio {w : ℝ} (hw : w ≠ 1 / 2) (δ u v : ℝ) :
    bivariateGaussianDensity δ δ (1 / 2) (w ^ 2 + (1 - w) ^ 2) (1 / 2) u v /
        bivariateGaussianDensity 0 0 (1 / 2) (w ^ 2 + (1 - w) ^ 2) (1 / 2) u v =
      Real.exp (2 * δ * u - δ ^ 2) := by
  have hdet_eq : (1 / 2 : ℝ) * (w ^ 2 + (1 - w) ^ 2) - (1 / 2 : ℝ) ^ 2 = (w - 1 / 2) ^ 2 := by
    ring
  have hdet_pos : 0 < (1 / 2 : ℝ) * (w ^ 2 + (1 - w) ^ 2) - (1 / 2 : ℝ) ^ 2 := by
    rw [hdet_eq]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hw)
  have hnorm_ne : (2 * Real.pi *
      Real.sqrt ((1 / 2 : ℝ) * (w ^ 2 + (1 - w) ^ 2) - (1 / 2 : ℝ) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Real.sqrt_pos.mpr hdet_pos).ne')
  simp only [bivariateGaussianDensity_apply]
  rw [mul_div_mul_left _ _ hnorm_ne, ← Real.exp_sub]
  congr 1
  have hD_ne : 2 * ((1 / 2 : ℝ) * (w ^ 2 + (1 - w) ^ 2) - (1 / 2 : ℝ) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero hdet_pos.ne'
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← sub_div, div_eq_iff hD_ne]
  ring

/-- For `(weightedTwoMean a, weightedTwoMean w)` with `a ≠ w` and `δ ≠ 0`, the joint Gaussian
density ratio `f_δ(u, v) / f_0(u, v)` is independent of `v` if and only if
`a ^ 2 + (1 - a) ^ 2 = a * w + (1 - a) * (1 - w)` (equivalently `a = 1 / 2`). -/
theorem bivariateGaussianDensity_weightedTwoMean_ratio_indep_iff {a w δ : ℝ}
    (haw : a ≠ w) (hδ : δ ≠ 0) :
    let v₁ := a ^ 2 + (1 - a) ^ 2
    let v₂ := w ^ 2 + (1 - w) ^ 2
    let c := a * w + (1 - a) * (1 - w)
    (∀ u v v' : ℝ,
      bivariateGaussianDensity δ δ v₁ v₂ c u v / bivariateGaussianDensity 0 0 v₁ v₂ c u v =
        bivariateGaussianDensity δ δ v₁ v₂ c u v' / bivariateGaussianDensity 0 0 v₁ v₂ c u v') ↔
      v₁ = c := by
  intro v₁ v₂ c
  have hsub_ne : a - w ≠ 0 := sub_ne_zero.mpr haw
  have hdet_eq : v₁ * v₂ - c ^ 2 = (a - w) ^ 2 := by dsimp [v₁, v₂, c]; ring
  have hdet_pos : 0 < v₁ * v₂ - c ^ 2 := by rw [hdet_eq]; exact sq_pos_of_ne_zero hsub_ne
  have hnorm_ne : (2 * Real.pi * Real.sqrt (v₁ * v₂ - c ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Real.sqrt_pos.mpr hdet_pos).ne')
  have hratio : ∀ u v : ℝ,
      bivariateGaussianDensity δ δ v₁ v₂ c u v / bivariateGaussianDensity 0 0 v₁ v₂ c u v =
        Real.exp (((v₂ - c) * δ * u + (v₁ - c) * δ * v -
          (v₁ + v₂ - 2 * c) * δ ^ 2 / 2) / (a - w) ^ 2) := fun u v ↦ by
    simp only [bivariateGaussianDensity_apply]
    rw [mul_div_mul_left _ _ hnorm_ne, ← Real.exp_sub, hdet_eq]
    congr 1
    field_simp [hsub_ne]
    ring
  simp_rw [hratio, Real.exp_eq_exp]
  refine ⟨fun h ↦ ?_, fun hvc u v v' ↦ by rw [hvc]; ring⟩
  have h01 := h 0 1 0
  have hnum : (v₁ - c) * δ = 0 := by
    have hsq_ne : (a - w) ^ 2 ≠ 0 := pow_ne_zero 2 hsub_ne
    have hmul := (div_eq_div_iff hsq_ne hsq_ne).mp h01
    nlinarith
  rcases mul_eq_zero.mp hnum with hvc | hδ0
  · exact sub_eq_zero.mp hvc
  · exact absurd hδ0 hδ

/-- Weight optimality equation: `a ^ 2 + (1 - a) ^ 2 = a * w + (1 - a) * (1 - w)` holds
for all `w ∈ [0, 1]` if and only if `a = 1 / 2`. -/
theorem twoSampleMean_weight_optimality_forall (a : ℝ) :
    (∀ w ∈ Icc (0 : ℝ) 1, a ^ 2 + (1 - a) ^ 2 = a * w + (1 - a) * (1 - w)) ↔ a = 1 / 2 := by
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    linarith
  · rintro rfl w _
    ring

/-- For any fixed `w ≠ a`, `a ^ 2 + (1 - a) ^ 2 = a * w + (1 - a) * (1 - w) ↔ a = 1 / 2`. -/
theorem twoSampleMean_weight_optimality_of_ne {a w : ℝ} (haw : a ≠ w) :
    a ^ 2 + (1 - a) ^ 2 = a * w + (1 - a) * (1 - w) ↔ a = 1 / 2 := by
  have hfac : a ^ 2 + (1 - a) ^ 2 - (a * w + (1 - a) * (1 - w)) = (2 * a - 1) * (a - w) := by
    ring
  constructor
  · intro h
    have h0 : (2 * a - 1) * (a - w) = 0 := by linarith [sub_eq_zero.mpr h]
    rcases mul_eq_zero.mp h0 with h2a | hdiff
    · linarith
    · exact absurd (sub_eq_zero.mp hdiff) haw
  · rintro rfl
    ring

end BivariateGaussianExample

/-! ### 3. Section 3.1: Examples of the Use of Ancillary Statistics -/

section AncillaryExamples

/-- Product law of two independent heteroscedastic normal observations `X₀ ~ N(μ, σ₀²)`,
`X₁ ~ N(μ, σ₁²)`. -/
@[expose] def heteroTwoNormalMeasure (μ σ₀ σ₁ : ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun i : Fin 2 ↦
    gaussianReal μ (if i = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ else ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)

private instance instIsProbabilityMeasureHeteroTwo (μ σ₀ σ₁ : ℝ) :
    IsProbabilityMeasure (heteroTwoNormalMeasure μ σ₀ σ₁) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Optimal variance-reducing coefficient `γ* = (σ₁² - σ₀²) / (2 (σ₀² + σ₁²))` for combining
`T = (X₀ + X₁) / 2` with the ancillary contrast `A = X₀ - X₁`. -/
@[expose] def heteroTwoOptCoeff (σ₀ σ₁ : ℝ) : ℝ :=
  (σ₁ ^ 2 - σ₀ ^ 2) / (2 * (σ₀ ^ 2 + σ₁ ^ 2))

lemma heteroTwoOptCoeff_apply (σ₀ σ₁ : ℝ) :
    heteroTwoOptCoeff σ₀ σ₁ = (σ₁ ^ 2 - σ₀ ^ 2) / (2 * (σ₀ ^ 2 + σ₁ ^ 2)) := rfl

/-- Two-sample contrast `A(x) = x 0 - x 1`. -/
@[expose] def twoSampleContrast (x : Fin 2 → ℝ) : ℝ :=
  x 0 - x 1

lemma twoSampleContrast_def : twoSampleContrast = fun x : Fin 2 → ℝ ↦ x 0 - x 1 := rfl

@[simp, grind =]
lemma twoSampleContrast_apply (x : Fin 2 → ℝ) : twoSampleContrast x = x 0 - x 1 := rfl

private lemma hasLaw_heteroTwo_coord (μ σ₀ σ₁ : ℝ) (i : Fin 2) :
    HasLaw (fun x : Fin 2 → ℝ ↦ x i)
      (gaussianReal μ (if i = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ else ⟨σ₁ ^ 2, sq_nonneg σ₁⟩))
      (heteroTwoNormalMeasure μ σ₀ σ₁) :=
  hasLaw_coord_pi_gaussianReal (fun _ : Fin 2 ↦ μ)
    (fun j ↦ if j = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ else ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) i

private lemma hasLaw_heteroTwo_coord0 (μ σ₀ σ₁ : ℝ) :
    HasLaw (fun x : Fin 2 → ℝ ↦ x 0) (gaussianReal μ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩)
      (heteroTwoNormalMeasure μ σ₀ σ₁) :=
  hasLaw_heteroTwo_coord μ σ₀ σ₁ 0

private lemma hasLaw_heteroTwo_coord1 (μ σ₀ σ₁ : ℝ) :
    HasLaw (fun x : Fin 2 → ℝ ↦ x 1) (gaussianReal μ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
      (heteroTwoNormalMeasure μ σ₀ σ₁) :=
  hasLaw_heteroTwo_coord μ σ₀ σ₁ 1

private lemma indepFun_heteroTwo_coords (μ σ₀ σ₁ : ℝ) :
    IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1)
      (heteroTwoNormalMeasure μ σ₀ σ₁) :=
  (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).indepFun (by decide : (0 : Fin 2) ≠ 1)

private lemma variance_heteroTwo_linComb (μ σ₀ σ₁ a₀ a₁ : ℝ) :
    variance (fun x : Fin 2 → ℝ ↦ a₀ * x 0 + a₁ * x 1) (heteroTwoNormalMeasure μ σ₀ σ₁) =
      a₀ ^ 2 * σ₀ ^ 2 + a₁ ^ 2 * σ₁ ^ 2 := by
  have h0 := hasLaw_heteroTwo_coord0 μ σ₀ σ₁
  have h1 := hasLaw_heteroTwo_coord1 μ σ₀ σ₁
  have hm0 := memLp_of_hasLaw_gaussianReal h0 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm1 := memLp_of_hasLaw_gaussianReal h1 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  rw [variance_linearComb_two (indepFun_heteroTwo_coords μ σ₀ σ₁) hm0 hm1,
    variance_of_hasLaw_gaussianReal_sq h0, variance_of_hasLaw_gaussianReal_sq h1]

/-- Under `X₀ ~ N(μ, σ₀²)` and `X₁ ~ N(μ, σ₁²)` independent, `X₀ - X₁ ~ N(0, σ₀² + σ₁²)`. -/
theorem hasLaw_twoSampleContrast_heteroTwoNormal (μ σ₀ σ₁ : ℝ) :
    HasLaw twoSampleContrast (gaussianReal 0 ⟨σ₀ ^ 2 + σ₁ ^ 2, by positivity⟩)
      (heteroTwoNormalMeasure μ σ₀ σ₁) := by
  have h0 := hasLaw_heteroTwo_coord0 μ σ₀ σ₁
  have h1 := hasLaw_heteroTwo_coord1 μ σ₀ σ₁
  have hind' : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ -x 1)
      (heteroTwoNormalMeasure μ σ₀ σ₁) :=
    (indepFun_heteroTwo_coords μ σ₀ σ₁).comp measurable_id measurable_neg
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind' h0 (gaussianReal_neg h1)
  have hsum : (fun x : Fin 2 → ℝ ↦ x 0) + (fun x : Fin 2 → ℝ ↦ -x 1) = twoSampleContrast := by
    ext x; simp [twoSampleContrast, sub_eq_add_neg]
  rw [hsum] at hmap
  have hparam : gaussianReal (μ + -μ)
      (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ + ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) =
      gaussianReal 0 ⟨σ₀ ^ 2 + σ₁ ^ 2, by positivity⟩ := by
    congr 1; ring
  rw [hparam] at hmap
  exact ⟨by unfold twoSampleContrast; fun_prop, hmap⟩

/-- `X₀ - X₁` is ancillary for testing `μ = μ₀` vs `μ = μ₁` under heteroscedastic normality. -/
theorem isAncillaryStat_twoSampleContrast (μ₀ μ₁ σ₀ σ₁ : ℝ) :
    IsAncillaryStat (heteroTwoNormalMeasure μ₀ σ₀ σ₁) (heteroTwoNormalMeasure μ₁ σ₀ σ₁)
      twoSampleContrast := by
  rw [isAncillaryStat_iff,
    (hasLaw_twoSampleContrast_heteroTwoNormal μ₁ σ₀ σ₁).map_eq,
    (hasLaw_twoSampleContrast_heteroTwoNormal μ₀ σ₀ σ₁).map_eq]

/-- Covariance-zeroing characterization `cov(T + γ (X₀ - X₁), X₀ - X₁) = 0 ↔ γ = γ*`. -/
theorem covariance_twoSampleMean_add_mul_contrast_eq_zero_iff (μ : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (γ : ℝ) :
    cov[fun x ↦ twoSampleMean x + γ * twoSampleContrast x, twoSampleContrast;
        heteroTwoNormalMeasure μ σ₀ σ₁] = 0 ↔
      γ = heteroTwoOptCoeff σ₀ σ₁ := by
  have h0 := hasLaw_heteroTwo_coord0 μ σ₀ σ₁
  have h1 := hasLaw_heteroTwo_coord1 μ σ₀ σ₁
  have hm0 := memLp_of_hasLaw_gaussianReal h0 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm1 := memLp_of_hasLaw_gaussianReal h1 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have heq₁ : (fun x : Fin 2 → ℝ ↦ twoSampleMean x + γ * twoSampleContrast x) =
      fun x ↦ (1 / 2 + γ) * x 0 + (1 / 2 - γ) * x 1 := by
    ext x; simp [twoSampleMean, twoSampleContrast]; ring
  have heq₂ : twoSampleContrast = fun x : Fin 2 → ℝ ↦ 1 * x 0 + (-1) * x 1 := by
    ext x; simp [twoSampleContrast]; ring
  rw [heq₁, heq₂, covariance_linearComb_two (indepFun_heteroTwo_coords μ σ₀ σ₁) hm0 hm1,
    variance_of_hasLaw_gaussianReal_sq h0, variance_of_hasLaw_gaussianReal_sq h1]
  simp only [heteroTwoOptCoeff_apply]
  have hsum_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
  constructor
  · intro hcov
    apply eq_div_of_mul_eq (mul_ne_zero two_ne_zero hsum_ne)
    linarith
  · intro hγ
    rw [hγ]
    field_simp [hsum_ne]
    ring

/-- The ancillary-adjusted statistic `T + γ* (X₀ - X₁)` equals the precision-weighted optimal mean
`(X₀ / σ₀² + X₁ / σ₁²) / (1 / σ₀² + 1 / σ₁²)`. -/
theorem twoSampleMean_add_opt_contrast_eq {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0)
    (x : Fin 2 → ℝ) :
    twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x =
      (σ₁ ^ 2 * x 0 + σ₀ ^ 2 * x 1) / (σ₀ ^ 2 + σ₁ ^ 2) ∧
    (σ₁ ^ 2 * x 0 + σ₀ ^ 2 * x 1) / (σ₀ ^ 2 + σ₁ ^ 2) =
      (x 0 / σ₀ ^ 2 + x 1 / σ₁ ^ 2) / (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2) := by
  have hsum_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
  simp only [twoSampleMean_apply, heteroTwoOptCoeff_apply, twoSampleContrast_apply]
  refine ⟨?_, ?_⟩
  · field_simp [hsum_ne]; ring
  · field_simp [hσ₀, hσ₁, hsum_ne]; ring

/-- Exact variance and strict variance reduction of `T + γ* (X₀ - X₁)` compared to `T`. -/
theorem variance_twoSampleMean_add_opt_contrast (μ : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    variance (fun x ↦ twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁) = (σ₀ ^ 2 * σ₁ ^ 2) / (σ₀ ^ 2 + σ₁ ^ 2) ∧
    variance twoSampleMean (heteroTwoNormalMeasure μ σ₀ σ₁) = (σ₀ ^ 2 + σ₁ ^ 2) / 4 ∧
    variance (fun x ↦ twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁) ≤
      variance twoSampleMean (heteroTwoNormalMeasure μ σ₀ σ₁) ∧
    (variance (fun x ↦ twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁) <
      variance twoSampleMean (heteroTwoNormalMeasure μ σ₀ σ₁) ↔ σ₀ ^ 2 ≠ σ₁ ^ 2) := by
  have hsum_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
  have hv_opt : variance (fun x ↦ twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x)
      (heteroTwoNormalMeasure μ σ₀ σ₁) = (σ₀ ^ 2 * σ₁ ^ 2) / (σ₀ ^ 2 + σ₁ ^ 2) := by
    have heq : (fun x : Fin 2 → ℝ ↦
        twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) =
        fun x ↦ (σ₁ ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2)) * x 0 + (σ₀ ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2)) * x 1 := by
      ext x
      rw [(twoSampleMean_add_opt_contrast_eq hσ₀.ne' hσ₁.ne' x).1]
      ring
    rw [heq, variance_heteroTwo_linComb]
    field_simp [hsum_ne]
    ring
  have hv_mean : variance twoSampleMean (heteroTwoNormalMeasure μ σ₀ σ₁) =
      (σ₀ ^ 2 + σ₁ ^ 2) / 4 := by
    have heq : twoSampleMean = fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 := by
      ext x; simp [twoSampleMean]; ring
    rw [heq, variance_heteroTwo_linComb]
    ring
  have hdiff : (σ₀ ^ 2 + σ₁ ^ 2) / 4 - (σ₀ ^ 2 * σ₁ ^ 2) / (σ₀ ^ 2 + σ₁ ^ 2) =
      (σ₀ ^ 2 - σ₁ ^ 2) ^ 2 / (4 * (σ₀ ^ 2 + σ₁ ^ 2)) := by
    field_simp [hsum_ne]; ring
  refine ⟨hv_opt, hv_mean, ?_, ?_⟩
  · rw [hv_opt, hv_mean, ← sub_nonneg, hdiff]
    exact div_nonneg (sq_nonneg _) (by positivity)
  · rw [hv_opt, hv_mean, ← sub_pos, hdiff, div_pos_iff_of_pos_right (by positivity), sq_pos_iff,
      sub_ne_zero]

/-- For `μ₁ > 0`, the Gaussian signal-to-noise ratio `μ₁ / √(Var(T + a (X₀ - X₁)))` is uniquely
maximized at `a = γ*`, where `cov(T + a (X₀ - X₁), X₀ - X₁) = 0`. -/
theorem heteroTwoNormal_snr_le_opt (μ : ℝ) {σ₀ σ₁ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hμ₁ : 0 < μ₁) (a : ℝ) :
    μ₁ / Real.sqrt (variance (fun x ↦ twoSampleMean x + a * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁)) ≤
      μ₁ / Real.sqrt (variance (fun x ↦ twoSampleMean x +
        heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) (heteroTwoNormalMeasure μ σ₀ σ₁)) ∧
    (μ₁ / Real.sqrt (variance (fun x ↦ twoSampleMean x + a * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁)) =
      μ₁ / Real.sqrt (variance (fun x ↦ twoSampleMean x +
        heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) (heteroTwoNormalMeasure μ σ₀ σ₁)) ↔
      a = heteroTwoOptCoeff σ₀ σ₁) := by
  have hsum_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
  have hv_opt := (variance_twoSampleMean_add_opt_contrast μ hσ₀ hσ₁).1
  have hv_a : variance (fun x ↦ twoSampleMean x + a * twoSampleContrast x)
      (heteroTwoNormalMeasure μ σ₀ σ₁) =
      (σ₀ ^ 2 * σ₁ ^ 2) / (σ₀ ^ 2 + σ₁ ^ 2) +
        (σ₀ ^ 2 + σ₁ ^ 2) * (a - heteroTwoOptCoeff σ₀ σ₁) ^ 2 := by
    have heq : (fun x : Fin 2 → ℝ ↦ twoSampleMean x + a * twoSampleContrast x) =
        fun x ↦ (1 / 2 + a) * x 0 + (1 / 2 - a) * x 1 := by
      ext x; simp [twoSampleMean, twoSampleContrast]; ring
    rw [heq, variance_heteroTwo_linComb]
    simp only [heteroTwoOptCoeff_apply]
    field_simp [hsum_ne]
    ring
  have hv_opt_pos : 0 < variance (fun x ↦ twoSampleMean x +
      heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) (heteroTwoNormalMeasure μ σ₀ σ₁) := by
    rw [hv_opt]; positivity
  have hv_le : variance (fun x ↦ twoSampleMean x +
      heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) (heteroTwoNormalMeasure μ σ₀ σ₁) ≤
      variance (fun x ↦ twoSampleMean x + a * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁) := by
    rw [hv_opt, hv_a]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
  have hsqrt_pos : 0 < Real.sqrt (variance (fun x ↦ twoSampleMean x +
      heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) (heteroTwoNormalMeasure μ σ₀ σ₁)) :=
    Real.sqrt_pos.mpr hv_opt_pos
  have hsqrt_le : Real.sqrt (variance (fun x ↦ twoSampleMean x +
      heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x) (heteroTwoNormalMeasure μ σ₀ σ₁)) ≤
      Real.sqrt (variance (fun x ↦ twoSampleMean x + a * twoSampleContrast x)
        (heteroTwoNormalMeasure μ σ₀ σ₁)) :=
    Real.sqrt_le_sqrt hv_le
  refine ⟨div_le_div_of_nonneg_left hμ₁.le hsqrt_pos hsqrt_le, ?_⟩
  rw [div_eq_div_iff (ne_of_gt (lt_of_lt_of_le hsqrt_pos hsqrt_le)) hsqrt_pos.ne',
    mul_left_cancel_iff_of_pos hμ₁, Real.sqrt_inj hv_opt_pos.le (hv_opt_pos.trans_le hv_le).le,
    hv_opt, hv_a, eq_comm, add_eq_left, mul_eq_zero, or_iff_right hsum_ne,
    sq_eq_zero_iff, sub_eq_zero]

/-- Product law of three independent heteroscedastic normal observations `X_i ~ N(μ, σ_i²)`. -/
@[expose] def heteroThreeNormalMeasure (μ σ₀ σ₁ σ₂ : ℝ) : Measure (Fin 3 → ℝ) :=
  Measure.pi fun i : Fin 3 ↦ gaussianReal μ
    (if i = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
     else if i = 1 then ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
     else ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)

private instance instIsProbabilityMeasureHeteroThree (μ σ₀ σ₁ σ₂ : ℝ) :
    IsProbabilityMeasure (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Three-observation sample mean `T(x) = (x 0 + x 1 + x 2) / 3`. -/
@[expose] def threeSampleMean (x : Fin 3 → ℝ) : ℝ :=
  (x 0 + x 1 + x 2) / 3

/-- Ancillary-adjusted three-observation mean
`T_N = T + ((σ₁² - σ₀²) / (3 (σ₀² + σ₁²))) (X₀ - X₁)`. -/
@[expose] def threeSampleAncillaryAdj (σ₀ σ₁ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  threeSampleMean x + ((σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2))) * (x 0 - x 1)

/-- Full precision-weighted optimal mean `T_O = (∑ X_i / σ_i²) / (∑ 1 / σ_i²)`. -/
@[expose] def threeSampleOptimalMean (σ₀ σ₁ σ₂ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 0 / σ₀ ^ 2 + x 1 / σ₁ ^ 2 + x 2 / σ₂ ^ 2) / (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2)

lemma threeSampleOptimalMean_def (σ₀ σ₁ σ₂ : ℝ) :
    threeSampleOptimalMean σ₀ σ₁ σ₂ = fun x : Fin 3 → ℝ ↦
      (x 0 / σ₀ ^ 2 + x 1 / σ₁ ^ 2 + x 2 / σ₂ ^ 2) /
        (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2) := rfl

@[simp, grind =] lemma threeSampleOptimalMean_apply (σ₀ σ₁ σ₂ : ℝ) (x : Fin 3 → ℝ) :
    threeSampleOptimalMean σ₀ σ₁ σ₂ x =
      (x 0 / σ₀ ^ 2 + x 1 / σ₁ ^ 2 + x 2 / σ₂ ^ 2) /
        (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2) := rfl

private lemma hasLaw_heteroThree_coord0 (μ σ₀ σ₁ σ₂ : ℝ) :
    HasLaw (fun x : Fin 3 → ℝ ↦ x 0) (gaussianReal μ ⟨σ₀ ^ 2, sq_nonneg σ₀⟩)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
  simpa [heteroThreeNormalMeasure] using
    hasLaw_coord_pi_gaussianReal (fun _ : Fin 3 ↦ μ)
      (fun i ↦ if i = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
        else if i = 1 then ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ else ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) 0

private lemma hasLaw_heteroThree_coord1 (μ σ₀ σ₁ σ₂ : ℝ) :
    HasLaw (fun x : Fin 3 → ℝ ↦ x 1) (gaussianReal μ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
  simpa [heteroThreeNormalMeasure] using
    hasLaw_coord_pi_gaussianReal (fun _ : Fin 3 ↦ μ)
      (fun i ↦ if i = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
        else if i = 1 then ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ else ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) 1

private lemma hasLaw_heteroThree_coord2 (μ σ₀ σ₁ σ₂ : ℝ) :
    HasLaw (fun x : Fin 3 → ℝ ↦ x 2) (gaussianReal μ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
  simpa [heteroThreeNormalMeasure] using
    hasLaw_coord_pi_gaussianReal (fun _ : Fin 3 ↦ μ)
      (fun i ↦ if i = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
        else if i = 1 then ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ else ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) 2

private lemma indepFun_heteroThree_01 (μ σ₀ σ₁ σ₂ : ℝ) :
    IndepFun (fun x : Fin 3 → ℝ ↦ x 0) (fun x : Fin 3 → ℝ ↦ x 1)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
  (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).indepFun (by decide : (0 : Fin 3) ≠ 1)

private lemma indepFun_heteroThree_pair01_2 (μ σ₀ σ₁ σ₂ : ℝ) :
    IndepFun (fun x : Fin 3 → ℝ ↦ (x 0, x 1)) (fun x : Fin 3 → ℝ ↦ x 2)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
  have hind : iIndepFun (fun i (x : Fin 3 → ℝ) ↦ x i) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hdisj : Disjoint ({0, 1} : Finset (Fin 3)) {2} := by decide
  have hfin := hind.indepFun_finset ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
    hdisj (fun i ↦ measurable_pi_apply i)
  have hφ : Measurable (fun f : ({0, 1} : Finset (Fin 3)) → ℝ ↦
      (f ⟨0, by decide⟩, f ⟨1, by decide⟩)) := by fun_prop
  have hψ : Measurable (fun f : ({2} : Finset (Fin 3)) → ℝ ↦ f ⟨2, by decide⟩) := by fun_prop
  exact hfin.comp hφ hψ

private lemma variance_heteroThree_linComb (μ σ₀ σ₁ σ₂ a₀ a₁ a₂ : ℝ) :
    variance (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1 + a₂ * x 2)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) =
      a₀ ^ 2 * σ₀ ^ 2 + a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2 := by
  have h0 := hasLaw_heteroThree_coord0 μ σ₀ σ₁ σ₂
  have h1 := hasLaw_heteroThree_coord1 μ σ₀ σ₁ σ₂
  have h2 := hasLaw_heteroThree_coord2 μ σ₀ σ₁ σ₂
  have hm0 := memLp_of_hasLaw_gaussianReal h0 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm1 := memLp_of_hasLaw_gaussianReal h1 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm2 := memLp_of_hasLaw_gaussianReal h2 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hcomb01 : IndepFun (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1)
      (fun x : Fin 3 → ℝ ↦ a₂ * x 2) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
    (indepFun_heteroThree_pair01_2 μ σ₀ σ₁ σ₂).comp
      ((measurable_const_mul a₀ |>.comp measurable_fst).add
        (measurable_const_mul a₁ |>.comp measurable_snd)) (measurable_const_mul a₂)
  have hm01 : MemLp (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1) 2
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
    (hm0.const_mul a₀).add (hm1.const_mul a₁)
  have hm2' : MemLp (fun x : Fin 3 → ℝ ↦ a₂ * x 2) 2
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := hm2.const_mul a₂
  have hpi : (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1 + a₂ * x 2) =
      (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1) + (fun x : Fin 3 → ℝ ↦ a₂ * x 2) := rfl
  rw [hpi, variance_add hm01 hm2', hcomb01.covariance_eq_zero hm01 hm2', mul_zero, add_zero,
    variance_linearComb_two (indepFun_heteroThree_01 μ σ₀ σ₁ σ₂) hm0 hm1, variance_const_mul,
    variance_of_hasLaw_gaussianReal_sq h0, variance_of_hasLaw_gaussianReal_sq h1,
    variance_of_hasLaw_gaussianReal_sq h2]

/-- `cov(T_N, X₀ - X₁) = 0` in the three-sample heteroscedastic normal example. -/
theorem covariance_threeSampleAncillaryAdj_contrast_eq_zero (μ : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (σ₂ : ℝ) :
    cov[threeSampleAncillaryAdj σ₀ σ₁, fun x : Fin 3 → ℝ ↦ x 0 - x 1;
      heteroThreeNormalMeasure μ σ₀ σ₁ σ₂] = 0 := by
  have h0 := hasLaw_heteroThree_coord0 μ σ₀ σ₁ σ₂
  have h1 := hasLaw_heteroThree_coord1 μ σ₀ σ₁ σ₂
  have h2 := hasLaw_heteroThree_coord2 μ σ₀ σ₁ σ₂
  have hm0 := memLp_of_hasLaw_gaussianReal h0 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm1 := memLp_of_hasLaw_gaussianReal h1 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hm2 := memLp_of_hasLaw_gaussianReal h2 (by simp : (2 : ℝ≥0∞) ≠ ∞)
  have hsum_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
  let U : (Fin 3 → ℝ) → ℝ := fun x ↦
    (1 / 3 + (σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2))) * x 0 +
      (1 / 3 - (σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2))) * x 1
  let W : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 - x 1
  have hsplit : threeSampleAncillaryAdj σ₀ σ₁ = U + fun x : Fin 3 → ℝ ↦ (1 / 3 : ℝ) * x 2 := by
    ext x; simp [threeSampleAncillaryAdj, threeSampleMean, U]; ring
  have hmU : MemLp U 2 (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
    (hm0.const_mul _).add (hm1.const_mul _)
  have hmW : MemLp W 2 (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := hm0.sub hm1
  have hind2W : IndepFun (fun x : Fin 3 → ℝ ↦ (1 / 3 : ℝ) * x 2) W
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
    (indepFun_heteroThree_pair01_2 μ σ₀ σ₁ σ₂).symm.comp
      (measurable_const_mul (1 / 3)) (measurable_fst.sub measurable_snd)
  change cov[threeSampleAncillaryAdj σ₀ σ₁, W; heteroThreeNormalMeasure μ σ₀ σ₁ σ₂] = 0
  rw [hsplit, covariance_add_left hmU (hm2.const_mul _) hmW,
    hind2W.covariance_eq_zero (hm2.const_mul _) hmW, add_zero]
  have hW_eq : W = fun x ↦ 1 * x 0 + (-1) * x 1 := by ext x; simp [W]; ring
  rw [hW_eq, covariance_linearComb_two (indepFun_heteroThree_01 μ σ₀ σ₁ σ₂) hm0 hm1,
    variance_of_hasLaw_gaussianReal_sq h0, variance_of_hasLaw_gaussianReal_sq h1]
  field_simp [hsum_ne]
  ring

/-- Three-sample heteroscedastic Gaussian variance ordering `Var(T_O) ≤ Var(T_N) ≤ Var(T)`. -/
theorem variance_threeSample_ordering (μ : ℝ) {σ₀ σ₁ σ₂ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    variance (threeSampleOptimalMean σ₀ σ₁ σ₂) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) ≤
      variance (threeSampleAncillaryAdj σ₀ σ₁) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) ∧
    variance (threeSampleAncillaryAdj σ₀ σ₁) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) ≤
      variance threeSampleMean (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
  have hsum01_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
  have hinv_pos : 0 < 1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2 := by positivity
  have hv_T : variance threeSampleMean (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) =
      (σ₀ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) / 9 := by
    have heq : threeSampleMean =
        fun x : Fin 3 → ℝ ↦ (1 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 1 + (1 / 3 : ℝ) * x 2 := by
      ext x; simp [threeSampleMean]; ring
    rw [heq, variance_heteroThree_linComb]
    ring
  have hv_TN : variance (threeSampleAncillaryAdj σ₀ σ₁) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) =
      (4 * σ₀ ^ 2 * σ₁ ^ 2 + (σ₀ ^ 2 + σ₁ ^ 2) * σ₂ ^ 2) / (9 * (σ₀ ^ 2 + σ₁ ^ 2)) := by
    have heq : threeSampleAncillaryAdj σ₀ σ₁ = fun x : Fin 3 → ℝ ↦
        (1 / 3 + (σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2))) * x 0 +
          (1 / 3 - (σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2))) * x 1 +
          (1 / 3 : ℝ) * x 2 := by
      ext x; simp [threeSampleAncillaryAdj, threeSampleMean]; ring
    rw [heq, variance_heteroThree_linComb]
    field_simp [hsum01_ne]
    ring
  have hv_TO : variance (threeSampleOptimalMean σ₀ σ₁ σ₂)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) =
      1 / (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2) := by
    let D := 1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2
    have heq : threeSampleOptimalMean σ₀ σ₁ σ₂ = fun x : Fin 3 → ℝ ↦
        (1 / (σ₀ ^ 2 * D)) * x 0 + (1 / (σ₁ ^ 2 * D)) * x 1 + (1 / (σ₂ ^ 2 * D)) * x 2 := by
      ext x; simp [threeSampleOptimalMean, D]; ring
    rw [heq, variance_heteroThree_linComb]
    dsimp only [D]
    field_simp [hσ₀.ne', hσ₁.ne', hσ₂.ne', hinv_pos.ne']
  rw [hv_TO, hv_TN, hv_T]
  refine ⟨?_, ?_⟩
  · rw [← sub_nonneg]
    have hdiff₁ : (4 * σ₀ ^ 2 * σ₁ ^ 2 + (σ₀ ^ 2 + σ₁ ^ 2) * σ₂ ^ 2) /
          (9 * (σ₀ ^ 2 + σ₁ ^ 2)) - 1 / (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2) =
        (2 * σ₀ ^ 2 * σ₁ ^ 2 - σ₀ ^ 2 * σ₂ ^ 2 - σ₁ ^ 2 * σ₂ ^ 2) ^ 2 /
          (9 * (σ₀ ^ 2 + σ₁ ^ 2) * σ₀ ^ 2 * σ₁ ^ 2 * σ₂ ^ 2 *
            (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2)) := by
      field_simp [hσ₀.ne', hσ₁.ne', hσ₂.ne', hsum01_ne, hinv_pos.ne']
      ring
    rw [hdiff₁]
    exact div_nonneg (sq_nonneg _) (by positivity)
  · rw [← sub_nonneg]
    have hdiff₂ : (σ₀ ^ 2 + σ₁ ^ 2 + σ₂ ^ 2) / 9 -
          (4 * σ₀ ^ 2 * σ₁ ^ 2 + (σ₀ ^ 2 + σ₁ ^ 2) * σ₂ ^ 2) / (9 * (σ₀ ^ 2 + σ₁ ^ 2)) =
        (σ₀ ^ 2 - σ₁ ^ 2) ^ 2 / (9 * (σ₀ ^ 2 + σ₁ ^ 2)) := by
      field_simp [hsum01_ne]; ring
    rw [hdiff₂]
    exact div_nonneg (sq_nonneg _) (by positivity)

/-- Variance-to-power dominance for unbiased Gaussian test statistics: if `T₁ ~ N(μ, v₁)` and
`T₂ ~ N(μ, v₂)` at `μ = 0` and `μ = μ₁ ≥ 0` with `0 < v₁ ≤ v₂`, then `T₁` is more powerful than
`T₂`. -/
theorem isMorePowerfulStat_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {T₁ T₂ : Ω → ℝ} {v₁ v₂ : ℝ≥0} {μ₁ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv_le : (v₁ : ℝ) ≤ (v₂ : ℝ)) (hμ₁ : 0 ≤ μ₁)
    (h10 : HasLaw T₁ (gaussianReal 0 v₁) P₀) (h11 : HasLaw T₁ (gaussianReal μ₁ v₁) P₁)
    (h20 : HasLaw T₂ (gaussianReal 0 v₂) P₀) (h21 : HasLaw T₂ (gaussianReal μ₁ v₂) P₁) :
    IsMorePowerfulStat P₀ P₁ T₁ T₂ := by
  have hv₁_pos : (0 : ℝ) < v₁ :=
    lt_of_le_of_ne v₁.coe_nonneg (fun h ↦ hv₁ (NNReal.eq h.symm))
  have hv₂_pos : (0 : ℝ) < v₂ :=
    lt_of_le_of_ne v₂.coe_nonneg (fun h ↦ hv₂ (NNReal.eq h.symm))
  set s₁ : ℝ := Real.sqrt v₁
  set s₂ : ℝ := Real.sqrt v₂
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hv₁_pos
  have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr hv₂_pos
  have hs_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt hv_le
  have hstd_map : ∀ (m : ℝ) (v : ℝ≥0),
      (gaussianReal (0 : ℝ) 1).map (fun z ↦ m + Real.sqrt v * z) = gaussianReal m v := fun m v ↦ by
    rw [gaussianReal_map_const_add_const_mul 0 1 m (Real.sqrt v), mul_zero, add_zero, mul_one]
    congr 1; exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have htail_ioi : ∀ (m : ℝ) (v : ℝ≥0) (hv : (0 : ℝ) < v) (c : ℝ),
      (gaussianReal m v).real (Ioi c) = (gaussianReal 0 1).real (Ioi ((c - m) / Real.sqrt v)) :=
    fun m v hv c ↦ by
      have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
      rw [← hstd_map m v, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
      congr 1; ext z; simp only [mem_preimage, mem_Ioi, div_lt_iff₀ hs]
      constructor <;> intro h <;> linarith
  have hici_eq_ioi : ∀ (m : ℝ) (v : ℝ≥0), v ≠ 0 → ∀ c : ℝ,
      (gaussianReal m v).real (Ici c) = (gaussianReal m v).real (Ioi c) := fun m v hv c ↦ by
    have hns : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
    have hunion : Ici c = {c} ∪ Ioi c := by ext y; simp [le_iff_eq_or_lt]
    have h0 : (gaussianReal m v).real {c} = 0 := by
      simp [measureReal_def, @measure_singleton _ _ _ hns c]
    rw [hunion, measureReal_union (by simp) measurableSet_Ioi, h0, zero_add]
  have hstrict : ∀ {a b : ℝ}, a < b →
      (gaussianReal 0 1).real (Ioi b) < (gaussianReal 0 1).real (Ioi a) := fun {a b} hab ↦ by
    have hdiff : (gaussianReal 0 1).real (Ioi a) - (gaussianReal 0 1).real (Ioi b) =
        (gaussianReal 0 1).real (Ioc a b) := by
      rw [← measureReal_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi,
        show Ioi a \ Ioi b = Ioc a b by ext x; simp]
    suffices hpos : 0 < (gaussianReal 0 1).real (Ioc a b) by linarith
    have hnn_int := setIntegral_nonneg (μ := volume) (s := Ioc a b) measurableSet_Ioc
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc a b),
      ENNReal.toReal_ofReal hnn_int,
      integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)
        (integrable_gaussianPDFReal 0 1).integrableOn]
    have hsupp : Function.support (gaussianPDFReal 0 1) = univ :=
      Set.ext fun x ↦ ⟨fun _ ↦ mem_univ x, fun _ ↦ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'⟩
    rw [hsupp, Measure.restrict_apply' measurableSet_Ioc, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hcore : ∀ C U : ℝ,
      (gaussianReal 0 v₂).real (Ioi U) ≤ (gaussianReal 0 v₁).real (Ioi C) →
      (gaussianReal μ₁ v₂).real (Ioi U) ≤ (gaussianReal μ₁ v₁).real (Ioi C) := fun C U h0 ↦ by
    rw [htail_ioi 0 v₂ hv₂_pos U, htail_ioi 0 v₁ hv₁_pos C, sub_zero, sub_zero] at h0
    have hle_z : C / s₁ ≤ U / s₂ := by
      by_contra hlt; exact not_lt_of_ge h0 (hstrict (not_le.mp hlt))
    have hshift : (C - μ₁) / s₁ ≤ (U - μ₁) / s₂ := by
      have hμ_div : μ₁ / s₂ ≤ μ₁ / s₁ := div_le_div_of_nonneg_left hμ₁ hs₁ hs_le
      rw [sub_div, sub_div]; linarith
    rw [htail_ioi μ₁ v₂ hv₂_pos U, htail_ioi μ₁ v₁ hv₁_pos C]
    exact measureReal_mono (Ioi_subset_Ioi hshift)
  have hreal_eq : ∀ {T : Ω → ℝ} {P : Measure Ω} {ν : Measure ℝ} {S : Set ℝ}
      (h : HasLaw T ν P) (hS : MeasurableSet S), P.real (T ⁻¹' S) = ν.real S :=
    fun h hS ↦ by
      rw [measureReal_def, ← Measure.map_apply_of_aemeasurable h.aemeasurable hS,
        h.map_eq, ← measureReal_def]
  refine ⟨fun C U h₀ ↦ ?_, fun C U h₀ ↦ ?_⟩
  · rw [hreal_eq h20 measurableSet_Ioi, hreal_eq h10 measurableSet_Ioi] at h₀
    rw [hreal_eq h21 measurableSet_Ioi, hreal_eq h11 measurableSet_Ioi]
    exact hcore C U h₀
  · rw [hreal_eq h20 measurableSet_Ici, hreal_eq h10 measurableSet_Ici,
      hici_eq_ioi 0 v₂ hv₂ U, hici_eq_ioi 0 v₁ hv₁ C] at h₀
    rw [hreal_eq h21 measurableSet_Ici, hreal_eq h11 measurableSet_Ici,
      hici_eq_ioi μ₁ v₂ hv₂ U, hici_eq_ioi μ₁ v₁ hv₁ C]
    exact hcore C U h₀

private lemma hasLaw_heteroTwo_linComb (μ σ₀ σ₁ a₀ a₁ : ℝ) :
    HasLaw (fun x : Fin 2 → ℝ ↦ a₀ * x 0 + a₁ * x 1)
      (gaussianReal ((a₀ + a₁) * μ) ⟨a₀ ^ 2 * σ₀ ^ 2 + a₁ ^ 2 * σ₁ ^ 2, by positivity⟩)
      (heteroTwoNormalMeasure μ σ₀ σ₁) := by
  have h0 := gaussianReal_const_mul (hasLaw_heteroTwo_coord0 μ σ₀ σ₁) a₀
  have h1 := gaussianReal_const_mul (hasLaw_heteroTwo_coord1 μ σ₀ σ₁) a₁
  have hind := (indepFun_heteroTwo_coords μ σ₀ σ₁).comp
    (measurable_const_mul a₀) (measurable_const_mul a₁)
  refine ⟨by fun_prop, (gaussianReal_add_gaussianReal_of_indepFun hind h0 h1).trans ?_⟩
  congr 1; ring

/-- For two independent heteroscedastic normal observations $X_0 \sim \mathcal{N}(\mu, \sigma_0^2)$
and $X_1 \sim \mathcal{N}(\mu, \sigma_1^2)$ with $\sigma_0, \sigma_1 > 0$ and $\mu_1 \ge 0$, the
covariance-zeroing ancillary-adjusted statistic $T + \gamma^* (X_0 - X_1)$ is more powerful than
every linear contrast adjustment $T + a (X_0 - X_1)$ (and in particular $T$ at $a = 0$). -/
theorem isMorePowerfulStat_twoSampleOpt {σ₀ σ₁ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hμ₁ : 0 ≤ μ₁) (a : ℝ) :
    IsMorePowerfulStat (heteroTwoNormalMeasure 0 σ₀ σ₁) (heteroTwoNormalMeasure μ₁ σ₀ σ₁)
      (fun x ↦ twoSampleMean x + heteroTwoOptCoeff σ₀ σ₁ * twoSampleContrast x)
      (fun x ↦ twoSampleMean x + a * twoSampleContrast x) := by
  have hlaw : ∀ (c μ : ℝ), HasLaw (fun x ↦ twoSampleMean x + c * twoSampleContrast x)
      (gaussianReal μ ⟨(1 / 2 + c) ^ 2 * σ₀ ^ 2 + (1 / 2 - c) ^ 2 * σ₁ ^ 2, by positivity⟩)
      (heteroTwoNormalMeasure μ σ₀ σ₁) := fun c μ ↦ by
    have heq : (fun x : Fin 2 → ℝ ↦ twoSampleMean x + c * twoSampleContrast x) =
        fun x ↦ (1 / 2 + c) * x 0 + (1 / 2 - c) * x 1 := by
      ext x; simp [twoSampleMean, twoSampleContrast]; ring
    rw [heq]
    have h := hasLaw_heteroTwo_linComb μ σ₀ σ₁ (1 / 2 + c) (1 / 2 - c)
    rwa [show ((1 / 2 + c) + (1 / 2 - c)) * μ = μ by ring] at h
  have hv_pos : ∀ c : ℝ, 0 < (1 / 2 + c) ^ 2 * σ₀ ^ 2 + (1 / 2 - c) ^ 2 * σ₁ ^ 2 := fun c ↦ by
    rcases le_or_gt 0 c with hc | hc
    · have h1 : 0 < 1 / 2 + c := by linarith
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos h1) (sq_pos_of_pos hσ₀))
        (by positivity)
    · have h2 : 0 < 1 / 2 - c := by linarith
      exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (sq_pos_of_pos h2) (sq_pos_of_pos hσ₁))
  have hv_ne : ∀ c : ℝ,
      (⟨(1 / 2 + c) ^ 2 * σ₀ ^ 2 + (1 / 2 - c) ^ 2 * σ₁ ^ 2, by positivity⟩ : ℝ≥0) ≠ 0 :=
    fun c h ↦ (hv_pos c).ne' (congrArg NNReal.toReal h)
  have hv_le : (1 / 2 + heteroTwoOptCoeff σ₀ σ₁) ^ 2 * σ₀ ^ 2 +
        (1 / 2 - heteroTwoOptCoeff σ₀ σ₁) ^ 2 * σ₁ ^ 2 ≤
      (1 / 2 + a) ^ 2 * σ₀ ^ 2 + (1 / 2 - a) ^ 2 * σ₁ ^ 2 := by
    have hsum_ne : σ₀ ^ 2 + σ₁ ^ 2 ≠ 0 := by positivity
    rw [← sub_nonneg]
    have hdiff : ((1 / 2 + a) ^ 2 * σ₀ ^ 2 + (1 / 2 - a) ^ 2 * σ₁ ^ 2) -
          ((1 / 2 + heteroTwoOptCoeff σ₀ σ₁) ^ 2 * σ₀ ^ 2 +
            (1 / 2 - heteroTwoOptCoeff σ₀ σ₁) ^ 2 * σ₁ ^ 2) =
        (σ₀ ^ 2 + σ₁ ^ 2) * (a - heteroTwoOptCoeff σ₀ σ₁) ^ 2 := by
      simp only [heteroTwoOptCoeff_apply]; field_simp [hsum_ne]; ring
    rw [hdiff]; positivity
  exact isMorePowerfulStat_of_hasLaw_gaussianReal (hv_ne _) (hv_ne _) hv_le hμ₁
    (hlaw _ 0) (hlaw _ μ₁) (hlaw _ 0) (hlaw _ μ₁)

private lemma hasLaw_heteroThree_linComb (μ σ₀ σ₁ σ₂ a₀ a₁ a₂ : ℝ) :
    HasLaw (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1 + a₂ * x 2)
      (gaussianReal ((a₀ + a₁ + a₂) * μ)
        ⟨a₀ ^ 2 * σ₀ ^ 2 + a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2, by positivity⟩)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
  have h0 := gaussianReal_const_mul (hasLaw_heteroThree_coord0 μ σ₀ σ₁ σ₂) a₀
  have h1 := gaussianReal_const_mul (hasLaw_heteroThree_coord1 μ σ₀ σ₁ σ₂) a₁
  have h2 := gaussianReal_const_mul (hasLaw_heteroThree_coord2 μ σ₀ σ₁ σ₂) a₂
  have hind01 := (indepFun_heteroThree_01 μ σ₀ σ₁ σ₂).comp
    (measurable_const_mul a₀) (measurable_const_mul a₁)
  have h01 : HasLaw (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1) _ _ :=
    ⟨by fun_prop, gaussianReal_add_gaussianReal_of_indepFun hind01 h0 h1⟩
  have hind01_2 : IndepFun (fun x : Fin 3 → ℝ ↦ a₀ * x 0 + a₁ * x 1)
      (fun x : Fin 3 → ℝ ↦ a₂ * x 2) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) :=
    (indepFun_heteroThree_pair01_2 μ σ₀ σ₁ σ₂).comp
      ((measurable_const_mul a₀ |>.comp measurable_fst).add
        (measurable_const_mul a₁ |>.comp measurable_snd)) (measurable_const_mul a₂)
  refine ⟨by fun_prop, (gaussianReal_add_gaussianReal_of_indepFun hind01_2 h01 h2).trans ?_⟩
  congr 1; ring

/-- Three-sample heteroscedastic Gaussian power ordering: for $\sigma_0, \sigma_1, \sigma_2 > 0$
and $\mu_1 \ge 0$, the precision-weighted mean $T_O$ is more powerful than the single-contrast
adjustment $T_N$, and $T_N$ is more powerful than the unweighted mean $T$. -/
theorem isMorePowerfulStat_threeSample_ordering {σ₀ σ₁ σ₂ μ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hμ₁ : 0 ≤ μ₁) :
    IsMorePowerfulStat (heteroThreeNormalMeasure 0 σ₀ σ₁ σ₂)
      (heteroThreeNormalMeasure μ₁ σ₀ σ₁ σ₂)
      (threeSampleOptimalMean σ₀ σ₁ σ₂) (threeSampleAncillaryAdj σ₀ σ₁) ∧
    IsMorePowerfulStat (heteroThreeNormalMeasure 0 σ₀ σ₁ σ₂)
      (heteroThreeNormalMeasure μ₁ σ₀ σ₁ σ₂)
      (threeSampleAncillaryAdj σ₀ σ₁) threeSampleMean := by
  have hlaw_of_weights : ∀ (T : (Fin 3 → ℝ) → ℝ) (a₀ a₁ a₂ : ℝ),
      T = (fun x ↦ a₀ * x 0 + a₁ * x 1 + a₂ * x 2) → a₀ + a₁ + a₂ = 1 → a₂ ≠ 0 →
      ∃ (v : ℝ≥0), v ≠ 0 ∧ (v : ℝ) = variance T (heteroThreeNormalMeasure 0 σ₀ σ₁ σ₂) ∧
        ∀ μ, HasLaw T (gaussianReal μ v) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) := by
    intro T a₀ a₁ a₂ hT hsum ha₂
    refine ⟨⟨a₀ ^ 2 * σ₀ ^ 2 + a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2, by positivity⟩, ?_, ?_, ?_⟩
    · intro h0
      have hpos : 0 < a₀ ^ 2 * σ₀ ^ 2 + a₁ ^ 2 * σ₁ ^ 2 + a₂ ^ 2 * σ₂ ^ 2 :=
        add_pos_of_nonneg_of_pos (by positivity)
          (mul_pos (sq_pos_of_ne_zero ha₂) (sq_pos_of_pos hσ₂))
      exact hpos.ne' (congrArg NNReal.toReal h0)
    · rw [hT, variance_heteroThree_linComb]; rfl
    · intro μ; rw [hT]
      have h := hasLaw_heteroThree_linComb μ σ₀ σ₁ σ₂ a₀ a₁ a₂
      rwa [hsum, one_mul] at h
  let D := 1 / σ₀ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2
  have hD_pos : 0 < D := by positivity
  obtain ⟨vO, hvO_ne, hvO_eq, hlawO⟩ := hlaw_of_weights (threeSampleOptimalMean σ₀ σ₁ σ₂)
    (1 / (σ₀ ^ 2 * D)) (1 / (σ₁ ^ 2 * D)) (1 / (σ₂ ^ 2 * D))
    (by ext x; simp [threeSampleOptimalMean, D]; ring)
    (by dsimp [D]; field_simp [hσ₀.ne', hσ₁.ne', hσ₂.ne', hD_pos.ne'])
    (one_div_ne_zero (mul_ne_zero (sq_pos_of_pos hσ₂).ne' hD_pos.ne'))
  obtain ⟨vN, hvN_ne, hvN_eq, hlawN⟩ := hlaw_of_weights (threeSampleAncillaryAdj σ₀ σ₁)
    (1 / 3 + (σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2)))
    (1 / 3 - (σ₁ ^ 2 - σ₀ ^ 2) / (3 * (σ₀ ^ 2 + σ₁ ^ 2))) (1 / 3)
    (by ext x; simp [threeSampleAncillaryAdj, threeSampleMean]; ring)
    (by ring) (by norm_num)
  obtain ⟨vT, hvT_ne, hvT_eq, hlawT⟩ := hlaw_of_weights threeSampleMean
    (1 / 3) (1 / 3) (1 / 3)
    (by ext x; simp [threeSampleMean]; ring) (by ring) (by norm_num)
  obtain ⟨hle1, hle2⟩ := variance_threeSample_ordering 0 hσ₀ hσ₁ hσ₂
  rw [← hvO_eq, ← hvN_eq] at hle1
  rw [← hvN_eq, ← hvT_eq] at hle2
  exact ⟨isMorePowerfulStat_of_hasLaw_gaussianReal hvO_ne hvN_ne hle1 hμ₁
      (hlawO 0) (hlawO μ₁) (hlawN 0) (hlawN μ₁),
    isMorePowerfulStat_of_hasLaw_gaussianReal hvN_ne hvT_ne hle2 hμ₁
      (hlawN 0) (hlawN μ₁) (hlawT 0) (hlawT μ₁)⟩

end AncillaryExamples

end Papers.arxiv_2303_07986
