module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.GaussianProductBivariate
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2308_13740.BlockMatrix
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2308_13740.GaussianRegularization
import Papers.arxiv_2308_13740.GaussianTilt

/-!
# Two-Sided Trivariate Gaussian Product Inequality: Proposition 1.6 (`arXiv:2308.13740`)

This module formalizes Proposition 1.6 (`th-3`, eq. `(1.14)`) of Qian-Qian Zhou, Han Zhao,
Ze-Chun Hu, and Renming Song, *Some new results on Gaussian product inequalities*
(`main.tex`, `arXiv:2308.13740`):

* `Papers.arxiv_2308_13740.proposition_1_6`: for any centered `ℝ³`-valued Gaussian random vector
  `X`, `α₁ ∈ (0, 1)`, and `α₂, α₃ > 0`,
  `(1 - ρ₀₁²)^{α₂/2} (1 - ρ₀₂²)^{α₃/2} 𝔼[|X₀|^{-α₁}] 𝔼[|X₁|^{α₂}] 𝔼[|X₂|^{α₃}] ≤`
  `𝔼[|X₀|^{-α₁} |X₁|^{α₂} |X₂|^{α₃}] ≤`
  `bivariateGaussianMomentBound α₂ α₃ * 𝔼[|X₀|^{-α₁}] 𝔼[|X₁|^{α₂}] 𝔼[|X₂|^{α₃}]`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Real RealInnerProductSpace Matrix

namespace Papers.arxiv_2308_13740

/-! ### Proposition 1.6 (`th-3`, eq. `(1.14)`) -/

private lemma prop16_tilt_bounds_posDef
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) (hdiag : ∀ i : Fin 3, S i i = 1)
    {a α₂ α₃ : ℝ} (ha : 0 ≤ a) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) :
    (1 - (S 0 1) ^ 2) ^ (α₂ / 2) * (1 - (S 0 2) ^ 2) ^ (α₃ / 2) *
        (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) *
        (1 + 2 * a) ^ (-(1 : ℝ) / 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-(a * (x 0) ^ 2)) * (|x 1| ^ α₂ * |x 2| ^ α₃)
        ∂multivariateGaussian 0 S ∧
    ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-(a * (x 0) ^ 2)) * (|x 1| ^ α₂ * |x 2| ^ α₃)
        ∂multivariateGaussian 0 S ≤
      bivariateGaussianMomentBound α₂ α₃ *
        (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) *
        (1 + 2 * a) ^ (-(1 : ℝ) / 2) := by
  let d : Fin 3 → ℝ := Fin.cons a (fun _ : Fin 2 ↦ (0 : ℝ))
  have hd : ∀ i : Fin 3, 0 ≤ d i := fun i ↦ Fin.cases ha (fun _ ↦ le_rfl) i
  have htilt := integral_exp_neg_quad_mul_multivariateGaussian hS hd
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 1| ^ α₂ * |x 2| ^ α₃)
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 3), ∑ i : Fin 3, d i * (x i) ^ 2 = a * (x 0) ^ 2
    from fun x ↦ by simp [d, Fin.sum_univ_succ]] at htilt
  rw [htilt, det_one_add_two_smul_cons_zero S (hdiag 0) a]
  let St : Matrix (Fin 3) (Fin 3) ℝ := (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹
  have hSt : St.PosDef := posDef_inv_add_two_smul_diagonal_inv hS hd
  let St₂ : Matrix (Fin 2) (Fin 2) ℝ := St.submatrix Fin.succ Fin.succ
  have hSt₂ : St₂.PosSemidef := hSt.posSemidef.submatrix Fin.succ
  have hproj :
      ∫ y : EuclideanSpace ℝ (Fin 3), |y 1| ^ α₂ * |y 2| ^ α₃ ∂multivariateGaussian 0 St =
        ∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ α₂ * |z 1| ^ α₃ ∂multivariateGaussian 0 St₂ := by
    have hf : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0| ^ α₂ * |z 1| ^ α₃) :=
      (continuous_eval_abs_rpow (0 : Fin 2) hα₂.le).mul
        (continuous_eval_abs_rpow (1 : Fin 2) hα₃.le)
    rw [← map_submatrix_multivariateGaussian (Fin.succ : Fin 2 → Fin 3) hSt.posSemidef,
      integral_map (continuous_submatrix_toLp (Fin.succ : Fin 2 → Fin 3)).measurable.aemeasurable
        hf.aestronglyMeasurable]; rfl
  have hlo2 := integral_abs_rpow_mul_ge_mul_multivariateGaussian hSt₂ hα₂.le hα₃.le
  have hhi2 := integral_abs_rpow_mul_le_bound_multivariateGaussian hSt₂ hα₂.le hα₃.le
  rw [integral_eval_abs_rpow_multivariateGaussian_of_pos hSt₂ 0 hα₂,
    integral_eval_abs_rpow_multivariateGaussian_of_pos hSt₂ 1 hα₃] at hlo2 hhi2
  have hbd1 := tilt_cov_lowerRight_diag_bounds hS (hdiag 0) ha (i := (0 : Fin 2)) (hdiag 1)
  have hbd2 := tilt_cov_lowerRight_diag_bounds hS (hdiag 0) ha (i := (1 : Fin 2)) (hdiag 2)
  have hi2 : 0 ≤ ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hi3 : 0 ≤ ∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hdet_nn : 0 ≤ (1 + 2 * a) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have h01 : Fin.succ (0 : Fin 2) = 1 ∧ Fin.succ (1 : Fin 2) = 2 := ⟨rfl, rfl⟩
  rw [h01.1] at hbd1
  rw [h01.2] at hbd2
  constructor
  · have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul
        (Real.rpow_le_rpow (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 1
          (hdiag 0) (hdiag 1)) hbd1.1 (by positivity : (0 : ℝ) ≤ α₂ / 2))
        (Real.rpow_le_rpow (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 2
          (hdiag 0) (hdiag 2)) hbd2.1 (by positivity : (0 : ℝ) ≤ α₃ / 2))
        (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 2
          (hdiag 0) (hdiag 2)) _) (Real.rpow_nonneg hSt.diag_pos.le _))
      (mul_nonneg hi2 hi3)
    have hstep : (1 - (S 0 1) ^ 2) ^ (α₂ / 2) * (1 - (S 0 2) ^ 2) ^ (α₃ / 2) *
        (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) ≤
        ∫ y : EuclideanSpace ℝ (Fin 3), |y 1| ^ α₂ * |y 2| ^ α₃ ∂multivariateGaussian 0 St := by
      rw [hproj]
      calc (1 - (S 0 1) ^ 2) ^ (α₂ / 2) * (1 - (S 0 2) ^ 2) ^ (α₃ / 2) *
            (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1)
          = (1 - (S 0 1) ^ 2) ^ (α₂ / 2) * (1 - (S 0 2) ^ 2) ^ (α₃ / 2) *
              ((∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
                (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1)) := by ring
        _ ≤ (St 1 1) ^ (α₂ / 2) * (St 2 2) ^ (α₃ / 2) *
              ((∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
                (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1)) := hmul
        _ = ((St₂ 0 0) ^ (α₂ / 2) * ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
              ((St₂ 1 1) ^ (α₃ / 2) * ∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) := by
            simp only [St₂, Matrix.submatrix_apply, h01.1, h01.2]; ring
        _ ≤ _ := hlo2
    rw [mul_comm ((1 + 2 * a) ^ (-(1 : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_right hstep hdet_nn
  · have hp : (St 1 1) ^ (α₂ / 2) * (St 2 2) ^ (α₃ / 2) ≤ 1 := by
      simpa using mul_le_mul
        (by simpa using Real.rpow_le_rpow hSt.diag_pos.le hbd1.2 (by positivity : 0 ≤ α₂ / 2))
        (by simpa using Real.rpow_le_rpow hSt.diag_pos.le hbd2.2 (by positivity : 0 ≤ α₃ / 2))
        (Real.rpow_nonneg hSt.diag_pos.le _) zero_le_one
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (mul_nonneg hi2 hi3))
      (bivariateGaussianMomentBound_pos (α₁ := α₂) (α₂ := α₃)
        (by linarith) (by linarith) (by linarith)).le
    have hstep : ∫ y : EuclideanSpace ℝ (Fin 3), |y 1| ^ α₂ * |y 2| ^ α₃
        ∂multivariateGaussian 0 St ≤ bivariateGaussianMomentBound α₂ α₃ *
          (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) := by
      rw [hproj]
      calc ∫ z : EuclideanSpace ℝ (Fin 2), |z 0| ^ α₂ * |z 1| ^ α₃ ∂multivariateGaussian 0 St₂
          ≤ bivariateGaussianMomentBound α₂ α₃ *
              ((St₂ 0 0) ^ (α₂ / 2) * ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
              ((St₂ 1 1) ^ (α₃ / 2) * ∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) := hhi2
        _ = bivariateGaussianMomentBound α₂ α₃ *
              ((St 1 1) ^ (α₂ / 2) * (St 2 2) ^ (α₃ / 2) *
                ((∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
                  (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1))) := by
            simp only [St₂, Matrix.submatrix_apply, h01.1, h01.2]; ring
        _ ≤ bivariateGaussianMomentBound α₂ α₃ *
              (1 * ((∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
                (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1))) := hmul
        _ = bivariateGaussianMomentBound α₂ α₃ *
              (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) *
              (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) := by ring
    rw [mul_comm ((1 + 2 * a) ^ (-(1 : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_right hstep hdet_nn

private lemma prop16_poly_growth {α₂ α₃ : ℝ} (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) :
    ∃ (C : ℝ) (k : ℕ), ∀ x : EuclideanSpace ℝ (Fin 3),
      |(|x 1| ^ α₂ * |x 2| ^ α₃)| ≤ C * (1 + ‖x‖) ^ k :=
  poly_growth_of_rpow_bound (β := α₂ + α₃)
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    fun x ↦ by
      rw [Real.rpow_add (by positivity)]
      exact mul_le_mul (abs_rpow_le_one_add_norm x 1 hα₂.le) (abs_rpow_le_one_add_norm x 2 hα₃.le)
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by positivity) _)

private lemma prop16_tilt_bounds_posSemidef
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i : Fin 3, S i i = 1)
    {a α₂ α₃ : ℝ} (ha : 0 < a) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) :
    (1 - (S 0 1) ^ 2) ^ (α₂ / 2) * (1 - (S 0 2) ^ 2) ^ (α₃ / 2) *
        (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) *
        (1 + 2 * a) ^ (-(1 : ℝ) / 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-(a * (x 0) ^ 2)) * (|x 1| ^ α₂ * |x 2| ^ α₃)
        ∂multivariateGaussian 0 S ∧
    ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-(a * (x 0) ^ 2)) * (|x 1| ^ α₂ * |x 2| ^ α₃)
        ∂multivariateGaussian 0 S ≤
      bivariateGaussianMomentBound α₂ α₃ *
        (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1) *
        (1 + 2 * a) ^ (-(1 : ℝ) / 2) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ |x 1| ^ α₂ * |x 2| ^ α₃
  have hg_cont : Continuous g :=
    (continuous_eval_abs_rpow (1 : Fin 3) hα₂.le).mul
      (continuous_eval_abs_rpow (2 : Fin 3) hα₃.le)
  have hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 3),
      g (t • y) = t ^ (α₂ + α₃) * g y := fun {t} ht y ↦ by
    have hadd : t ^ α₂ * t ^ α₃ = t ^ (α₂ + α₃) := (Real.rpow_add ht _ _).symm
    simp only [g, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht,
      Real.mul_rpow ht.le (abs_nonneg _)]
    rw [← hadd]; ring
  let d : Fin 3 → ℝ := Fin.cons a (fun _ : Fin 2 ↦ (0 : ℝ))
  have hlim_mid := tendsto_integral_exp_neg_quad_mul_regCov hS
    (d := d) (fun i ↦ Fin.cases ha.le (fun _ ↦ le_rfl) i)
    hg_cont (prop16_poly_growth hα₂ hα₃) hg_hom
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 3), ∑ i : Fin 3, d i * (x i) ^ 2 = a * (x 0) ^ 2
    from fun x ↦ by simp [d, Fin.sum_univ_succ],
    show ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin 3)),
      ∑ i : Fin 3, (regScale m * d i) * (y i) ^ 2 = (regScale m * a) * (y 0) ^ 2 from
    fun m y ↦ by simp [d, Fin.sum_univ_succ]] at hlim_mid
  let I : ℝ := (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) * (∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1)
  have hbounds_m : ∀ m : ℕ,
      (1 - ((regScale m)⁻¹ * S 0 1) ^ 2) ^ (α₂ / 2) *
          (1 - ((regScale m)⁻¹ * S 0 2) ^ 2) ^ (α₃ / 2) * I *
          (1 + 2 * (regScale m * a)) ^ (-(1 : ℝ) / 2) ≤
        ∫ y : EuclideanSpace ℝ (Fin 3), Real.exp (-((regScale m * a) * (y 0) ^ 2)) * g y
          ∂multivariateGaussian 0 (regCov S m) ∧
      ∫ y : EuclideanSpace ℝ (Fin 3), Real.exp (-((regScale m * a) * (y 0) ^ 2)) * g y
          ∂multivariateGaussian 0 (regCov S m) ≤
        bivariateGaussianMomentBound α₂ α₃ * I *
          (1 + 2 * (regScale m * a)) ^ (-(1 : ℝ) / 2) := fun m ↦ by
    obtain ⟨hlo, hhi⟩ := prop16_tilt_bounds_posDef (regCov_posDef hS m)
      (fun i ↦ regCov_diag (hdiag i) m) (mul_nonneg (regScale_pos m).le ha.le) hα₂ hα₃
    rw [regCov_off_diag S m (by decide : (0 : Fin 3) ≠ 1),
      regCov_off_diag S m (by decide : (0 : Fin 3) ≠ 2)] at hlo
    dsimp only [I, g]; exact ⟨by linarith, by linarith⟩
  have hdet_lim := tendsto_one_add_two_regScale_rpow_neg_half ha.le
  have hlo_fin := le_of_tendsto_of_tendsto
    ((((tendsto_one_sub_regScale_inv_sq_rpow (S 0 1) (by positivity)).mul
      (tendsto_one_sub_regScale_inv_sq_rpow (S 0 2) (by positivity))).mul_const I).mul hdet_lim)
    hlim_mid (.of_forall fun m ↦ (hbounds_m m).1)
  have hhi_fin := le_of_tendsto_of_tendsto hlim_mid (tendsto_const_nhds.mul hdet_lim)
    (.of_forall fun m ↦ (hbounds_m m).2)
  dsimp only [I, g] at hlo_fin hhi_fin; exact ⟨by linarith, by linarith⟩

private lemma prop16_multivariateGaussian_unit
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i : Fin 3, S i i = 1)
    {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) :
    (1 - (S 0 1) ^ 2) ^ (α₂ / 2) * (1 - (S 0 2) ^ 2) ^ (α₃ / 2) *
        (∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 3), |x 1| ^ α₂ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 3), |x 2| ^ α₃ ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 3),
        |x 0| ^ (-α₁) * |x 1| ^ α₂ * |x 2| ^ α₃ ∂multivariateGaussian 0 S ∧
    ∫ x : EuclideanSpace ℝ (Fin 3),
        |x 0| ^ (-α₁) * |x 1| ^ α₂ * |x 2| ^ α₃ ∂multivariateGaussian 0 S ≤
      bivariateGaussianMomentBound α₂ α₃ *
        (∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 3), |x 1| ^ α₂ ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 3), |x 2| ^ α₃ ∂multivariateGaussian 0 S) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ |x 1| ^ α₂ * |x 2| ^ α₃
  have hg_cont : Continuous g :=
    (continuous_eval_abs_rpow (1 : Fin 3) hα₂.le).mul
      (continuous_eval_abs_rpow (2 : Fin 3) hα₃.le)
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hg_int : Integrable g (multivariateGaussian 0 S) :=
    integrable_of_poly_growth _ hg_cont (prop16_poly_growth hα₂ hα₃)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 0| ^ (-α₁) * g x)
      (multivariateGaussian 0 S) :=
    (integrable_abs_rpow_neg_mul_prod_abs_rpow hS (by rw [hdiag 0]; norm_num) hα₁
      (β := ![α₂, α₃]) (fun i ↦ by fin_cases i <;> simp [hα₂.le, hα₃.le])).congr
      (.of_forall fun x ↦ by simp [g, Fin.prod_univ_two])
  have hi2 : 0 ≤ ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hi3 : 0 ≤ ∫ u : ℝ, |u| ^ α₃ ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hlo := tonelli_single_neg_lower hS (hdiag 0) hα₁ hg_cont.measurable hg_nn hg_int hint
    (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS 0 1 (hdiag 0) (hdiag 1)) _)
      (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS 0 2 (hdiag 0) (hdiag 2)) _))
      hi2) hi3)
    (fun {a} ha ↦ (prop16_tilt_bounds_posSemidef hS hdiag ha hα₂ hα₃).1)
  have hhi := tonelli_single_neg_upper hS (hdiag 0) hα₁ hg_cont.measurable hg_nn hg_int hint
    (mul_nonneg (mul_nonneg
      (bivariateGaussianMomentBound_pos (by linarith) (by linarith) (by linarith)).le hi2) hi3)
    (fun {a} ha ↦ (prop16_tilt_bounds_posSemidef hS hdiag ha hα₂ hα₃).2)
  rw [integral_eval_abs_rpow_multivariateGaussian_unit hS (hdiag 1) (by linarith),
    integral_eval_abs_rpow_multivariateGaussian_unit hS (hdiag 2) (by linarith),
    show (∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) * |x 1| ^ α₂ * |x 2| ^ α₃
        ∂multivariateGaussian 0 S) =
      ∫ x : EuclideanSpace ℝ (Fin 3), |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S from
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only [g]; ring)]
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 1.6** (`th-3`, eq. `(1.14)` in `main.tex`):
for any centered `ℝ³`-valued Gaussian random vector `X`, any `α₁ ∈ (0, 1)`, and any `α₂, α₃ > 0`,
`(1 - ρ₀₁²)^{α₂/2} (1 - ρ₀₂²)^{α₃/2} 𝔼[|X₀|^{-α₁}] 𝔼[|X₁|^{α₂}] 𝔼[|X₂|^{α₃}]
  ≤ 𝔼[|X₀|^{-α₁} |X₁|^{α₂} |X₂|^{α₃}]
  ≤ C_{α₂, α₃} 𝔼[|X₀|^{-α₁}] 𝔼[|X₁|^{α₂}] 𝔼[|X₂|^{α₃}]`,
where `C_{α₂, α₃} = ProbabilityTheory.bivariateGaussianMomentBound α₂ α₃`. -/
theorem proposition_1_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 3)} (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) :
    (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) ^ (α₂ / 2) *
        (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 2) P) ^ 2) ^ (α₃ / 2) *
        (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P) ≤
      ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ α₂ * |X ω 2| ^ α₃ ∂P ∧
    ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ α₂ * |X ω 2| ^ α₃ ∂P ≤
      ProbabilityTheory.bivariateGaussianMomentBound α₂ α₃ *
        (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) * (∫ ω, |X ω 2| ^ α₃ ∂P) := by
  let β : Fin 3 → ℝ := ![-α₁, α₂, α₃]
  have hprod3 : ∀ f : Fin 3 → ℝ,
      ∏ i : Fin 3, f i ^ β i = f 0 ^ (-α₁) * f 1 ^ α₂ * f 2 ^ α₃ := fun f ↦ by
    simp [Fin.prod_univ_three, β, mul_assoc]
  by_cases hvar : ∀ i : Fin 3, 0 < Var[fun ω ↦ X ω i; P]
  · obtain ⟨hZ, _, _, hZ_cov, _⟩ := standardizeGaussian hX hmean hvar
    set S := TauCeti.covMatrix (P.map (stdCoord X P))
    have hS : S.PosSemidef := covMatrix_posSemidef hZ
    have hdiag : ∀ i : Fin 3, S i i = 1 := fun i ↦ by
      rw [hZ_cov i i]
      exact pearsonCorr_self (hX.map (EuclideanSpace.proj i)).memLp_two (hvar i)
    obtain ⟨hlo_u, hhi_u⟩ := prop16_multivariateGaussian_unit hS hdiag hα₁ hα₂ hα₃
    rw [hZ_cov 0 1, hZ_cov 0 2] at hlo_u
    rw [integral_abs_rpow_coord_stdCoord hX hmean hvar 0 (-α₁),
      integral_abs_rpow_coord_stdCoord hX hmean hvar 1 α₂,
      integral_abs_rpow_coord_stdCoord hX hmean hvar 2 α₃]
    have hjoint := integral_abs_rpow_prod_stdCoord hX hmean hvar β
    simp_rw [hprod3] at hjoint
    rw [hjoint]
    have hscale_nn : 0 ≤ (√Var[fun ω ↦ X ω 0; P]) ^ (-α₁) *
        (√Var[fun ω ↦ X ω 1; P]) ^ α₂ * (√Var[fun ω ↦ X ω 2; P]) ^ α₃ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hlo_s := mul_le_mul_of_nonneg_left hlo_u hscale_nn
    have hhi_s := mul_le_mul_of_nonneg_left hhi_u hscale_nn
    exact ⟨by linarith, by linarith⟩
  · push Not at hvar; rcases hvar with ⟨i, hi⟩
    have hae := ae_coord_eq_zero_of_var_zero hX hmean (le_antisymm hi (variance_nonneg _ P))
    have hβ_ne : β i ≠ 0 := by fin_cases i <;> [exact neg_ne_zero.mpr hα₁.1.ne'; exact hα₂.ne';
      exact hα₃.ne']
    have hjoint0 := integral_prod_eq_zero_of_ae_coord_zero hae hβ_ne
    simp_rw [hprod3] at hjoint0; rw [hjoint0]
    have hmarg0 : ∫ ω, |X ω i| ^ β i ∂P = 0 := by
      rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω, abs_zero, Real.zero_rpow hβ_ne]),
        integral_zero]
    fin_cases i <;> simp_all [β]

end Papers.arxiv_2308_13740
