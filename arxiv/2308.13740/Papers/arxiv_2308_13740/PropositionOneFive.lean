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

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2308_13740.BlockMatrix
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Probability.Moments.GaussianProductBivariate
import PaperLib.Probability.Moments.GaussianProductTrivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2308_13740.GaussianRegularization
import Papers.arxiv_2308_13740.GaussianTilt

/-!
# Four-Dimensional Even-Power Gaussian Product Inequality: Proposition 1.5 (`arXiv:2308.13740`)

This module formalizes Proposition 1.5 (`co-1`, eq. `(1.13)`) of Qian-Qian Zhou, Han Zhao,
Ze-Chun Hu, and Renming Song, *Some new results on Gaussian product inequalities*
(`main.tex`, `arXiv:2308.13740`), together with its
zero-correlation corollary:

* `Papers.arxiv_2308_13740.proposition_1_5_two_mul`: mixed negative-positive Gaussian product
  lower bound in dimension `4` with exponent `-α₁` (`α₁ ∈ (0, 1)`) and positive even exponents
  `2 * m₂, 2 * m₃, 2 * m₄`.
* `Papers.arxiv_2308_13740.proposition_1_5`: statement for arbitrary positive even integers
  `α₂, α₃, α₄`.
* `Papers.arxiv_2308_13740.proposition_1_5_zero_corr`: specialization when `X₀` is
  uncorrelated with `(X₁, X₂, X₃)`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Real RealInnerProductSpace Matrix

namespace Papers.arxiv_2308_13740

/-! ### Proposition 1.5 (`co-1`, eq. `(1.13)`) -/

private lemma prop15_tilt_bound_posDef
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) (hdiag : ∀ i : Fin 4, S i i = 1)
    {a : ℝ} (ha : 0 ≤ a) (m₂ m₃ m₄ : ℕ) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) :
    (1 - (S 0 1) ^ 2) ^ (m₂ : ℝ) * (1 - (S 0 2) ^ 2) ^ (m₃ : ℝ) *
        (1 - (S 0 3) ^ 2) ^ (m₄ : ℝ) *
        (∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (1 + 2 * a) ^ (-(1 : ℝ) / 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-(a * (x 0) ^ 2)) *
          (|x 1| ^ ((2 * m₂ : ℕ) : ℝ) * |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ))
        ∂multivariateGaussian 0 S := by
  let d : Fin 4 → ℝ := Fin.cons a (fun _ : Fin 3 ↦ (0 : ℝ))
  have hd : ∀ i : Fin 4, 0 ≤ d i := fun i ↦ Fin.cases ha (fun _ ↦ le_rfl) i
  have htilt := integral_exp_neg_quad_mul_multivariateGaussian hS hd
    (fun x : EuclideanSpace ℝ (Fin 4) ↦
      |x 1| ^ ((2 * m₂ : ℕ) : ℝ) * |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ))
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 4), ∑ i : Fin 4, d i * (x i) ^ 2 = a * (x 0) ^ 2
    from fun x ↦ by simp [d, Fin.sum_univ_succ]] at htilt
  rw [htilt, det_one_add_two_smul_cons_zero S (hdiag 0) a]
  let St : Matrix (Fin 4) (Fin 4) ℝ := (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹
  have hSt : St.PosDef := posDef_inv_add_two_smul_diagonal_inv hS hd
  let St₃ : Matrix (Fin 3) (Fin 3) ℝ := St.submatrix Fin.succ Fin.succ
  have heven : ∀ (y : ℝ) (m : ℕ), |y| ^ ((2 * m : ℕ) : ℝ) = y ^ (2 * m) := fun y m ↦ by
    rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hproj :
      ∫ y : EuclideanSpace ℝ (Fin 4),
          |y 1| ^ ((2 * m₂ : ℕ) : ℝ) * |y 2| ^ ((2 * m₃ : ℕ) : ℝ) * |y 3| ^ ((2 * m₄ : ℕ) : ℝ)
          ∂multivariateGaussian 0 St =
        ∫ z : EuclideanSpace ℝ (Fin 3),
          (z 0) ^ (2 * m₂) * (z 1) ^ (2 * m₃) * (z 2) ^ (2 * m₄) ∂multivariateGaussian 0 St₃ := by
    rw [← map_submatrix_multivariateGaussian (Fin.succ : Fin 3 → Fin 4) hSt.posSemidef,
      integral_map (continuous_submatrix_toLp (Fin.succ : Fin 3 → Fin 4)).measurable.aemeasurable
        (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (z 0) ^ (2 * m₂) * (z 1) ^ (2 * m₃) * (z 2) ^ (2 * m₄))).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [heven]; rfl)
  have hgpi := integral_pow_two_mul_three_ge_prod_multivariateGaussian
    (hSt.posSemidef.submatrix Fin.succ) m₂ m₃ m₄
  have hmarg : ∀ (j : Fin 3) (m : ℕ), 0 < m →
      ∫ z : EuclideanSpace ℝ (Fin 3), (z j) ^ (2 * m) ∂multivariateGaussian 0 St₃ =
        (St j.succ j.succ) ^ (m : ℝ) *
          ∫ u : ℝ, |u| ^ ((2 * m : ℕ) : ℝ) ∂gaussianReal 0 1 := fun j m hm ↦ by
    rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z j) ^ (2 * m)) =
        fun z ↦ |z j| ^ ((2 * m : ℕ) : ℝ) from funext fun z ↦ (heven (z j) m).symm,
      integral_eval_abs_rpow_multivariateGaussian_of_pos
        (hSt.posSemidef.submatrix Fin.succ) j (by positivity),
      show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring]; rfl
  rw [hmarg 0 m₂ hm₂, hmarg 1 m₃ hm₃, hmarg 2 m₄ hm₄] at hgpi
  have hb : ∀ (j : Fin 3) (m : ℕ),
      (1 - (S 0 j.succ) ^ 2) ^ (m : ℝ) ≤ (St j.succ j.succ) ^ (m : ℝ) := fun j m ↦
    Real.rpow_le_rpow
      (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 j.succ (hdiag 0) (hdiag j.succ))
      (tilt_cov_lowerRight_diag_bounds hS (hdiag 0) ha (i := j) (hdiag j.succ)).1
      (Nat.cast_nonneg _)
  have hp123 := mul_le_mul
    (mul_le_mul (hb 0 m₂) (hb 1 m₃) (Real.rpow_nonneg
      (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 2 (hdiag 0) (hdiag 2)) _)
      (Real.rpow_nonneg hSt.diag_pos.le _))
    (hb 2 m₄) (Real.rpow_nonneg
      (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 3 (hdiag 0) (hdiag 3)) _)
    (mul_nonneg (Real.rpow_nonneg hSt.diag_pos.le _) (Real.rpow_nonneg hSt.diag_pos.le _))
  have hi_nn : ∀ k : ℕ, 0 ≤ ∫ u : ℝ, |u| ^ (k : ℝ) ∂gaussianReal 0 1 := fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmul := mul_le_mul_of_nonneg_right hp123
    (mul_nonneg (mul_nonneg (hi_nn (2 * m₂)) (hi_nn (2 * m₃))) (hi_nn (2 * m₄)))
  have h012 : Fin.succ (0 : Fin 3) = 1 ∧ Fin.succ (1 : Fin 3) = 2 ∧
      Fin.succ (2 : Fin 3) = 3 := ⟨rfl, rfl, rfl⟩
  rw [h012.1, h012.2.1, h012.2.2] at hmul
  have hstep : (1 - (S 0 1) ^ 2) ^ (m₂ : ℝ) * (1 - (S 0 2) ^ 2) ^ (m₃ : ℝ) *
        (1 - (S 0 3) ^ 2) ^ (m₄ : ℝ) *
        (∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1) ≤
      ∫ y : EuclideanSpace ℝ (Fin 4),
        |y 1| ^ ((2 * m₂ : ℕ) : ℝ) * |y 2| ^ ((2 * m₃ : ℕ) : ℝ) * |y 3| ^ ((2 * m₄ : ℕ) : ℝ)
        ∂multivariateGaussian 0 St := by
    rw [hproj]
    calc (1 - (S 0 1) ^ 2) ^ (m₂ : ℝ) * (1 - (S 0 2) ^ 2) ^ (m₃ : ℝ) *
          (1 - (S 0 3) ^ 2) ^ (m₄ : ℝ) *
          (∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
          (∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
          (∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1)
        = (1 - (S 0 1) ^ 2) ^ (m₂ : ℝ) * (1 - (S 0 2) ^ 2) ^ (m₃ : ℝ) *
            (1 - (S 0 3) ^ 2) ^ (m₄ : ℝ) *
            (((∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
              ∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
              ∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1) := by ring
      _ ≤ (St 1 1) ^ (m₂ : ℝ) * (St 2 2) ^ (m₃ : ℝ) * (St 3 3) ^ (m₄ : ℝ) *
            (((∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
              ∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
              ∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1) := hmul
      _ = (St (Fin.succ 0) (Fin.succ 0) ^ (m₂ : ℝ) *
            ∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
            (St (Fin.succ 1) (Fin.succ 1) ^ (m₃ : ℝ) *
              ∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
            (St (Fin.succ 2) (Fin.succ 2) ^ (m₄ : ℝ) *
              ∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1) := by
          rw [h012.1, h012.2.1, h012.2.2]; ring
      _ ≤ _ := hgpi
  rw [mul_comm ((1 + 2 * a) ^ (-(1 : ℝ) / 2))]
  exact mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg (by linarith) _)

private lemma prop15_poly_growth (m₂ m₃ m₄ : ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ x : EuclideanSpace ℝ (Fin 4),
      |(|x 1| ^ ((2 * m₂ : ℕ) : ℝ) * |x 2| ^ ((2 * m₃ : ℕ) : ℝ) *
        |x 3| ^ ((2 * m₄ : ℕ) : ℝ))| ≤ C * (1 + ‖x‖) ^ k :=
  poly_growth_of_rpow_bound (β := ((2 * m₂ : ℕ) : ℝ) + ((2 * m₃ : ℕ) : ℝ) + ((2 * m₄ : ℕ) : ℝ))
    (fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))
    fun x ↦ by
      rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      exact mul_le_mul (mul_le_mul (abs_rpow_le_one_add_norm x 1 (Nat.cast_nonneg _))
          (abs_rpow_le_one_add_norm x 2 (Nat.cast_nonneg _))
          (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by positivity) _))
        (abs_rpow_le_one_add_norm x 3 (Nat.cast_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)

private lemma prop15_tilt_bound_posSemidef
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i : Fin 4, S i i = 1)
    {a : ℝ} (ha : 0 < a) (m₂ m₃ m₄ : ℕ) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) :
    (1 - (S 0 1) ^ 2) ^ (m₂ : ℝ) * (1 - (S 0 2) ^ 2) ^ (m₃ : ℝ) *
        (1 - (S 0 3) ^ 2) ^ (m₄ : ℝ) *
        (∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1) *
        (1 + 2 * a) ^ (-(1 : ℝ) / 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-(a * (x 0) ^ 2)) *
          (|x 1| ^ ((2 * m₂ : ℕ) : ℝ) * |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ))
        ∂multivariateGaussian 0 S := by
  let g : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
    |x 1| ^ ((2 * m₂ : ℕ) : ℝ) * |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ)
  have hg_cont : Continuous g :=
    ((continuous_eval_abs_rpow (1 : Fin 4) (Nat.cast_nonneg _)).mul
      (continuous_eval_abs_rpow (2 : Fin 4) (Nat.cast_nonneg _))).mul
      (continuous_eval_abs_rpow (3 : Fin 4) (Nat.cast_nonneg _))
  have hg_hom : ∀ {t : ℝ}, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 4),
      g (t • y) = t ^ (((2 * m₂ : ℕ) : ℝ) + ((2 * m₃ : ℕ) : ℝ) + ((2 * m₄ : ℕ) : ℝ)) * g y :=
    fun {t} ht y ↦ by
      have hadd : t ^ ((2 * m₂ : ℕ) : ℝ) * t ^ ((2 * m₃ : ℕ) : ℝ) * t ^ ((2 * m₄ : ℕ) : ℝ) =
          t ^ (((2 * m₂ : ℕ) : ℝ) + ((2 * m₃ : ℕ) : ℝ) + ((2 * m₄ : ℕ) : ℝ)) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      simp only [g, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht,
        Real.mul_rpow ht.le (abs_nonneg _)]
      rw [← hadd]; ring
  let d : Fin 4 → ℝ := Fin.cons a (fun _ : Fin 3 ↦ (0 : ℝ))
  have hlim_rhs := tendsto_integral_exp_neg_quad_mul_regCov hS
    (d := d) (fun i ↦ Fin.cases ha.le (fun _ ↦ le_rfl) i)
    hg_cont (prop15_poly_growth m₂ m₃ m₄) hg_hom
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 4), ∑ i : Fin 4, d i * (x i) ^ 2 = a * (x 0) ^ 2
    from fun x ↦ by simp [d, Fin.sum_univ_succ],
    show ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin 4)),
      ∑ i : Fin 4, (regScale m * d i) * (y i) ^ 2 = (regScale m * a) * (y 0) ^ 2 from
    fun m y ↦ by simp [d, Fin.sum_univ_succ]] at hlim_rhs
  let I : ℝ := (∫ u : ℝ, |u| ^ ((2 * m₂ : ℕ) : ℝ) ∂gaussianReal 0 1) *
    (∫ u : ℝ, |u| ^ ((2 * m₃ : ℕ) : ℝ) ∂gaussianReal 0 1) *
    (∫ u : ℝ, |u| ^ ((2 * m₄ : ℕ) : ℝ) ∂gaussianReal 0 1)
  have hle_m : ∀ m : ℕ,
      (1 - ((regScale m)⁻¹ * S 0 1) ^ 2) ^ (m₂ : ℝ) *
        (1 - ((regScale m)⁻¹ * S 0 2) ^ 2) ^ (m₃ : ℝ) *
        (1 - ((regScale m)⁻¹ * S 0 3) ^ 2) ^ (m₄ : ℝ) * I *
        (1 + 2 * (regScale m * a)) ^ (-(1 : ℝ) / 2) ≤
      ∫ y : EuclideanSpace ℝ (Fin 4), Real.exp (-((regScale m * a) * (y 0) ^ 2)) * g y
        ∂multivariateGaussian 0 (regCov S m) := fun m ↦ by
    have hbd := prop15_tilt_bound_posDef (regCov_posDef hS m) (fun i ↦ regCov_diag (hdiag i) m)
      (mul_nonneg (regScale_pos m).le ha.le) m₂ m₃ m₄ hm₂ hm₃ hm₄
    rw [regCov_off_diag S m (by decide : (0 : Fin 4) ≠ 1),
      regCov_off_diag S m (by decide : (0 : Fin 4) ≠ 2),
      regCov_off_diag S m (by decide : (0 : Fin 4) ≠ 3)] at hbd
    dsimp only [I, g]; linarith
  have hfin := le_of_tendsto_of_tendsto
    (((((tendsto_one_sub_regScale_inv_sq_rpow (S 0 1) (Nat.cast_nonneg _)).mul
      (tendsto_one_sub_regScale_inv_sq_rpow (S 0 2) (Nat.cast_nonneg _))).mul
      (tendsto_one_sub_regScale_inv_sq_rpow (S 0 3) (Nat.cast_nonneg _))).mul_const I).mul
      (tendsto_one_add_two_regScale_rpow_neg_half ha.le)) hlim_rhs (.of_forall hle_m)
  dsimp only [I, g] at hfin; linarith

private lemma prop15_multivariateGaussian_unit
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (hdiag : ∀ i : Fin 4, S i i = 1)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {m₂ m₃ m₄ : ℕ} (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) :
    (1 - (S 0 1) ^ 2) ^ (m₂ : ℝ) * (1 - (S 0 2) ^ 2) ^ (m₃ : ℝ) *
        (1 - (S 0 3) ^ 2) ^ (m₄ : ℝ) *
        (∫ x : EuclideanSpace ℝ (Fin 4), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 4), |x 1| ^ ((2 * m₂ : ℕ) : ℝ) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 4), |x 2| ^ ((2 * m₃ : ℕ) : ℝ) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 4), |x 3| ^ ((2 * m₄ : ℕ) : ℝ) ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 4), |x 0| ^ (-α₁) * |x 1| ^ ((2 * m₂ : ℕ) : ℝ) *
          |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ)
        ∂multivariateGaussian 0 S := by
  let g : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
    |x 1| ^ ((2 * m₂ : ℕ) : ℝ) * |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ)
  have hg_cont : Continuous g :=
    ((continuous_eval_abs_rpow (1 : Fin 4) (Nat.cast_nonneg _)).mul
      (continuous_eval_abs_rpow (2 : Fin 4) (Nat.cast_nonneg _))).mul
      (continuous_eval_abs_rpow (3 : Fin 4) (Nat.cast_nonneg _))
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ |x 0| ^ (-α₁) * g x)
      (multivariateGaussian 0 S) :=
    (integrable_abs_rpow_neg_mul_prod_abs_rpow hS (by rw [hdiag 0]; norm_num) hα₁
      (β := ![((2 * m₂ : ℕ) : ℝ), ((2 * m₃ : ℕ) : ℝ), ((2 * m₄ : ℕ) : ℝ)])
      (fun i ↦ by fin_cases i <;> exact Nat.cast_nonneg _)).congr
      (.of_forall fun x ↦ by simp [g, Fin.prod_univ_three, mul_assoc])
  have hton := tonelli_single_neg_lower hS (hdiag 0) hα₁ hg_cont.measurable hg_nn
    (integrable_of_poly_growth _ hg_cont (prop15_poly_growth m₂ m₃ m₄)) hint
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS 0 1 (hdiag 0) (hdiag 1)) _)
      (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS 0 2 (hdiag 0) (hdiag 2)) _))
      (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS 0 3 (hdiag 0) (hdiag 3)) _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (fun {a} ha ↦ prop15_tilt_bound_posSemidef hS hdiag ha m₂ m₃ m₄ hm₂ hm₃ hm₄)
  rw [integral_eval_abs_rpow_multivariateGaussian_unit hS (hdiag 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m₂)]),
    integral_eval_abs_rpow_multivariateGaussian_unit hS (hdiag 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m₃)]),
    integral_eval_abs_rpow_multivariateGaussian_unit hS (hdiag 3)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m₄)]),
    show (∫ x : EuclideanSpace ℝ (Fin 4), |x 0| ^ (-α₁) * |x 1| ^ ((2 * m₂ : ℕ) : ℝ) *
        |x 2| ^ ((2 * m₃ : ℕ) : ℝ) * |x 3| ^ ((2 * m₄ : ℕ) : ℝ) ∂multivariateGaussian 0 S) =
      ∫ x : EuclideanSpace ℝ (Fin 4), |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S from
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only [g]; ring)]
  linarith

/-- **Proposition 1.5** (`co-1`, eq. `(1.13)` in `main.tex`),
stated directly in terms of positive half-exponents `m₂, m₃, m₄ : ℕ`. -/
theorem proposition_1_5_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 4)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {m₂ m₃ m₄ : ℕ} (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) :
    (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) ^ (m₂ : ℝ) *
      (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 2) P) ^ 2) ^ (m₃ : ℝ) *
      (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 3) P) ^ 2) ^ (m₄ : ℝ) *
      (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ ((2 * m₂ : ℕ) : ℝ) ∂P) *
      (∫ ω, |X ω 2| ^ ((2 * m₃ : ℕ) : ℝ) ∂P) * (∫ ω, |X ω 3| ^ ((2 * m₄ : ℕ) : ℝ) ∂P) ≤
    ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ ((2 * m₂ : ℕ) : ℝ) *
      |X ω 2| ^ ((2 * m₃ : ℕ) : ℝ) * |X ω 3| ^ ((2 * m₄ : ℕ) : ℝ) ∂P := by
  let β : Fin 4 → ℝ := ![-α₁, ((2 * m₂ : ℕ) : ℝ), ((2 * m₃ : ℕ) : ℝ), ((2 * m₄ : ℕ) : ℝ)]
  have hprod4 : ∀ f : Fin 4 → ℝ, ∏ i : Fin 4, f i ^ β i =
      f 0 ^ (-α₁) * f 1 ^ ((2 * m₂ : ℕ) : ℝ) * f 2 ^ ((2 * m₃ : ℕ) : ℝ) *
        f 3 ^ ((2 * m₄ : ℕ) : ℝ) := fun f ↦ by
    simp [Fin.prod_univ_four, β, mul_assoc]
  by_cases hvar : ∀ i : Fin 4, 0 < Var[fun ω ↦ X ω i; P]
  · obtain ⟨hZ, _, _, hZ_cov, _⟩ := standardizeGaussian hX hmean hvar
    set S := TauCeti.covMatrix (P.map (stdCoord X P))
    have hS : S.PosSemidef := covMatrix_posSemidef hZ
    have hdiag : ∀ i : Fin 4, S i i = 1 := fun i ↦ by
      rw [hZ_cov i i]
      exact pearsonCorr_self (hX.map (EuclideanSpace.proj i)).memLp_two (hvar i)
    have hunit := prop15_multivariateGaussian_unit hS hdiag hα₁ hm₂ hm₃ hm₄
    rw [hZ_cov 0 1, hZ_cov 0 2, hZ_cov 0 3] at hunit
    rw [integral_abs_rpow_coord_stdCoord hX hmean hvar 0 (-α₁),
      integral_abs_rpow_coord_stdCoord hX hmean hvar 1 ((2 * m₂ : ℕ) : ℝ),
      integral_abs_rpow_coord_stdCoord hX hmean hvar 2 ((2 * m₃ : ℕ) : ℝ),
      integral_abs_rpow_coord_stdCoord hX hmean hvar 3 ((2 * m₄ : ℕ) : ℝ)]
    have hjoint := integral_abs_rpow_prod_stdCoord hX hmean hvar β
    simp_rw [hprod4] at hjoint
    rw [hjoint]
    have hscale_nn : 0 ≤ (√Var[fun ω ↦ X ω 0; P]) ^ (-α₁) *
        (√Var[fun ω ↦ X ω 1; P]) ^ ((2 * m₂ : ℕ) : ℝ) *
        (√Var[fun ω ↦ X ω 2; P]) ^ ((2 * m₃ : ℕ) : ℝ) *
        (√Var[fun ω ↦ X ω 3; P]) ^ ((2 * m₄ : ℕ) : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    have hmul := mul_le_mul_of_nonneg_left hunit hscale_nn
    linarith
  · push Not at hvar; rcases hvar with ⟨i, hi⟩
    have hae := ae_coord_eq_zero_of_var_zero hX hmean (le_antisymm hi (variance_nonneg _ P))
    have hβ_ne : β i ≠ 0 := by
      fin_cases i
      · exact neg_ne_zero.mpr hα₁.1.ne'
      · exact by dsimp [β]; positivity
      · exact by dsimp [β]; positivity
      · exact by dsimp [β]; positivity
    have hjoint0 := integral_prod_eq_zero_of_ae_coord_zero hae hβ_ne
    simp_rw [hprod4] at hjoint0
    rw [hjoint0]
    have hmarg0 : ∫ ω, |X ω i| ^ β i ∂P = 0 := by
      rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω, abs_zero, Real.zero_rpow hβ_ne]),
        integral_zero]
    fin_cases i <;> simp_all [β]

/-- **Proposition 1.5** (`co-1`, eq. `(1.13)` in `main.tex`):
for any centered `ℝ⁴`-valued Gaussian random vector `X`, any `α₁ ∈ (0, 1)`, and any positive even
integers `α₂, α₃, α₄`,
`∏_{i=1}^3 (1 - ρ_{0,i}²)^{α_{i+1}/2} 𝔼[|X₀|^{-α₁}] ∏_{i=1}^3 𝔼[|Xᵢ|^{α_{i+1}}]
  ≤ 𝔼[|X₀|^{-α₁} |X₁|^{α₂} |X₂|^{α₃} |X₃|^{α₄}]`. -/
theorem proposition_1_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 4)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {α₂ α₃ α₄ : ℕ} (hα₂ : Even α₂) (hα₃ : Even α₃) (hα₄ : Even α₄)
    (hα₂_pos : 0 < α₂) (hα₃_pos : 0 < α₃) (hα₄_pos : 0 < α₄) :
    (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) ^ ((α₂ : ℝ) / 2) *
      (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 2) P) ^ 2) ^ ((α₃ : ℝ) / 2) *
      (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 3) P) ^ 2) ^ ((α₄ : ℝ) / 2) *
      (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ (α₂ : ℝ) ∂P) *
      (∫ ω, |X ω 2| ^ (α₃ : ℝ) ∂P) * (∫ ω, |X ω 3| ^ (α₄ : ℝ) ∂P) ≤
    ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (α₂ : ℝ) * |X ω 2| ^ (α₃ : ℝ) *
      |X ω 3| ^ (α₄ : ℝ) ∂P := by
  rcases hα₂ with ⟨m₂, rfl⟩; rcases hα₃ with ⟨m₃, rfl⟩; rcases hα₄ with ⟨m₄, rfl⟩
  have h := proposition_1_5_two_mul hX hmean hα₁ (by omega : 0 < m₂) (by omega : 0 < m₃)
    (by omega : 0 < m₄)
  simp only [show ∀ m : ℕ, m + m = 2 * m from fun _ ↦ by omega,
    show ∀ m : ℕ, ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) from fun _ ↦ by push_cast; ring]
  exact h

/-- Zero-correlation specialization of Proposition 1.5 (`main.tex:198-199`): when `X₀` is
uncorrelated with `X₁, X₂, X₃`, Proposition 1.5 yields the strong three-dimensional Gaussian
product inequality for `(X₁, X₂, X₃)` factored against `|X₀| ^ (-α₁)`. -/
theorem proposition_1_5_zero_corr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 4)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hρ₁ : pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P = 0)
    (hρ₂ : pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 2) P = 0)
    (hρ₃ : pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 3) P = 0)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {α₂ α₃ α₄ : ℕ} (hα₂ : Even α₂) (hα₃ : Even α₃) (hα₄ : Even α₄)
    (hα₂_pos : 0 < α₂) (hα₃_pos : 0 < α₃) (hα₄_pos : 0 < α₄) :
    (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∫ ω, |X ω 1| ^ (α₂ : ℝ) ∂P) *
      (∫ ω, |X ω 2| ^ (α₃ : ℝ) ∂P) * (∫ ω, |X ω 3| ^ (α₄ : ℝ) ∂P) ≤
    ∫ ω, |X ω 0| ^ (-α₁) * |X ω 1| ^ (α₂ : ℝ) * |X ω 2| ^ (α₃ : ℝ) *
      |X ω 3| ^ (α₄ : ℝ) ∂P := by
  simpa [hρ₁, hρ₂, hρ₃] using
    proposition_1_5 hX hmean hα₁ hα₂ hα₃ hα₄ hα₂_pos hα₃_pos hα₄_pos

end Papers.arxiv_2308_13740
