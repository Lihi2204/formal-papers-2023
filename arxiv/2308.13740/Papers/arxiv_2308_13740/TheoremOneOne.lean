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
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2308_13740.BlockMatrix
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Probability.Moments.GaussianProductBivariate
import PaperLib.Probability.Moments.GaussianProductFrenkel
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2308_13740.GaussianRegularization
import Papers.arxiv_2308_13740.GaussianTilt
import Papers.arxiv_2308_13740.TheoremOneThree
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Negative-and-Square Gaussian Product Inequality: Theorem 1.1 and Remark 1.2 (`arXiv:2308.13740`)

This module formalizes Theorem 1.1 (`th-2`, eq. `(1.10)`) and Remark 1.2 of Qian-Qian Zhou, Han
Zhao, Ze-Chun Hu, and Renming Song, *Some new results on Gaussian product inequalities*
(`main.tex`, `arXiv:2308.13740`):

* **Theorem 1.1 (`th-2`)**:
  - `Papers.arxiv_2308_13740.theorem_1_1_unit_multivariateGaussian`: unit-variance multivariate
    Gaussian lower bound `(∏ᵢ (1 - ρ₀ᵢ²)) * 𝔼[|X₀|^(-α₁)] ≤ 𝔼[|X₀|^(-α₁) ∏ᵢ Xᵢ²]` for
    `α₁ ∈ (0, 1)`.
  - `Papers.arxiv_2308_13740.theorem_1_1`: general centered Gaussian vector form
    `(∏ᵢ (1 - ρ₀ᵢ²)) * 𝔼[|X₀|^(-α₁)] * (∏ᵢ 𝔼[Xᵢ²]) ≤ 𝔼[|X₀|^(-α₁) ∏ᵢ Xᵢ²]`.
* **Remark 1.2**:
  - `Papers.arxiv_2308_13740.remark_1_2_i_zero_corr` and
    `Papers.arxiv_2308_13740.remark_1_2_i_implies_frenkel`: the uncorrelated specialization and
    direct deduction of Frenkel's square Gaussian product inequality `(a2-1)` by adjoining an
    independent standard normal coordinate.
  - `Papers.arxiv_2308_13740.remark_1_2_ii_repaired` and
    `Papers.arxiv_2308_13740.remark_1_2_ii_of_le_two`: two-sided bivariate mixed-sign bounds
    with the sharp lower factor `(1 - ρ₀₁²)^(α₂ / 2)` for all `α₂ > 0` and its printed
    specialization `(1 - ρ₀₁²)` valid for `α₂ ∈ (0, 2]`.
* `Papers.arxiv_2308_13740.nonvacuity_main_theorems`: joint intended-domain non-vacuity witness
  instantiating `theorem_1_1`, `theorem_1_3`, and `remark_1_4_ii_repaired` on a concrete
  non-diagonal correlated `3 × 3` centered Gaussian vector.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open scoped NNReal ENNReal Real RealInnerProductSpace Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace Papers.arxiv_2308_13740

/-! ### Part 1: Theorem 1.1 (`th-2`, eq. (1.10)) -/

private lemma theorem_1_1_fixed_a_posDef {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef)
    (hdiag : ∀ i : Fin (n + 1), S i i = 1) {a : ℝ} (ha : 0 ≤ a) :
    (1 + 2 * a) ^ (-(1 : ℝ) / 2) * (∏ i : Fin n, (1 - (S 0 i.succ) ^ 2)) ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-(a * (x 0) ^ 2)) * (∏ i : Fin n, (x i.succ) ^ 2)
        ∂multivariateGaussian 0 S := by
  let d : Fin (n + 1) → ℝ := Fin.cons a (fun _ : Fin n ↦ (0 : ℝ))
  have hd : ∀ i : Fin (n + 1), 0 ≤ d i := Fin.cases ha (fun _ ↦ le_rfl)
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      a * (x 0) ^ 2 = ∑ i : Fin (n + 1), d i * (x i) ^ 2 by intro x; simp [d, Fin.sum_univ_succ]]
  rw [integral_exp_neg_quad_mul_multivariateGaussian hS hd,
    det_one_add_two_smul_cons_zero S (hdiag 0) a]
  let S_tilt := (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹
  have hS_tilt : S_tilt.PosDef := posDef_inv_add_two_smul_diagonal_inv hS hd
  have hmarg : ∫ y : EuclideanSpace ℝ (Fin (n + 1)), (∏ i : Fin n, (y i.succ) ^ 2)
      ∂multivariateGaussian 0 S_tilt =
      ∫ z : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, (z i) ^ 2)
        ∂multivariateGaussian 0 (S_tilt.submatrix Fin.succ Fin.succ) := by
    rw [← map_submatrix_multivariateGaussian Fin.succ hS_tilt.posSemidef,
      integral_map (by fun_prop) (by fun_prop)]
  rw [hmarg]
  have hfrenkel :=
    PaperLib.ProbabilityTheory.integral_prod_sq_ge_prod_integral_sq_multivariateGaussian
      (hS_tilt.posSemidef.submatrix Fin.succ)
  rw [show ∏ i : Fin n, ∫ z : EuclideanSpace ℝ (Fin n), (z i) ^ 2
        ∂multivariateGaussian 0 (S_tilt.submatrix Fin.succ Fin.succ) =
      ∏ i : Fin n, S_tilt i.succ i.succ from Finset.prod_congr rfl fun i _ ↦ by
        rw [integral_sq_eval_multivariateGaussian
          (hS_tilt.posSemidef.submatrix Fin.succ) i]; rfl] at hfrenkel
  have hprod_le : ∏ i : Fin n, (1 - (S 0 i.succ) ^ 2) ≤ ∏ i : Fin n, S_tilt i.succ i.succ :=
    Finset.prod_le_prod₀
      (fun i _ ↦ one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 i.succ
        (hdiag 0) (hdiag i.succ))
      fun i _ ↦ (tilt_cov_lowerRight_diag_bounds hS (hdiag 0) ha (hdiag i.succ)).1
  exact mul_le_mul_of_nonneg_left (hprod_le.trans hfrenkel) (Real.rpow_nonneg (by linarith) _)

private lemma theorem_1_1_fixed_a_posSemidef {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin (n + 1), S i i = 1) {a : ℝ} (ha : 0 ≤ a) :
    (1 + 2 * a) ^ (-(1 : ℝ) / 2) * (∏ i : Fin n, (1 - (S 0 i.succ) ^ 2)) ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-(a * (x 0) ^ 2)) * (∏ i : Fin n, (x i.succ) ^ 2)
        ∂multivariateGaussian 0 S := by
  let d : Fin (n + 1) → ℝ := Fin.cons a (fun _ : Fin n ↦ (0 : ℝ))
  have hd : ∀ i : Fin (n + 1), 0 ≤ d i := Fin.cases ha (fun _ ↦ le_rfl)
  have hhom : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∏ i : Fin n, ((t • x) i.succ) ^ 2 = t ^ ((2 * n : ℕ) : ℝ) * ∏ i : Fin n, (x i.succ) ^ 2 :=
    fun {t} _ x ↦ by
      change ∏ i : Fin n, (t * x i.succ) ^ 2 = _
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, Real.rpow_natCast]
  have hstep : ∀ m : ℕ,
      (1 + 2 * (regScale m * a)) ^ (-(1 : ℝ) / 2) *
          (∏ i : Fin n, (1 - ((regScale m)⁻¹ * S 0 i.succ) ^ 2)) ≤
        ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
          Real.exp (-∑ i, (regScale m * d i) * (y i) ^ 2) * (∏ i : Fin n, (y i.succ) ^ 2)
          ∂multivariateGaussian 0 (regCov S m) := fun m ↦ by
    have hbd := theorem_1_1_fixed_a_posDef (regCov_posDef hS m)
      (fun i ↦ regCov_diag (hdiag i) m) (a := regScale m * a)
      (mul_nonneg (regScale_pos m).le ha)
    simp_rw [regCov_off_diag S m (Fin.succ_ne_zero _).symm,
      show ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        regScale m * a * (y 0) ^ 2 = ∑ i, (regScale m * d i) * (y i) ^ 2 from fun y ↦ by
          simp [d, Fin.sum_univ_succ]] at hbd
    exact hbd
  have hcont2 : Continuous (fun y : ℝ ↦ ∏ i : Fin n, (1 - (y * S 0 i.succ) ^ 2)) := by fun_prop
  have hlhs_tend := (tendsto_one_add_two_regScale_rpow_neg_half ha).mul
    (by simpa only [Function.comp_def, one_mul] using
      (hcont2.tendsto 1).comp tendsto_regScale_inv)
  have hrhs_tend := tendsto_integral_exp_neg_quad_mul_regCov hS hd
    (g := fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∏ i : Fin n, (x i.succ) ^ 2) (by fun_prop)
    ⟨1, 2 * n, fun x ↦ by
      rw [one_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)]
      exact prod_sq_le_one_add_norm_pow x⟩ hhom
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
    a * (x 0) ^ 2 = ∑ i : Fin (n + 1), d i * (x i) ^ 2 by intro x; simp [d, Fin.sum_univ_succ]]
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (.of_forall hstep)

/-- Unit-variance multivariate Gaussian form of the negative-and-square Gaussian product
inequality for positive-semidefinite covariance matrices `S` with unit diagonal. -/
theorem theorem_1_1_unit_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin (n + 1), S i i = 1) {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) :
    (∏ i : Fin n, (1 - (S 0 i.succ) ^ 2)) *
        (∫ x : EuclideanSpace ℝ (Fin (n + 1)), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        |x 0| ^ (-α₁) * ∏ i : Fin n, (x i.succ) ^ 2 ∂multivariateGaussian 0 S := by
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∏ i : Fin n, (x i.succ) ^ 2) (multivariateGaussian 0 S) :=
    (integrable_one_add_norm_pow_gaussian S (2 * n)).mono' (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)]
      exact prod_sq_le_one_add_norm_pow x)
  have hprod_int : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      |x 0| ^ (-α₁) * ∏ i : Fin n, (x i.succ) ^ 2) (multivariateGaussian 0 S) :=
    (integrable_abs_rpow_neg_mul_prod_abs_rpow hS (by rw [hdiag 0]; norm_num) hα₁
      (β := fun _ : Fin n ↦ (2 : ℝ)) (fun _ ↦ by norm_num)).congr (.of_forall fun x ↦ by
        dsimp only; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs])
  have hton := tonelli_single_neg_lower hS (hdiag 0) hα₁ (by fun_prop)
    (fun x ↦ Finset.prod_nonneg fun i _ ↦ sq_nonneg _) hg_int hprod_int
    (Finset.prod_nonneg fun (i : Fin n) _ ↦
      one_sub_sq_nonneg_of_posSemidef_unit hS 0 i.succ (hdiag 0) (hdiag i.succ))
    (fun {a} ha ↦ by
      rw [mul_comm _ ((1 + 2 * a) ^ (-(1 : ℝ) / 2))]
      exact theorem_1_1_fixed_a_posSemidef hS hdiag ha.le)
  exact hton

/-- **Main negative-and-square Gaussian product inequality**: for any centered Gaussian random
vector `X : Ω → EuclideanSpace ℝ (Fin (n + 1))` and `α₁ ∈ (0, 1)`,
`(∏ i, (1 - ρ₀ᵢ²)) * 𝔼[|X₀|^(-α₁)] * (∏ i, 𝔼[Xᵢ²]) ≤ 𝔼[|X₀|^(-α₁) ∏ i, Xᵢ²]`. -/
theorem theorem_1_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) :
    (∏ i : Fin n, (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω i.succ) P) ^ 2)) *
        (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∏ i : Fin n, ∫ ω, (X ω i.succ) ^ 2 ∂P) ≤
      ∫ ω, |X ω 0| ^ (-α₁) * ∏ i : Fin n, (X ω i.succ) ^ 2 ∂P := by
  by_cases hvar : ∀ j : Fin (n + 1), 0 < Var[fun ω ↦ X ω j; P]
  · rcases standardizeGaussian hX hmean hvar with ⟨hY, hYmean, hYvar, hYcov, hXeq⟩
    let σ : Fin (n + 1) → ℝ := fun j ↦ Real.sqrt Var[fun ω ↦ X ω j; P]
    have hσ_pos : ∀ j : Fin (n + 1), 0 < σ j := fun j ↦ Real.sqrt_pos.mpr (hvar j)
    have hR := covMatrix_posSemidef hY
    have hRdiag : ∀ j : Fin (n + 1), TauCeti.covMatrix (P.map (stdCoord X P)) j j = 1 :=
      fun j ↦ by rw [← var_coord_eq_covMatrix hY j, hYvar j]
    have hunit := theorem_1_1_unit_multivariateGaussian hR hRdiag hα₁
    have hm0 := measurable_abs_eval_rpow (k := n + 1) 0 (-α₁)
    have hmp0 : Measurable (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        |y 0| ^ (-α₁) * ∏ i : Fin n, (y i.succ) ^ 2) :=
      hm0.mul (Finset.measurable_prod _ fun i _ ↦
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i.succ).measurable).pow_const 2)
    simp_rw [hYcov 0] at hunit
    rw [integral_multivariateGaussian_eq_of_hasGaussianLaw hY hYmean hm0,
      integral_multivariateGaussian_eq_of_hasGaussianLaw hY hYmean hmp0] at hunit
    have hX0 := integral_abs_rpow_stdCoord (hvar 0) (fun ω ↦ hXeq ω 0) (-α₁)
    have hXi : ∀ i : Fin n, ∫ ω, (X ω i.succ) ^ 2 ∂P = (σ i.succ) ^ 2 := fun i ↦ by
      have hYsq : ∫ ω, (stdCoord X P ω i.succ) ^ 2 ∂P = 1 := by
        rw [← integral_multivariateGaussian_eq_of_hasGaussianLaw hY hYmean
            (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i.succ).measurable).pow_const 2),
          integral_sq_eval_multivariateGaussian hR, hRdiag]
      rw [show (fun ω ↦ (X ω i.succ) ^ 2) = fun ω ↦ (σ i.succ) ^ 2 * (stdCoord X P ω i.succ) ^ 2
        from funext fun ω ↦ by rw [hXeq ω i.succ, mul_pow], integral_const_mul, hYsq, mul_one]
    have hXprod : ∫ ω, |X ω 0| ^ (-α₁) * ∏ i : Fin n, (X ω i.succ) ^ 2 ∂P =
        ((σ 0) ^ (-α₁) * ∏ i : Fin n, (σ i.succ) ^ 2) *
          ∫ ω, |stdCoord X P ω 0| ^ (-α₁) * ∏ i : Fin n, (stdCoord X P ω i.succ) ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        have h0 : |X ω 0| ^ (-α₁) = (σ 0) ^ (-α₁) * |stdCoord X P ω 0| ^ (-α₁) := by
          rw [hXeq ω 0, abs_mul, abs_of_pos (hσ_pos 0), Real.mul_rpow (hσ_pos 0).le (abs_nonneg _)]
        have hp : ∏ i : Fin n, (X ω i.succ) ^ 2 =
            (∏ i : Fin n, (σ i.succ) ^ 2) * ∏ i : Fin n, (stdCoord X P ω i.succ) ^ 2 := by
          simp_rw [hXeq ω, mul_pow, Finset.prod_mul_distrib]; rfl
        rw [h0, hp]; ring)
    rw [hX0, hXprod]; simp_rw [hXi]
    calc _ = ((σ 0) ^ (-α₁) * ∏ i : Fin n, (σ i.succ) ^ 2) *
            ((∏ i : Fin n, (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω i.succ) P) ^ 2)) *
              ∫ ω, |stdCoord X P ω 0| ^ (-α₁) ∂P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit
          (mul_nonneg (Real.rpow_nonneg (hσ_pos 0).le _) (Finset.prod_nonneg fun i _ ↦ sq_nonneg _))
  · push Not at hvar; rcases hvar with ⟨j, hj⟩
    have hj0 : Var[fun ω ↦ X ω j; P] = 0 := le_antisymm hj (variance_nonneg _ _)
    refine Fin.cases ?_ ?_ j hj0 (ae_coord_eq_zero_of_var_zero hX hmean hj0)
    · intro _ hae0
      rw [integral_congr_ae (g := 0) (hae0.mono fun ω hω ↦ by
        simp [hω, Real.zero_rpow (by linarith [hα₁.1] : -α₁ ≠ 0)])]
      simp only [Pi.zero_apply, integral_zero, mul_zero, zero_mul]
      exact integral_nonneg fun ω ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)
    · intro i _ haei
      have h0i : (fun ω ↦ (X ω i.succ) ^ 2) =ᵐ[P] 0 := haei.mono fun ω hω ↦ by simp [hω]
      have h0p : (fun ω ↦ |X ω 0| ^ (-α₁) * ∏ k : Fin n, (X ω k.succ) ^ 2) =ᵐ[P] 0 :=
        haei.mono fun ω hω ↦ by
          simp only [Pi.zero_apply]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hω]), mul_zero]
      have hprod0 : ∏ k : Fin n, ∫ ω, (X ω k.succ) ^ 2 ∂P = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [integral_congr_ae h0i]; simp)
      rw [hprod0, integral_congr_ae h0p]; simp

/-! ### Part 2: Remark 1.2 -/

/-- Uncorrelated specialization of the negative-and-square Gaussian product inequality:
when `X₀` is uncorrelated with `X₁, …, Xₙ`, the correlation product equals `1`. -/
theorem remark_1_2_i_zero_corr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hcorr : ∀ i : Fin n, pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω i.succ) P = 0)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ ω, |X ω 0| ^ (-α₁) ∂P) * (∏ i : Fin n, ∫ ω, (X ω i.succ) ^ 2 ∂P) ≤
      ∫ ω, |X ω 0| ^ (-α₁) * ∏ i : Fin n, (X ω i.succ) ^ 2 ∂P := by
  simpa [hcorr] using theorem_1_1 hX hmean hα₁

/-- Deduction of Frenkel's square Gaussian product inequality directly from `theorem_1_1`
by adjoining an independent standard normal coordinate `Z ~ N(0, 1)` at index `0`. -/
theorem remark_1_2_i_implies_frenkel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) :
    (∏ i : Fin n, ∫ ω, (X ω i) ^ 2 ∂P) ≤ ∫ ω, (∏ i : Fin n, (X ω i) ^ 2) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S : Matrix (Fin n) (Fin n) ℝ := TauCeti.covMatrix (P.map X)
  have hS : S.PosSemidef := covMatrix_posSemidef hX
  let Sext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ S i j)))
  have hSext : Sext.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j
    refine Fin.cases (Fin.cases (by simp [Sext]) (fun _ ↦ by simp [Sext]) j)
      (fun i ↦ Fin.cases (by simp [Sext]) (fun j ↦ by
        simpa [Sext, Matrix.conjTranspose_apply] using
          congr_fun (congr_fun hS.isHermitian.eq i) j) j) i) fun x ↦ by
    rw [show star x ⬝ᵥ Sext *ᵥ x =
        (x 0) ^ 2 + star (fun i : Fin n ↦ x i.succ) ⬝ᵥ S *ᵥ (fun i : Fin n ↦ x i.succ) by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, star_trivial, Sext,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, one_mul, sq]]
    exact add_nonneg (sq_nonneg _) (hS.dotProduct_mulVec_nonneg _)
  let Q : Measure (ℝ × Ω) := (gaussianReal 0 1).prod P
  let Y : ℝ × Ω → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin n ↦ X p.2 i))
  have hmY : AEMeasurable Y Q :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr <| Fin.cases measurable_fst.aemeasurable fun i ↦
        (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable
          (hX.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hY_map : Q.map Y = multivariateGaussian 0 Sext := by
    refine Measure.ext_of_charFun ?_; ext t
    let t' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ t i.succ)
    rw [charFun_apply, integral_map hmY (by fun_prop)]
    simp_rw [show ∀ p : ℝ × Ω, Complex.exp (⟪Y p, t⟫ * Complex.I) =
        Complex.exp (((p.1 * t 0 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (⟪X p.2, t'⟫ * Complex.I) from fun p ↦ by
      rw [← Complex.exp_add]; congr 1
      rw [show ⟪Y p, t⟫ = p.1 * t 0 + ⟪X p.2, t'⟫ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, Y, t']
        simp [mul_comm], Complex.ofReal_add, add_mul]]
    rw [MeasureTheory.integral_prod_mul
        (fun z : ℝ ↦ Complex.exp (((z * t 0 : ℝ) : ℂ) * Complex.I))
        (fun ω : Ω ↦ Complex.exp (⟪X ω, t'⟫ * Complex.I)),
      show ∫ z : ℝ, Complex.exp (((z * t 0 : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
          Complex.exp (-(t 0 : ℂ) ^ 2 / 2) by
        rw [show ∫ z : ℝ, Complex.exp (((z * t 0 : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
            charFun (gaussianReal 0 1) (t 0) by
          rw [charFun_apply_real]; congr 1; ext z; simp [mul_comm], charFun_gaussianReal]
        simp [neg_div],
      show ∫ ω : Ω, Complex.exp (⟪X ω, t'⟫ * Complex.I) ∂P =
          Complex.exp (-(↑(t'.ofLp ⬝ᵥ S *ᵥ t'.ofLp)) / 2) by
        rw [show ∫ ω : Ω, Complex.exp (⟪X ω, t'⟫ * Complex.I) ∂P = charFun (P.map X) t' by
            rw [charFun_apply, integral_map hX.aemeasurable (by fun_prop)],
          PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hX hmean,
          charFun_multivariateGaussian hS]
        simp [neg_div],
      ← Complex.exp_add, charFun_multivariateGaussian hSext]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]; congr 1
    rw [show t.ofLp ⬝ᵥ Sext *ᵥ t.ofLp = (t 0) ^ 2 + t'.ofLp ⬝ᵥ S *ᵥ t'.ofLp by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Sext, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        one_mul, sq, t'], Complex.ofReal_add]
    push_cast; ring
  have hY_law : HasGaussianLaw Y Q := ⟨hmY, by rw [hY_map]; infer_instance⟩
  have hY_mean : ∫ p, Y p ∂Q = 0 := by
    have h := integral_map hmY (continuous_id.aestronglyMeasurable (μ := Q.map Y))
    dsimp only [id] at h; rw [hY_map, integral_id_multivariateGaussian] at h; exact h.symm
  have hY_corr : ∀ i : Fin n, pearsonCorr (fun p ↦ Y p 0) (fun p ↦ Y p i.succ) Q = 0 := fun i ↦ by
    rw [pearsonCorr_coord_of_hasGaussianLaw hY_law, hY_map, TauCeti.covMatrix_apply,
      covariance_eval_multivariateGaussian hSext]; simp [Sext]
  have hmain := remark_1_2_i_zero_corr hY_law hY_mean hY_corr
    (α₁ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  have hleft2 : ∀ i : Fin n, ∫ p : ℝ × Ω, (Y p i.succ) ^ 2 ∂Q = ∫ ω : Ω, (X ω i) ^ 2 ∂P :=
    fun i ↦ by
      simpa [Q, Y, integral_const, probReal_univ] using
        MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := P)
          (fun _ : ℝ ↦ (1 : ℝ)) (fun ω : Ω ↦ (X ω i) ^ 2)
  rw [show ∫ p : ℝ × Ω, |Y p 0| ^ (-(1 / 2 : ℝ)) ∂Q =
        ∫ z : ℝ, |z| ^ (-(1 / 2 : ℝ)) ∂gaussianReal 0 1 by
      simpa [Q, Y, integral_const, probReal_univ] using
        MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := P)
          (fun z : ℝ ↦ |z| ^ (-(1 / 2 : ℝ))) (fun _ : Ω ↦ (1 : ℝ)),
    show ∫ p : ℝ × Ω, |Y p 0| ^ (-(1 / 2 : ℝ)) * ∏ i : Fin n, (Y p i.succ) ^ 2 ∂Q =
        (∫ z : ℝ, |z| ^ (-(1 / 2 : ℝ)) ∂gaussianReal 0 1) *
          ∫ ω : Ω, (∏ i : Fin n, (X ω i) ^ 2) ∂P by
      simpa [Q, Y] using MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := P)
        (fun z : ℝ ↦ |z| ^ (-(1 / 2 : ℝ))) (fun ω : Ω ↦ ∏ i : Fin n, (X ω i) ^ 2)] at hmain
  simp_rw [hleft2] at hmain
  exact le_of_mul_le_mul_left hmain
    (integral_abs_rpow_gaussianReal_pos one_ne_zero (α := -(1 / 2 : ℝ)) (by norm_num))

private lemma remark_1_2_ii_fixed_a_posDef
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hdiag : ∀ i : Fin 2, S i i = 1) {a α₂ : ℝ} (ha : 0 ≤ a) (hα₂ : 0 < α₂) :
    (1 + 2 * a) ^ (-(1 : ℝ) / 2) *
        ((1 - (S 0 1) ^ 2) ^ (α₂ / 2) * ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-(a * (x 0) ^ 2)) * |x 1| ^ α₂ ∂multivariateGaussian 0 S := by
  let d : Fin 2 → ℝ := Fin.cons a (fun _ : Fin 1 ↦ (0 : ℝ))
  have hd : ∀ i : Fin 2, 0 ≤ d i := Fin.cases ha (fun _ ↦ le_rfl)
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 2), a * (x 0) ^ 2 = ∑ i : Fin 2, d i * (x i) ^ 2 from
    fun x ↦ by simp [d, Fin.sum_univ_two]]
  rw [integral_exp_neg_quad_mul_multivariateGaussian hS hd,
    det_one_add_two_smul_cons_zero S (hdiag 0) a]
  let S_tilt := (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹
  have hS_tilt : S_tilt.PosDef := posDef_inv_add_two_smul_diagonal_inv hS hd
  have h1_law : HasGaussianLaw (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (multivariateGaussian 0 S_tilt) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S_tilt)).map (EuclideanSpace.proj 1)
  rw [h1_law.integral_abs_rpow_eq_var_rpow_mul_of_pos
      (by simp [TauCeti.Probability.integral_eval_multivariateGaussian]) hα₂,
    variance_eval_multivariateGaussian hS_tilt.posSemidef]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow
        (one_sub_sq_nonneg_of_posSemidef_unit hS.posSemidef 0 1 (hdiag 0) (hdiag 1))
        (tilt_cov_lowerRight_diag_bounds hS (hdiag 0) ha (i := (0 : Fin 1)) (hdiag 1)).1
        (by positivity))
      (integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg u) _))
    (Real.rpow_nonneg (by linarith) _)

private lemma remark_1_2_ii_fixed_a_posSemidef
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin 2, S i i = 1) {a α₂ : ℝ} (ha : 0 ≤ a) (hα₂ : 0 < α₂) :
    (1 + 2 * a) ^ (-(1 : ℝ) / 2) *
        ((1 - (S 0 1) ^ 2) ^ (α₂ / 2) * ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-(a * (x 0) ^ 2)) * |x 1| ^ α₂ ∂multivariateGaussian 0 S := by
  let d : Fin 2 → ℝ := Fin.cons a (fun _ : Fin 1 ↦ (0 : ℝ))
  have hd : ∀ i : Fin 2, 0 ≤ d i := Fin.cases ha (fun _ ↦ le_rfl)
  have hhom : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 2),
      |(t • x) 1| ^ α₂ = t ^ α₂ * |x 1| ^ α₂ := fun {t} ht x ↦ by
    change |t * x 1| ^ α₂ = _; rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
  have hstep : ∀ m : ℕ,
      (1 + 2 * (regScale m * a)) ^ (-(1 : ℝ) / 2) *
          ((1 - ((regScale m)⁻¹ * S 0 1) ^ 2) ^ (α₂ / 2) *
            ∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1) ≤
        ∫ y : EuclideanSpace ℝ (Fin 2),
          Real.exp (-∑ i, (regScale m * d i) * (y i) ^ 2) * |y 1| ^ α₂
          ∂multivariateGaussian 0 (regCov S m) := fun m ↦ by
    have hbd := remark_1_2_ii_fixed_a_posDef (regCov_posDef hS m)
      (fun i ↦ regCov_diag (hdiag i) m) (a := regScale m * a)
      (mul_nonneg (regScale_pos m).le ha) hα₂
    rw [regCov_off_diag S m (by decide : (0 : Fin 2) ≠ 1)] at hbd
    simp_rw [show ∀ y : EuclideanSpace ℝ (Fin 2),
      regScale m * a * (y 0) ^ 2 = ∑ i, (regScale m * d i) * (y i) ^ 2 from fun y ↦ by
        simp [d, Fin.sum_univ_two]] at hbd
    exact hbd
  have h2 : Tendsto (fun m : ℕ ↦ (1 - ((regScale m)⁻¹ * S 0 1) ^ 2) ^ (α₂ / 2))
      atTop (𝓝 ((1 - (S 0 1) ^ 2) ^ (α₂ / 2))) :=
    tendsto_one_sub_regScale_inv_sq_rpow (S 0 1) (by positivity)
  have hlhs_tend := (tendsto_one_add_two_regScale_rpow_neg_half ha).mul
    (h2.mul_const (∫ u : ℝ, |u| ^ α₂ ∂gaussianReal 0 1))
  have hrhs_tend := tendsto_integral_exp_neg_quad_mul_regCov hS hd
    (continuous_eval_abs_rpow (1 : Fin 2) hα₂.le)
    ⟨1, ⌈α₂⌉₊, fun x ↦ by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact abs_rpow_le_one_add_norm_ceil x 1 hα₂⟩ hhom
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 2), a * (x 0) ^ 2 = ∑ i : Fin 2, d i * (x i) ^ 2 from
    fun x ↦ by simp [d, Fin.sum_univ_two]]
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (.of_forall hstep)

private lemma remark_1_2_ii_unit_lower
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin 2, S i i = 1) {β α₂ : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : 0 < α₂) :
    (1 - (S 0 1) ^ 2) ^ (α₂ / 2) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-β) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-β) * |x 1| ^ α₂ ∂multivariateGaussian 0 S := by
  have hprod_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ (-β) * |x 1| ^ α₂)
      (multivariateGaussian 0 S) := by
    simpa [Fin.prod_univ_one] using integrable_abs_rpow_neg_mul_prod_abs_rpow (n := 1) hS
      (by rw [hdiag 0]; norm_num) hβ (β := fun _ ↦ α₂) (fun _ ↦ hα₂.le)
  have hlow := tonelli_single_neg_lower (n := 1) hS (hdiag 0) hβ
    (measurable_abs_eval_rpow 1 α₂) (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integrable_abs_rpow_pos_of_gaussian S 1 hα₂) hprod_int
    (mul_nonneg
      (Real.rpow_nonneg (one_sub_sq_nonneg_of_posSemidef_unit hS 0 1 (hdiag 0) (hdiag 1)) _)
      (integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg u) _))
    (fun {a} ha ↦ by
      rw [mul_comm _ ((1 + 2 * a) ^ (-(1 : ℝ) / 2))]
      exact remark_1_2_ii_fixed_a_posSemidef hS hdiag ha.le hα₂)
  rw [← integral_eval_abs_rpow_multivariateGaussian_unit hS (hdiag 1) (by linarith)] at hlow
  linarith [show (1 - (S 0 1) ^ 2) ^ (α₂ / 2) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-β) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) =
      ((1 - (S 0 1) ^ 2) ^ (α₂ / 2) *
        ∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ α₂ ∂multivariateGaussian 0 S) *
        ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-β) ∂multivariateGaussian 0 S by ring]

/-- Sharp bivariate mixed-sign Gaussian product bounds: for any centered bivariate Gaussian
`(X₀, X₁)`, `α₁ ∈ (-1, 0)`, and `α₂ > 0`,
`(1 - ρ₀₁²)^(α₂ / 2) * 𝔼[|X₀|^α₁] * 𝔼[|X₁|^α₂] ≤ 𝔼[|X₀|^α₁ |X₁|^α₂] ≤ 𝔼[|X₀|^α₁] * 𝔼[|X₁|^α₂]`. -/
theorem remark_1_2_ii_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (-1 : ℝ) 0) (hα₂ : 0 < α₂) :
    (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) ^ (α₂ / 2) *
        (∫ ω, |X ω 0| ^ α₁ ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) ≤
      ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P ∧
    ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P ≤
      (∫ ω, |X ω 0| ^ α₁ ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) := by
  refine ⟨?_, remark_1_4_i hX hmean hα₁ hα₂⟩
  by_cases hvar : ∀ j : Fin 2, 0 < Var[fun ω ↦ X ω j; P]
  · rcases standardizeGaussian hX hmean hvar with ⟨hY, hYmean, hYvar, hYcov, hXeq⟩
    let σ : Fin 2 → ℝ := fun j ↦ Real.sqrt Var[fun ω ↦ X ω j; P]
    have hσ_pos : ∀ j : Fin 2, 0 < σ j := fun j ↦ Real.sqrt_pos.mpr (hvar j)
    have hunit := remark_1_2_ii_unit_lower (covMatrix_posSemidef hY)
      (fun j ↦ by rw [← var_coord_eq_covMatrix hY j, hYvar j]) (β := -α₁)
      ⟨neg_pos.mpr hα₁.2, by linarith [hα₁.1]⟩ hα₂
    have hm0 := measurable_abs_eval_rpow (k := 2) 0 α₁
    have hm1 := measurable_abs_eval_rpow (k := 2) 1 α₂
    have hm01 : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0| ^ α₁ * |y 1| ^ α₂) :=
      hm0.mul hm1
    rw [neg_neg, hYcov 0 1, integral_multivariateGaussian_eq_of_hasGaussianLaw hY hYmean hm0,
      integral_multivariateGaussian_eq_of_hasGaussianLaw hY hYmean hm1,
      integral_multivariateGaussian_eq_of_hasGaussianLaw hY hYmean hm01] at hunit
    have hX01 : ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P =
        ((σ 0) ^ α₁ * (σ 1) ^ α₂) *
          ∫ ω, |stdCoord X P ω 0| ^ α₁ * |stdCoord X P ω 1| ^ α₂ ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [hXeq ω 0, hXeq ω 1, abs_mul, abs_mul, abs_of_pos (hσ_pos 0), abs_of_pos (hσ_pos 1),
          Real.mul_rpow (hσ_pos 0).le (abs_nonneg _), Real.mul_rpow (hσ_pos 1).le (abs_nonneg _)]
        ring)
    rw [integral_abs_rpow_stdCoord (hvar 0) (fun ω ↦ hXeq ω 0) α₁,
      integral_abs_rpow_stdCoord (hvar 1) (fun ω ↦ hXeq ω 1) α₂, hX01]
    calc _ = ((σ 0) ^ α₁ * (σ 1) ^ α₂) *
            ((1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) ^ (α₂ / 2) *
              (∫ ω, |stdCoord X P ω 0| ^ α₁ ∂P) * (∫ ω, |stdCoord X P ω 1| ^ α₂ ∂P)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit
          (mul_nonneg (Real.rpow_nonneg (hσ_pos 0).le _) (Real.rpow_nonneg (hσ_pos 1).le _))
  · push Not at hvar; rcases hvar with ⟨j, hj⟩
    have hae := ae_coord_eq_zero_of_var_zero hX hmean (le_antisymm hj (variance_nonneg _ _))
    fin_cases j
    · simp only [Fin.zero_eta] at hae
      rw [integral_congr_ae (g := 0) (hae.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hα₁.2.ne])]
      simp only [Pi.zero_apply, integral_zero, mul_zero, zero_mul]
      exact integral_nonneg fun ω ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    · simp only [Fin.mk_one] at hae
      rw [integral_congr_ae (f := fun ω ↦ |X ω 1| ^ α₂) (g := 0)
        (hae.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hα₂.ne'])]
      simp only [Pi.zero_apply, integral_zero, mul_zero]
      exact integral_nonneg fun ω ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Bivariate mixed-sign lower bound with unit exponent `(1 - ρ₀₁²)` when `α₂ ∈ (0, 2]`. -/
theorem remark_1_2_ii_of_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (-1 : ℝ) 0)
    (hα₂ : 0 < α₂) (hα₂_le : α₂ ≤ 2) :
    (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) *
        (∫ ω, |X ω 0| ^ α₁ ∂P) * (∫ ω, |X ω 1| ^ α₂ ∂P) ≤
      ∫ ω, |X ω 0| ^ α₁ * |X ω 1| ^ α₂ ∂P := by
  have hfac : 1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2 ≤
      (1 - (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P) ^ 2) ^ (α₂ / 2) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (sub_nonneg.mpr (sq_pearsonCorr_le_one_of_hasGaussianLaw hX 0 1))
      (by linarith [sq_nonneg (pearsonCorr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P)])
      (by positivity : (0 : ℝ) ≤ α₂ / 2) (by linarith : α₂ / 2 ≤ 1)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans
    (remark_1_2_ii_repaired hX hmean hα₁ hα₂).1

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness instantiating `theorem_1_1`, `theorem_1_3`, and
`remark_1_4_ii_repaired` on a concrete genuinely correlated, non-diagonal `3 × 3` centered
positive-definite Gaussian vector `X ~ N(0, L * Lᵀ)`. -/
theorem nonvacuity_main_theorems :
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
      ![(1 : ℝ), 0, 0],
      ![(1 / 2 : ℝ), (1 / 2 : ℝ), 0],
      ![(1 / 3 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)]]
    let S : Matrix (Fin 3) (Fin 3) ℝ := L * Lᵀ
    let P : Measure (EuclideanSpace ℝ (Fin 3)) := multivariateGaussian 0 S
    S.PosDef ∧ S 0 1 ≠ 0 ∧
      ((∏ i : Fin 2, (1 - (pearsonCorr (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0)
            (fun x ↦ x i.succ) P) ^ 2)) *
          (∫ x, |x 0| ^ (-(1 / 2 : ℝ)) ∂P) * (∏ i : Fin 2, ∫ x, (x i.succ) ^ 2 ∂P) ≤
        ∫ x, |x 0| ^ (-(1 / 2 : ℝ)) * ∏ i : Fin 2, (x i.succ) ^ 2 ∂P) ∧
      (∫ x, (∏ i : Fin 2, |x i.castSucc| ^ (-(![(1 / 2 : ℝ), (1 / 3 : ℝ)] i))) *
            |x (Fin.last 2)| ^ (3 / 2 : ℝ) ∂P ≤
        (∫ x, ∏ i : Fin 2, |x i.castSucc| ^ (-(![(1 / 2 : ℝ), (1 / 3 : ℝ)] i)) ∂P) *
          (∫ x, |x (Fin.last 2)| ^ (3 / 2 : ℝ) ∂P)) ∧
      (∫ x, (∏ i : Fin 2, |x i.castSucc| ^ (-(![(1 / 2 : ℝ), (1 / 3 : ℝ)] i))) *
            |x (Fin.last 2)| ^ (3 / 2 : ℝ) ∂P ≤
        (∏ i : Fin 2, (Real.sqrt Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x i.castSucc; P] /
            L i.castSucc i.castSucc) ^ (![(1 / 2 : ℝ), (1 / 3 : ℝ)] i)) *
          (∏ i : Fin 2, ∫ x, |x i.castSucc| ^ (-(![(1 / 2 : ℝ), (1 / 3 : ℝ)] i)) ∂P) *
          (∫ x, |x (Fin.last 2)| ^ (3 / 2 : ℝ) ∂P)) := by
  intro L S P
  have hL : ∀ i j : Fin 3, i < j → L i j = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hdiag : ∀ i : Fin 3, 0 < L i i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hS : S.PosDef := posDef_mul_transpose_of_lowerTriangular hL hdiag
  have hS01 : S 0 1 ≠ 0 := by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, L]; norm_num
  have hX : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) P :=
    IsGaussian.hasGaussianLaw_id
  have hcov : TauCeti.covMatrix (P.map id) = L * Lᵀ := by
    rw [Measure.map_id]; ext i j
    rw [TauCeti.covMatrix_apply, covariance_eval_multivariateGaussian hS.posSemidef]
  have hα : ∀ i : Fin 2, ![(1 / 2 : ℝ), (1 / 3 : ℝ)] i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num
  exact ⟨hS, hS01,
    theorem_1_1 hX integral_id_multivariateGaussian (α₁ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩,
    theorem_1_3 hX integral_id_multivariateGaussian (hcov ▸ hS.submatrix (Fin.castSucc_injective 2))
      hα (α_last := (3 / 2 : ℝ)) (by norm_num),
    remark_1_4_ii_repaired hX integral_id_multivariateGaussian hL (fun i ↦ hdiag i.castSucc) hcov hα
      (α_last := (3 / 2 : ℝ)) (by norm_num)⟩

end Papers.arxiv_2308_13740
