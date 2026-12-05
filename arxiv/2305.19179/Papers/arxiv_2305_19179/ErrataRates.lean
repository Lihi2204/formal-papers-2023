module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.AcceleratedRates
public import Papers.arxiv_2305_19179.SubproblemsAndLinks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2305.19179v1` (Part II)

Concrete compiling counterexamples on `EuclideanSpace ℝ (Fin 2)` refuting the printed rate
constants in Theorem 5 (`\label{thm:rate_nonconvex}`) and Theorem 8 (`\label{thm:rate_acc_sketch}`)
of Damien Scieur, *Adaptive Quasi-Newton and Anderson Acceleration Framework with Explicit Global
(Accelerated) Convergence Rates* (`arXiv:2305.19179v1`), complementing `Errata.lean`.

## Main declarations

* `erratum_rate_nonconvex_factor_two`: refutes the printed nonconvex rate without the factor of
  `2` in front of `C₁` (`ms.tex:411-418`, `missingproofs.tex:867, 875, 908`) **even when `0 < L`
  and `0 < M₀ ≤ 2 L`** along a genuine `IsType1BacktrackTrajectory` (`d = 2`, `N = 1`, `t = 1`,
  `L = 1`, `M₀ = 2 M₁ < 2 L`, global lower bound `f_star ≤ f w`, all requirements holding for
  `0 ≤ i ≤ 1`).
* `erratum_rate_acc_sketch_denom_cube`: refutes the `(t + 1) ^ 3` denominator in the initial
  `\tilde λ` remainder term of `\label{thm:rate_acc_sketch}` (`ms.tex:442-453`,
  `missingproofs.tex:1075`) along an infinite `IsAccelTrajectory` (`d = N = 2`, `t = 1`, `L = 0`,
  `M₀ = 1`, `R = 1`) on a strongly convex radial quadratic with an ill-conditioned Pythagorean
  secant basis, where `f (x 1) - f xStar` exceeds the printed bound (`1.64x`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section TwoDimHelpers

private def e0_2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private def e1_2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma e0_2_apply : e0_2 0 = 1 ∧ e0_2 1 = 0 := by simp [e0_2]

private lemma e1_2_apply : e1_2 0 = 0 ∧ e1_2 1 = 1 := by simp [e1_2]

private lemma norm_e0_2 : ‖e0_2‖ = 1 := by simp [e0_2]

private lemma norm_e1_2 : ‖e1_2‖ = 1 := by simp [e1_2]

private lemma toLp_fin2_eq_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = a • e0_2 + b • e1_2 := by
  ext i; fin_cases i <;> simp [e0_2, e1_2]

private def coord2LM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coord2CLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ⟨coord2LM i, LinearMap.continuous_of_finiteDimensional (coord2LM i)⟩

private lemma coord2CLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coord2CLM i v = v i := rfl

private lemma hasDerivAt_comp_coord2 (φ : ℝ → ℝ) {φ' : ℝ} (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (hφ : HasDerivAt φ φ' (x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y i)) (φ' • coord2CLM i) x := by
  refine (hφ.comp_hasFDerivAt x (coord2CLM i).hasFDerivAt).congr_fderiv ?_
  ext v; simp [coord2CLM_apply]

private lemma hasGradientAt_fin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hf : HasFDerivAt f L x) (hL : ∀ v, L v = g₀ * v 0 + g₁ * v 1) :
    HasGradientAt f (WithLp.toLp 2 ![g₀, g₁]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  change L v = ⟪WithLp.toLp 2 ![g₀, g₁], v⟫_ℝ
  rw [hL v, PiLp.inner_apply, Fin.sum_univ_two]
  simp; ring

private lemma hasFDerivAt_fin2_vec {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {h00 h01 h10 h11 : ℝ}
    (hg₀ : HasFDerivAt g₀ L₀ x) (hg₁ : HasFDerivAt g₁ L₁ x)
    (hL₀ : ∀ v, L₀ v = h00 * v 0 + h01 * v 1)
    (hL₁ : ∀ v, L₁ v = h10 * v 0 + h11 * v 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![g₀ y, g₁ y])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) !![h00, h01; h10, h11]) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![g₀ y, g₁ y]) =
      fun y ↦ g₀ y • e0_2 + g₁ y • e1_2 := funext fun y ↦ toLp_fin2_eq_smul (g₀ y) (g₁ y)
  rw [hfun]
  refine ((hg₀.smul_const e0_2).add (hg₁.smul_const e1_2)).congr_fderiv ?_
  ext v i
  change (L₀ v • e0_2 + L₁ v • e1_2) i =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) !![h00, h01; h10, h11] v) i
  rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  fin_cases i
  · simp [e0_2_apply.1, e1_2_apply.1, hL₀ v, dotProduct, Fin.sum_univ_two]
  · simp [e0_2_apply.2, e1_2_apply.2, hL₁ v, dotProduct, Fin.sum_univ_two]

private lemma l2_opNorm_diag00_le (x : ℝ) :
    ‖(!![x, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ |x| := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg x) fun v ↦ ?_
  have hsq : ‖(!![x, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ ^ 2 ≤
      (|x| * ‖v‖) ^ 2 := by
    rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, mul_pow, sq_abs]
    nlinarith only [sq_nonneg x, sq_nonneg (v 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma l2_opNorm_symm2_le (x y : ℝ) :
    ‖(!![x, y; y, x] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ max |x + y| |x - y| := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (abs_nonneg _) (le_max_left _ _))
    fun v ↦ ?_
  set m : ℝ := max |x + y| |x - y|
  have hm1 : (x + y) ^ 2 ≤ m ^ 2 :=
    (sq_abs (x + y)) ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hm2 : (x - y) ^ 2 ≤ m ^ 2 :=
    (sq_abs (x - y)) ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hsq : ‖(!![x, y; y, x] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ ^ 2 ≤
      (m * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hpol : (x * v 0 + y * v 1) ^ 2 + (y * v 0 + x * v 1) ^ 2 =
        ((x + y) ^ 2 * (v 0 + v 1) ^ 2 + (x - y) ^ 2 * (v 0 - v 1) ^ 2) / 2 := by ring
    have hvpol : ((v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2) / 2 = (v 0) ^ 2 + (v 1) ^ 2 := by ring
    have hb1 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (v 0 + v 1))
    have hb2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg (v 0 - v 1))
    nlinarith only [hpol, hvpol, hb1, hb2]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (norm_nonneg _))).mp hsq

private lemma l2_opNorm_offdiag10 (b : ℝ) :
    ‖(!![(0 : ℝ), (0 : ℝ); b, (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)‖ = |b| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; b, 0]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg b) fun v ↦ ?_
    have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (|b| * ‖v‖) ^ 2 := by
      rw [mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, mul_pow, sq_abs]
      nlinarith only [sq_nonneg b, sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have h1 := norm_toEuclideanLin_le A e0_2
    have hAe : ‖A.toEuclideanLin e0_2‖ = |b| := by
      have hsq : ‖A.toEuclideanLin e0_2‖ ^ 2 = |b| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, e0_2_apply.1, e0_2_apply.2]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rwa [hAe, norm_e0_2, mul_one] at h1

private lemma l2_opNorm_offdiag01 (b : ℝ) :
    ‖(!![(0 : ℝ), b; (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)‖ = |b| := by
  have ht : (!![(0 : ℝ), b; (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![(0 : ℝ), (0 : ℝ); b, (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [ht, l2_opNorm_transpose, l2_opNorm_offdiag10]

private lemma l2_opNorm_col_unit {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖(!![a; b] : Matrix (Fin 2) (Fin 1) ℝ)‖ = 1 := by
  let D : Matrix (Fin 2) (Fin 1) ℝ := !![a; b]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hsq : ‖D.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [D, Matrix.toLpLin_apply, dotProduct, mul_pow, sq_abs]
      nlinarith only [hab, sq_nonneg (v 0)]
    change ‖D.toEuclideanLin v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have h1 := norm_toEuclideanLin_le D e
    have he : ‖e‖ = 1 := by simp [e]
    have hDe : ‖D.toEuclideanLin e‖ = 1 := by
      have hsq : ‖D.toEuclideanLin e‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simpa [D, e, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs] using hab
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rwa [he, hDe, mul_one] at h1

private lemma l2_opNorm_col0 : ‖(!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ)‖ = 1 :=
  l2_opNorm_col_unit (by norm_num)

private lemma l2_opNorm_col1 : ‖(!![(0 : ℝ); (1 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ)‖ = 1 :=
  l2_opNorm_col_unit (by norm_num)

end TwoDimHelpers

section ErratumTheorem5FactorTwo

private def ncA : ℝ := 1 / 2000

private def ncC : ℝ := 1 / 2

private def ncB : ℝ := 1 / 60

private def ncb₀ : ℝ := 49 / 16

private def ncK : ℝ := 100000000

private def nca : ℝ := 6 * ncA * ncC / (1 + ncC) ^ 4

private def nch : ℝ := 1 / 100000

private lemma nca_eq : nca = 1 / 3375 := by dsimp only [nca, ncA, ncC]; norm_num

private def ncPhi (u : ℝ) : ℝ :=
  (nca / 2) * u ^ 2 + ncA / (1 + ncC * u ^ 2) ^ 3

private def ncPhiDeriv (u : ℝ) : ℝ :=
  nca * u - 6 * ncA * ncC * u / (1 + ncC * u ^ 2) ^ 4

private def ncPhiDeriv2 (u : ℝ) : ℝ :=
  nca - 6 * ncA * ncC * (1 - 7 * ncC * u ^ 2) / (1 + ncC * u ^ 2) ^ 5

private def ncPhiDeriv3 (u : ℝ) : ℝ :=
  48 * ncA * ncC ^ 2 * u * (3 - 7 * ncC * u ^ 2) / (1 + ncC * u ^ 2) ^ 6

private lemma ncD_pos (u : ℝ) : 0 < 1 + ncC * u ^ 2 := by dsimp only [ncC]; positivity

private lemma ncPhi_hasDerivAt (u : ℝ) : HasDerivAt ncPhi (ncPhiDeriv u) u := by
  have hD : HasDerivAt (fun t : ℝ ↦ 1 + ncC * t ^ 2) (2 * ncC * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul ncC) using 1; ring
  have hpow3 : HasDerivAt (fun t : ℝ ↦ (1 + ncC * t ^ 2) ^ 3)
      (3 * (1 + ncC * u ^ 2) ^ 2 * (2 * ncC * u)) u := hD.pow 3
  have hinv3 : HasDerivAt (fun t : ℝ ↦ ncA / (1 + ncC * t ^ 2) ^ 3)
      ((0 * (1 + ncC * u ^ 2) ^ 3 -
        ncA * (3 * (1 + ncC * u ^ 2) ^ 2 * (2 * ncC * u))) /
          ((1 + ncC * u ^ 2) ^ 3) ^ 2) u :=
    (hasDerivAt_const u ncA).div hpow3 (pow_ne_zero 3 (ncD_pos u).ne')
  have hquad : HasDerivAt (fun t : ℝ ↦ (nca / 2) * t ^ 2) (nca * u) u := by
    convert (hasDerivAt_pow 2 u).const_mul (nca / 2) using 1; ring
  refine (hquad.add hinv3).congr_deriv ?_
  have hne := (ncD_pos u).ne'
  dsimp only [ncPhiDeriv]; field_simp [hne]; ring

private lemma ncPhiDeriv_hasDerivAt (u : ℝ) : HasDerivAt ncPhiDeriv (ncPhiDeriv2 u) u := by
  have hD : HasDerivAt (fun t : ℝ ↦ 1 + ncC * t ^ 2) (2 * ncC * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul ncC) using 1; ring
  have hpow4 : HasDerivAt (fun t : ℝ ↦ (1 + ncC * t ^ 2) ^ 4)
      (4 * (1 + ncC * u ^ 2) ^ 3 * (2 * ncC * u)) u := hD.pow 4
  have hnum : HasDerivAt (fun t : ℝ ↦ 6 * ncA * ncC * t) (6 * ncA * ncC) u := by
    simpa using (hasDerivAt_id u).const_mul (6 * ncA * ncC)
  have hdiv : HasDerivAt (fun t : ℝ ↦ 6 * ncA * ncC * t / (1 + ncC * t ^ 2) ^ 4)
      ((6 * ncA * ncC * (1 + ncC * u ^ 2) ^ 4 -
        6 * ncA * ncC * u * (4 * (1 + ncC * u ^ 2) ^ 3 * (2 * ncC * u))) /
          ((1 + ncC * u ^ 2) ^ 4) ^ 2) u :=
    hnum.div hpow4 (pow_ne_zero 4 (ncD_pos u).ne')
  have hlin : HasDerivAt (fun t : ℝ ↦ nca * t) nca u := by
    simpa using (hasDerivAt_id u).const_mul nca
  refine (hlin.sub hdiv).congr_deriv ?_
  have hne := (ncD_pos u).ne'
  dsimp only [ncPhiDeriv2]; field_simp [hne]; ring

private lemma ncPhiDeriv2_hasDerivAt (u : ℝ) : HasDerivAt ncPhiDeriv2 (ncPhiDeriv3 u) u := by
  have hD : HasDerivAt (fun t : ℝ ↦ 1 + ncC * t ^ 2) (2 * ncC * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul ncC) using 1; ring
  have hpow5 : HasDerivAt (fun t : ℝ ↦ (1 + ncC * t ^ 2) ^ 5)
      (5 * (1 + ncC * u ^ 2) ^ 4 * (2 * ncC * u)) u := hD.pow 5
  have hnum : HasDerivAt (fun t : ℝ ↦ 6 * ncA * ncC * (1 - 7 * ncC * t ^ 2))
      (6 * ncA * ncC * (-(14 * ncC * u))) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 7 * ncC * t ^ 2) (-(14 * ncC * u)) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul (7 * ncC))
        using 1; ring
    exact h1.const_mul (6 * ncA * ncC)
  have hdiv : HasDerivAt
      (fun t : ℝ ↦ 6 * ncA * ncC * (1 - 7 * ncC * t ^ 2) / (1 + ncC * t ^ 2) ^ 5)
      ((6 * ncA * ncC * (-(14 * ncC * u)) * (1 + ncC * u ^ 2) ^ 5 -
        6 * ncA * ncC * (1 - 7 * ncC * u ^ 2) *
          (5 * (1 + ncC * u ^ 2) ^ 4 * (2 * ncC * u))) /
        ((1 + ncC * u ^ 2) ^ 5) ^ 2) u :=
    hnum.div hpow5 (pow_ne_zero 5 (ncD_pos u).ne')
  refine ((hasDerivAt_const u nca).sub hdiv).congr_deriv ?_
  have hne := (ncD_pos u).ne'
  dsimp only [ncPhiDeriv3]; field_simp [hne]; ring

private lemma abs_ncPhiDeriv3_le (u : ℝ) : |ncPhiDeriv3 u| ≤ 1 / 10 := by
  set D : ℝ := 1 + ncC * u ^ 2
  have hD_pos : 0 < D := ncD_pos u
  have hD_ge1 : 1 ≤ D := by dsimp only [D, ncC]; nlinarith only [sq_nonneg u]
  have hu_le : |u| ≤ (3 / 4 : ℝ) * D := by
    have hsos : (3 / 4 : ℝ) * D - |u| = (3 / 8 : ℝ) * (|u| - 4 / 3) ^ 2 + 1 / 12 := by
      dsimp only [D, ncC]; rw [← sq_abs u]; ring
    linarith only [hsos, sq_nonneg (|u| - 4 / 3)]
  have hlin_le : |3 - 7 * ncC * u ^ 2| ≤ 7 * D :=
    abs_le.mpr ⟨by dsimp only [D, ncC]; nlinarith only [sq_nonneg u],
      by dsimp only [D, ncC]; nlinarith only [sq_nonneg u]⟩
  have hnum_abs : |48 * ncA * ncC ^ 2 * u * (3 - 7 * ncC * u ^ 2)| ≤
      (63 / 2000 : ℝ) * D ^ 2 := by
    have h0 : |48 * ncA * ncC ^ 2 * u * (3 - 7 * ncC * u ^ 2)| =
        (48 * ncA * ncC ^ 2) * (|u| * |3 - 7 * ncC * u ^ 2|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp only [ncA, ncC]; positivity)]; ring
    have hp := mul_le_mul hu_le hlin_le (abs_nonneg _) (by positivity)
    have hconst : 48 * ncA * ncC ^ 2 * (((3 / 4 : ℝ) * D) * (7 * D)) = (63 / 2000 : ℝ) * D ^ 2 := by
      dsimp only [ncA, ncC]; ring
    linarith only [h0, mul_le_mul_of_nonneg_left hp (by dsimp only [ncA, ncC]; positivity :
      0 ≤ 48 * ncA * ncC ^ 2), hconst]
  have hD6 : D ^ 2 ≤ D ^ 6 := by
    have hp := one_le_pow₀ hD_ge1 (n := 4); nlinarith only [hp, sq_nonneg D]
  calc |ncPhiDeriv3 u|
      = |48 * ncA * ncC ^ 2 * u * (3 - 7 * ncC * u ^ 2)| / D ^ 6 := by
        dsimp only [ncPhiDeriv3]; rw [abs_div, abs_of_pos (pow_pos hD_pos 6)]
    _ ≤ ((63 / 2000 : ℝ) * D ^ 2) / D ^ 6 := div_le_div_of_nonneg_right hnum_abs (by positivity)
    _ ≤ ((63 / 2000 : ℝ) * D ^ 6) / D ^ 6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD6 (by norm_num)) (by positivity)
    _ = 63 / 2000 := by field_simp [(pow_pos hD_pos 6).ne']
    _ ≤ 1 / 10 := by norm_num

private lemma ncPhiDeriv2_lip (u v : ℝ) :
    |ncPhiDeriv2 u - ncPhiDeriv2 v| ≤ (1 / 10 : ℝ) * |u - v| := by
  have hlt : ∀ a b : ℝ, a < b → |ncPhiDeriv2 b - ncPhiDeriv2 a| ≤ (1 / 10 : ℝ) * (b - a) := by
    intro a b hab
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope ncPhiDeriv2 ncPhiDeriv3 hab
      (fun x _ ↦ (ncPhiDeriv2_hasDerivAt x).continuousAt.continuousWithinAt)
      fun x _ ↦ ncPhiDeriv2_hasDerivAt x
    have hdiff : ncPhiDeriv2 b - ncPhiDeriv2 a = ncPhiDeriv3 c * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (abs_ncPhiDeriv3_le c) (sub_pos.mpr hab).le
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [abs_sub_comm (ncPhiDeriv2 u) (ncPhiDeriv2 v), abs_sub_comm u v,
      abs_of_pos (sub_pos.mpr huv)]
    exact hlt u v huv
  · simp
  · rw [abs_of_pos (sub_pos.mpr hvu)]; exact hlt v u hvu

private lemma ncPhi_ge_neg_one (u : ℝ) : ncPhi (-1) ≤ ncPhi u := by
  set s : ℝ := 1 + ncC * u ^ 2
  set t : ℝ := 1 + ncC
  have hs : 0 < s := ncD_pos u
  have ht : 0 < t := by dsimp only [t, ncC]; norm_num
  have hid : ncPhi u - ncPhi (-1) =
      ncA * (s - t) ^ 2 * (3 * s ^ 2 + 2 * t * s + t ^ 2) / (s ^ 3 * t ^ 4) := by
    have h1 : ncPhi u = (3 * ncA / t ^ 4) * (s - 1) + ncA / s ^ 3 := by
      dsimp only [ncPhi, nca, s, t, ncC]; field_simp [hs.ne', ht.ne']; ring
    have h2 : ncPhi (-1) = (3 * ncA / t ^ 4) * (t - 1) + ncA / t ^ 3 := by
      dsimp only [ncPhi, nca, t, ncC]; field_simp [ht.ne']; ring
    rw [h1, h2]; field_simp [hs.ne', ht.ne']; ring
  have hnn : 0 ≤ ncA * (s - t) ^ 2 * (3 * s ^ 2 + 2 * t * s + t ^ 2) / (s ^ 3 * t ^ 4) := by
    dsimp only [ncA]; positivity
  linarith only [hid, hnn]

/-- Nonconvex 2D counterexample objective for Theorem 5 (`\label{thm:rate_nonconvex}`):
smoothness constant `L = 1` with `M₀ < 2 * L` yet `‖∇f(x₁)‖` beats the printed factor-`1` bound. -/
def ncObj (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ncPhi (u 0) + ncb₀ * (u 0 * u 1) + (ncK / 2) * (u 1) ^ 2 -
    ncB * Real.pi * (u 1) + ncB * Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1)

private def ncGrad0 (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ncPhiDeriv (u 0) + ncb₀ * u 1 -
    ncB * Real.pi * Real.sin (Real.pi * u 0) * Real.sin (Real.pi * u 1)

private def ncGrad1 (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ncb₀ * u 0 + ncK * u 1 - ncB * Real.pi +
    ncB * Real.pi * Real.cos (Real.pi * u 0) * Real.cos (Real.pi * u 1)

private def ncHess (u : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ncPhiDeriv2 (u 0) - ncB * Real.pi ^ 2 * Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1),
     ncb₀ - ncB * Real.pi ^ 2 * Real.sin (Real.pi * u 0) * Real.cos (Real.pi * u 1);
     ncb₀ - ncB * Real.pi ^ 2 * Real.sin (Real.pi * u 0) * Real.cos (Real.pi * u 1),
     ncK - ncB * Real.pi ^ 2 * Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1)]

private lemma hasDerivAt_pi_mul (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
  simpa using (hasDerivAt_id t).const_mul Real.pi

private lemma hasFDerivAt_cos_pi (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * y i))
      ((-(Real.pi * Real.sin (Real.pi * u i))) • coord2CLM i) u := by
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * u i) * Real.pi) (u i) :=
    (Real.hasDerivAt_cos (Real.pi * u i)).comp (u i) (hasDerivAt_pi_mul (u i))
  exact hasDerivAt_comp_coord2 (fun t ↦ Real.cos (Real.pi * t)) i u (hc.congr_deriv (by ring))

private lemma hasFDerivAt_sin_pi (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * y i))
      ((Real.pi * Real.cos (Real.pi * u i)) • coord2CLM i) u := by
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * u i) * Real.pi) (u i) :=
    (Real.hasDerivAt_sin (Real.pi * u i)).comp (u i) (hasDerivAt_pi_mul (u i))
  exact hasDerivAt_comp_coord2 (fun t ↦ Real.sin (Real.pi * t)) i u (hs.congr_deriv (by ring))

private lemma ncObj_hasGradientAt (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ncObj (WithLp.toLp 2 ![ncGrad0 u, ncGrad1 u]) u := by
  have h0 := hasDerivAt_comp_coord2 ncPhi 0 u (ncPhi_hasDerivAt (u 0))
  have h1 := (((coord2CLM 0).hasFDerivAt (x := u)).mul
    ((coord2CLM 1).hasFDerivAt (x := u))).const_mul ncb₀
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (ncK / 2) * (y 1) ^ 2)
      ((ncK * u 1) • coord2CLM 1) u :=
    hasDerivAt_comp_coord2 (fun t : ℝ ↦ (ncK / 2) * t ^ 2) 1 u
      (((hasDerivAt_pow 2 (u 1)).const_mul (ncK / 2)).congr_deriv (by ring))
  have h3 := ((coord2CLM 1).hasFDerivAt (x := u)).const_mul (ncB * Real.pi)
  have h4 := ((hasFDerivAt_cos_pi 0 u).mul (hasFDerivAt_sin_pi 1 u)).const_mul ncB
  have hsum : HasFDerivAt ncObj _ u :=
    ((((h0.add h1).add h2).sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [ncObj]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, coord2CLM_apply]; ring)
  refine hasGradientAt_fin2 hsum fun v ↦ ?_
  dsimp only [ncGrad0, ncGrad1]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, coord2CLM_apply]; ring

private lemma gradient_ncObj (u : EuclideanSpace ℝ (Fin 2)) :
    gradient ncObj u = WithLp.toLp 2 ![ncGrad0 u, ncGrad1 u] :=
  (ncObj_hasGradientAt u).gradient

private lemma ncObj_hasFDerivAt_gradient (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient ncObj) (Matrix.toEuclideanCLM (𝕜 := ℝ) (ncHess u)) u := by
  rw [show gradient ncObj = fun y ↦ WithLp.toLp 2 ![ncGrad0 y, ncGrad1 y] from
    funext gradient_ncObj]
  have hsin0 := hasFDerivAt_sin_pi 0 u
  have hsin1 := hasFDerivAt_sin_pi 1 u
  have hcos0 := hasFDerivAt_cos_pi 0 u
  have hcos1 := hasFDerivAt_cos_pi 1 u
  have hg0 : HasFDerivAt ncGrad0
      ((ncPhiDeriv2 (u 0) • coord2CLM 0 + ncb₀ • coord2CLM 1) -
        (ncB * Real.pi) • (Real.sin (Real.pi * u 0) •
          ((Real.pi * Real.cos (Real.pi * u 1)) • coord2CLM 1) +
          Real.sin (Real.pi * u 1) • ((Real.pi * Real.cos (Real.pi * u 0)) • coord2CLM 0))) u :=
    (((hasDerivAt_comp_coord2 ncPhiDeriv 0 u (ncPhiDeriv_hasDerivAt (u 0))).add
      ((coord2CLM 1).hasFDerivAt.const_mul ncb₀)).sub
      ((hsin0.mul hsin1).const_mul (ncB * Real.pi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [ncGrad0, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, coord2CLM_apply]; ring)
  have hg1 : HasFDerivAt ncGrad1
      (((ncb₀ • coord2CLM 0 + ncK • coord2CLM 1) - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        (ncB * Real.pi) • (Real.cos (Real.pi * u 0) •
          ((-(Real.pi * Real.sin (Real.pi * u 1))) • coord2CLM 1) +
          Real.cos (Real.pi * u 1) • ((-(Real.pi * Real.sin (Real.pi * u 0))) • coord2CLM 0)))
      u :=
    ((((coord2CLM 0).hasFDerivAt.const_mul ncb₀).add
      ((coord2CLM 1).hasFDerivAt.const_mul ncK)).sub (hasFDerivAt_const (ncB * Real.pi) u) |>.add
      ((hcos0.mul hcos1).const_mul (ncB * Real.pi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        simp only [ncGrad1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, coord2CLM_apply]; ring)
  refine hasFDerivAt_fin2_vec hg0 hg1 ?_ ?_ <;> intro v <;>
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, coord2CLM_apply] <;> ring

private lemma ncObj_hasLipschitzHessian : TauCeti.HasLipschitzHessian 1 ncObj := by
  rw [TauCeti.hasLipschitzHessian_iff_fderiv]
  refine ⟨zero_le_one, fun u ↦ (ncObj_hasGradientAt u).differentiableAt,
    fun u ↦ (ncObj_hasFDerivAt_gradient u).differentiableAt, fun u v ↦ ?_⟩
  rw [(ncObj_hasFDerivAt_gradient u).fderiv, (ncObj_hasFDerivAt_gradient v).fderiv,
    ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
  set dx : ℝ := ncPhiDeriv2 (u 0) - ncPhiDeriv2 (v 0)
  set x : ℝ := ncB * Real.pi ^ 2 *
    (Real.cos (Real.pi * v 0) * Real.sin (Real.pi * v 1) -
      Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1))
  set y : ℝ := ncB * Real.pi ^ 2 *
    (Real.sin (Real.pi * v 0) * Real.cos (Real.pi * v 1) -
      Real.sin (Real.pi * u 0) * Real.cos (Real.pi * u 1))
  have hsplit : ncHess u - ncHess v =
      (!![dx, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) + !![x, y; y, x] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ncHess, dx, x, y] <;> ring
  have h1 : |dx| ≤ (1 / 10 : ℝ) * ‖u - v‖ := by
    have hc : |u 0 - v 0| ≤ ‖u - v‖ := by
      have hsq : |u 0 - v 0| ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    exact (ncPhiDeriv2_lip (u 0) (v 0)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi_le : Real.pi ≤ 16 / 5 := (Real.pi_lt_d2.le).trans (by norm_num)
  have hcoord_sum : |(v 0 - u 0) + (v 1 - u 1)| ≤ (3 / 2 : ℝ) * ‖u - v‖ := by
    have hsq : |v 0 - u 0 + (v 1 - u 1)| ^ 2 ≤ ((3 / 2 : ℝ) * ‖u - v‖) ^ 2 := by
      rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith only [sq_nonneg ((u 0 - v 0) - (u 1 - v 1)), sq_nonneg (u 0 - v 0),
        sq_nonneg (u 1 - v 1)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hcoord_diff : |(v 1 - u 1) - (v 0 - u 0)| ≤ (3 / 2 : ℝ) * ‖u - v‖ := by
    have hsq : |v 1 - u 1 - (v 0 - u 0)| ^ 2 ≤ ((3 / 2 : ℝ) * ‖u - v‖) ^ 2 := by
      rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith only [sq_nonneg ((u 0 - v 0) + (u 1 - v 1)), sq_nonneg (u 0 - v 0),
        sq_nonneg (u 1 - v 1)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have htrig_bd : ∀ a b : ℝ, |a - b| ≤ (3 / 2 : ℝ) * ‖u - v‖ →
      |ncB * Real.pi ^ 2 * (Real.sin (Real.pi * a) - Real.sin (Real.pi * b))| ≤
        (85 / 100 : ℝ) * ‖u - v‖ := fun a b hab ↦ by
    have hB_nn : 0 ≤ ncB := by dsimp only [ncB]; positivity
    have hsin : |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| ≤ Real.pi * |a - b| :=
      (Real.abs_sin_sub_sin_le _ _).trans_eq <| by
        rw [← mul_sub, abs_mul, abs_of_nonneg hpi_nn]
    have hpi3 : Real.pi ^ 3 ≤ (16 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hpi_nn hpi_le 3
    have hnum : ncB * (16 / 5 : ℝ) ^ 3 * (3 / 2 : ℝ) ≤ 85 / 100 := by
      dsimp only [ncB]; norm_num
    calc |ncB * Real.pi ^ 2 * (Real.sin (Real.pi * a) - Real.sin (Real.pi * b))|
        = ncB * Real.pi ^ 2 * |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ncB * Real.pi ^ 2 * (Real.pi * |a - b|) := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ ncB * Real.pi ^ 2 * (Real.pi * ((3 / 2 : ℝ) * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hpi_nn) (by positivity)
      _ = ncB * Real.pi ^ 3 * (3 / 2 : ℝ) * ‖u - v‖ := by ring
      _ ≤ ncB * (16 / 5 : ℝ) ^ 3 * (3 / 2 : ℝ) * ‖u - v‖ := by gcongr
      _ ≤ (85 / 100 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hnum (norm_nonneg _)
  have hxy_id : x + y = ncB * Real.pi ^ 2 *
      (Real.sin (Real.pi * (v 0 + v 1)) - Real.sin (Real.pi * (u 0 + u 1))) := by
    dsimp only [x, y]; rw [mul_add, mul_add, Real.sin_add, Real.sin_add]; ring
  have hxy_sub_id : x - y = ncB * Real.pi ^ 2 *
      (Real.sin (Real.pi * (v 1 - v 0)) - Real.sin (Real.pi * (u 1 - u 0))) := by
    dsimp only [x, y]
    rw [mul_sub Real.pi (v 1) (v 0), mul_sub Real.pi (u 1) (u 0), Real.sin_sub, Real.sin_sub]
    ring
  have hsum_le : |x + y| ≤ (85 / 100 : ℝ) * ‖u - v‖ :=
    hxy_id ▸ htrig_bd (v 0 + v 1) (u 0 + u 1)
      (by convert hcoord_sum using 2; ring)
  have hdiff_le : |x - y| ≤ (85 / 100 : ℝ) * ‖u - v‖ :=
    hxy_sub_id ▸ htrig_bd (v 1 - v 0) (u 1 - u 0)
      (by convert hcoord_diff using 2; ring)
  have h2 : ‖(!![x, y; y, x] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ (85 / 100 : ℝ) * ‖u - v‖ :=
    (l2_opNorm_symm2_le x y).trans (max_le hsum_le hdiff_le)
  have htri : ‖ncHess u - ncHess v‖ ≤
      ‖(!![dx, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)‖ +
        ‖(!![x, y; y, x] : Matrix (Fin 2) (Fin 2) ℝ)‖ := hsplit ▸ norm_add_le _ _
  have h1' : ‖(!![dx, (0 : ℝ); (0 : ℝ), (0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      (1 / 10 : ℝ) * ‖u - v‖ := (l2_opNorm_diag00_le dx).trans h1
  linarith only [htri, h1', h2, norm_nonneg (u - v)]

private lemma ncObj_lower_bound (u : EuclideanSpace ℝ (Fin 2)) :
    nca - 1 / 1000000 ≤ ncObj u := by
  have hB_nn : 0 ≤ ncB := by dsimp only [ncB]; positivity
  have hpi_le : Real.pi ≤ 16 / 5 := (Real.pi_lt_d2.le).trans (by norm_num)
  have hsin_le : |Real.sin (Real.pi * u 1)| ≤ Real.pi * |u 1| := by
    have h1 := Real.abs_sin_le_abs (x := Real.pi * u 1)
    rwa [abs_mul, abs_of_nonneg Real.pi_pos.le] at h1
  have htrig : |ncB * Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1)| ≤
      ncB * (16 / 5) * |u 1| := by
    calc |ncB * Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1)|
        = ncB * |Real.cos (Real.pi * u 0)| * |Real.sin (Real.pi * u 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB_nn]
      _ ≤ ncB * 1 * (Real.pi * |u 1|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hB_nn) hsin_le
            (abs_nonneg _) (by positivity)
      _ ≤ ncB * (16 / 5) * |u 1| := by
          rw [mul_one, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_le hB_nn)
            (abs_nonneg (u 1))
  have hcross : ncb₀ * (u 0 * u 1) - ncB * Real.pi * u 1 +
      ncB * Real.cos (Real.pi * u 0) * Real.sin (Real.pi * u 1) ≥
      -(ncb₀ * |u 0| + 2 * ncB * (16 / 5)) * |u 1| := by
    have h1 : -(ncb₀ * |u 0| * |u 1|) ≤ ncb₀ * (u 0 * u 1) := by
      have ha : |ncb₀ * (u 0 * u 1)| = ncb₀ * |u 0| * |u 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by dsimp only [ncb₀]; positivity)]; ring
      linarith only [(abs_le.mp ha.le).1]
    have h2 : -(ncB * (16 / 5) * |u 1|) ≤ -(ncB * Real.pi * u 1) := by
      have ha : |ncB * Real.pi * u 1| = ncB * Real.pi * |u 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hB_nn, abs_of_nonneg Real.pi_pos.le]
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_le hB_nn)
        (abs_nonneg (u 1))
      linarith only [(abs_le.mp (ha.le.trans hb)).2]
    linarith only [h1, h2, (abs_le.mp htrig).1]
  have hphi_neg1 : ncPhi (-1) = nca := by dsimp only [ncPhi, nca, ncA, ncC]; norm_num
  rcases le_or_gt |u 0| 2 with hle2 | hgt2
  · have hlin : ncb₀ * |u 0| + 2 * ncB * (16 / 5) ≤ 10 := by
      dsimp only [ncb₀, ncB]; linarith only [hle2]
    have hquad : -(1 / 1000000 : ℝ) ≤
        (ncK / 2) * (u 1) ^ 2 - (ncb₀ * |u 0| + 2 * ncB * (16 / 5)) * |u 1| := by
      have hsq : 0 ≤ (ncK / 2) * (|u 1| - 10 / ncK) ^ 2 := by dsimp only [ncK]; positivity
      have hexp : (ncK / 2) * (u 1) ^ 2 - 10 * |u 1| =
          (ncK / 2) * (|u 1| - 10 / ncK) ^ 2 - 50 / ncK := by
        dsimp only [ncK]; rw [← sq_abs (u 1)]; ring
      have h50 : -(1 / 1000000 : ℝ) ≤ -(50 / ncK) := by dsimp only [ncK]; norm_num
      linarith only [hsq, hexp, h50, mul_le_mul_of_nonneg_right hlin (abs_nonneg (u 1))]
    have hphi : nca ≤ ncPhi (u 0) := hphi_neg1 ▸ ncPhi_ge_neg_one (u 0)
    dsimp only [ncObj]; linarith only [hphi, hcross, hquad]
  · have hlin : ncb₀ * |u 0| + 2 * ncB * (16 / 5) ≤ 4 * |u 0| := by
      dsimp only [ncb₀, ncB]; linarith only [hgt2]
    have hquad : -(8 / 100000000 : ℝ) * (u 0) ^ 2 ≤
        (ncK / 2) * (u 1) ^ 2 - (ncb₀ * |u 0| + 2 * ncB * (16 / 5)) * |u 1| := by
      have hsq : 0 ≤ (ncK / 2) * (|u 1| - 4 * |u 0| / ncK) ^ 2 := by dsimp only [ncK]; positivity
      have hexp : (ncK / 2) * (u 1) ^ 2 - (4 * |u 0|) * |u 1| =
          (ncK / 2) * (|u 1| - 4 * |u 0| / ncK) ^ 2 - (8 / 100000000 : ℝ) * (u 0) ^ 2 := by
        dsimp only [ncK]; rw [← sq_abs (u 0), ← sq_abs (u 1)]; ring
      linarith only [hsq, hexp, mul_le_mul_of_nonneg_right hlin (abs_nonneg (u 1))]
    have hphi_ge : nca + (8 / 100000000 : ℝ) * (u 0) ^ 2 ≤ ncPhi (u 0) := by
      have hterm : 0 ≤ ncA / (1 + ncC * (u 0) ^ 2) ^ 3 := by
        have := ncD_pos (u 0); dsimp only [ncA]; positivity
      have h4 : 4 ≤ (u 0) ^ 2 := by nlinarith only [hgt2, sq_abs (u 0)]
      have hphi_sq : (nca / 2) * (u 0) ^ 2 ≤ ncPhi (u 0) := by
        dsimp only [ncPhi]; linarith only [hterm]
      rw [nca_eq] at hphi_sq ⊢; nlinarith only [h4, hphi_sq]
    dsimp only [ncObj]; linarith only [hphi_ge, hcross, hquad]

private def ncG00 : ℝ :=
  nca - 6 * ncA * ncC / (1 + ncC * nch ^ 2) ^ 4

private def ncM₁ : ℝ :=
  -2 * ncG00 / (1 + nch)

private lemma ncG00_neg : ncG00 < 0 := by
  have h1 : 1 + ncC * nch ^ 2 < 1 + ncC := by dsimp only [ncC, nch]; norm_num
  have h4 := pow_lt_pow_left₀ h1 (ncD_pos nch).le (by norm_num : 4 ≠ 0)
  have hdiv : 6 * ncA * ncC / (1 + ncC) ^ 4 < 6 * ncA * ncC / (1 + ncC * nch ^ 2) ^ 4 :=
    div_lt_div_of_pos_left (by dsimp only [ncA, ncC]; positivity)
      (pow_pos (ncD_pos nch) 4) h4
  change nca - 6 * ncA * ncC / (1 + ncC * nch ^ 2) ^ 4 < 0
  dsimp only [nca] at hdiv ⊢; linarith only [hdiv]

private lemma ncM₁_pos : 0 < ncM₁ := by
  have h1 : (0 : ℝ) < 1 + nch := by dsimp only [nch]; norm_num
  dsimp only [ncM₁]; exact div_pos (by linarith only [ncG00_neg]) h1

private lemma ncM₁_lt_one : ncM₁ < 1 := by
  dsimp only [ncM₁, ncG00, nca, ncA, ncC, nch]; norm_num

private lemma ncG00_add_eq : ncG00 + ncM₁ * nch / 2 = -ncM₁ / 2 := by
  have h1 : (1 + nch) ≠ 0 := by dsimp only [nch]; norm_num
  dsimp only [ncM₁]; field_simp [h1]; ring

private lemma ncObj_zero_eq : ncObj 0 = ncA := by simp [ncObj, ncPhi]

private lemma ncObj_neg_e0_eq : ncObj (-e0_2) = nca := by
  have hc0 : (-e0_2 : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by simp [e0_2_apply.1]
  have hc1 : (-e0_2 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e0_2_apply.2]
  simp only [ncObj, hc0, hc1, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Real.sin_zero]
  dsimp only [ncPhi, nca, ncA, ncC]; norm_num

/-- **Erratum (`ms.tex:411-418`, `\label{thm:rate_nonconvex}`; `missingproofs.tex:867, 875, 908`):**
even when `0 < L` and `0 < M₀ ≤ 2 * L`, dropping the factor of `2` in front of `C₁` makes the
printed nonconvex global convergence bound false along a genuine backtracking Type I trajectory on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum_rate_nonconvex_factor_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (L M_min δ κ f_star : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (y z : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2))
      (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin 1)),
      0 < L ∧ 0 < M 0 ∧ M 0 ≤ 2 * L ∧ 0 < M_min ∧ 0 ≤ δ ∧ 0 ≤ κ ∧
      TauCeti.HasLipschitzHessian L f ∧
      (∀ w, f_star ≤ f w) ∧
      (∀ i ≤ 1, M_min ≤ M i) ∧
      (∀ i < 1, M (i + 1) ≤ 2 * L) ∧
      IsType1BacktrackTrajectory f x y z M k α 1 ∧
      (∀ i ≤ 1, ReqProjectorGrad f (dirMatrix (y i) (z i)) (x i)) ∧
      (∀ i ≤ 1, ReqBoundedEpsilon (dirMatrix (y i) (z i)) (errorVector (y i) (z i) (x i)) δ) ∧
      (∀ i ≤ 1, ReqBoundedCond (dirMatrix (y i) (z i)) κ) ∧
      (let C₁ := nonconvexRateConst f y z x L δ κ 1
       max ((3 * L / (1 : ℝ) ^ ((2 : ℝ) / 3)) *
           (12 * (f (x 0) - f_star) / M_min) ^ ((2 : ℝ) / 3))
         ((C₁ / (1 : ℝ) ^ ((1 : ℝ) / 3)) *
           (12 * (f (x 0) - f_star) / M_min) ^ ((1 : ℝ) / 3)) <
         Finset.inf' (Finset.Icc 1 1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
           (fun i ↦ ‖gradient f (x i)‖)) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then 0 else -e0_2
  let y : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun i _ ↦
    if i = 0 then nch • e0_2 else -e0_2 + nch • e1_2
  let z : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ x i
  let M : ℕ → ℝ := fun i ↦ if i = 0 then 2 * ncM₁ else ncM₁
  let k : ℕ → ℕ := fun _ ↦ 1
  let α : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-1]
  let D₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let D₁ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  have hh_ne : nch ≠ 0 := by dsimp only [nch]; norm_num
  have hD₀ : dirMatrix (y 0) (z 0) = D₀ := by
    have hdiff : y 0 0 - z 0 0 = nch • e0_2 := by simp [y, z, x]
    have hnorm : ‖y 0 0 - z 0 0‖ = nch := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by dsimp only [nch]; positivity), norm_e0_2,
        mul_one]
    ext a b
    have hb : b = 0 := Subsingleton.elim b 0
    subst hb; rw [dirMatrix_apply, hnorm, hdiff, PiLp.smul_apply, smul_eq_mul]
    fin_cases a <;> simp [D₀, e0_2_apply.1, e0_2_apply.2, div_self hh_ne]
  have hD₁ : dirMatrix (y 1) (z 1) = D₁ := by
    have hdiff : y 1 0 - z 1 0 = nch • e1_2 := by simp [y, z, x]
    have hnorm : ‖y 1 0 - z 1 0‖ = nch := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by dsimp only [nch]; positivity), norm_e1_2,
        mul_one]
    ext a b
    have hb : b = 0 := Subsingleton.elim b 0
    subst hb; rw [dirMatrix_apply, hnorm, hdiff, PiLp.smul_apply, smul_eq_mul]
    fin_cases a <;> simp [D₁, e1_2_apply.1, e1_2_apply.2, div_self hh_ne]
  have hD₀D₀ : D₀ᵀ * D₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hD₁D₁ : D₁ᵀ * D₁ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₀_mat : gramProj D₀ = !![1, 0; 0, 0] := by
    rw [gramProj_def, hD₀D₀, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₀, Matrix.mul_apply]
  have hP₁_mat : gramProj D₁ = !![0, 0; 0, 1] := by
    rw [gramProj_def, hD₁D₁, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply]
  have hgrad0 : gradient ncObj 0 = 0 := by
    rw [gradient_ncObj]; ext i; fin_cases i <;> simp [ncGrad0, ncGrad1, ncPhiDeriv]
  have hgrad_h0 : gradient ncObj (nch • e0_2) =
      WithLp.toLp 2 ![ncPhiDeriv nch, ncb₀ * nch - ncB * Real.pi +
        ncB * Real.pi * Real.cos (Real.pi * nch)] := by
    rw [gradient_ncObj]
    have hc0 : (nch • e0_2 : EuclideanSpace ℝ (Fin 2)) 0 = nch := by simp [e0_2_apply.1]
    have hc1 : (nch • e0_2 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e0_2_apply.2]
    ext i; fin_cases i <;> simp [ncGrad0, ncGrad1, hc0, hc1]
  have hgrad_x1 : gradient ncObj (-e0_2) = WithLp.toLp 2 ![0, -(ncb₀ + 2 * ncB * Real.pi)] := by
    rw [gradient_ncObj]
    have hc0 : (-e0_2 : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by simp [e0_2_apply.1]
    have hc1 : (-e0_2 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e0_2_apply.2]
    have hphi1 : ncPhiDeriv (-1) = 0 := by dsimp only [ncPhiDeriv, nca, ncA, ncC]; norm_num
    ext i; fin_cases i
    · simp [ncGrad0, hc0, hc1, hphi1]
    · simp [ncGrad1, hc0, hc1]; ring
  have hG₀ : gradDiffMatrix ncObj (y 0) (z 0) 0 0 = ncG00 := by
    have hnorm : ‖y 0 0 - z 0 0‖ = nch := by
      have hdiff : y 0 0 - z 0 0 = nch • e0_2 := by simp [y, z, x]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by dsimp only [nch]; positivity), norm_e0_2,
        mul_one]
    rw [gradDiffMatrix_apply, hnorm, show y 0 0 = nch • e0_2 by simp [y],
      show z 0 0 = 0 by simp [z, x], hgrad_h0, hgrad0]
    simp only [Matrix.cons_val_zero, sub_zero]
    dsimp only [ncG00, ncPhiDeriv]; field_simp [hh_ne]
  have hT1_mat : type1Matrix D₀ (gradDiffMatrix ncObj (y 0) (z 0)) (errorVector (y 0) (z 0) (x 0))
      ncM₁ = !![-ncM₁ / 2] := by
    have hε0 : errorVector (y 0) (z 0) (x 0) = WithLp.toLp 2 ![nch] := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hdiff : y 0 0 - z 0 0 = nch • e0_2 := by simp [y, z, x]
      have hnorm : ‖y 0 0 - z 0 0‖ = nch := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by dsimp only [nch]; positivity), norm_e0_2,
          mul_one]
      rw [errorVector_apply, hnorm, show z 0 0 = x 0 by simp [z], sub_self, norm_zero, mul_zero,
        add_zero]; rfl
    have hε_norm : ‖errorVector (y 0) (z 0) (x 0)‖ = nch := by
      have hsq : ‖errorVector (y 0) (z 0) (x 0)‖ ^ 2 = nch ^ 2 := by
        rw [hε0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (by dsimp only [nch]; positivity)).mp hsq
    rw [type1Matrix_def, l2_opNorm_col0, hε_norm, mul_one]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq, D₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [hG₀]; ring_nf; linarith only [ncG00_add_eq]
  have hacc0 : BacktrackAccept ncObj (y 0) (z 0) (x 0) ncM₁ (α 0) (x 1) := by
    have hx1 : x 1 = x 0 + (dirMatrix (y 0) (z 0)).toEuclideanLin (α 0) := by
      rw [hD₀]; ext i; fin_cases i <;> simp [x, α, D₀, e0_2_apply.1, e0_2_apply.2]
    have hmodel : ∀ β : EuclideanSpace ℝ (Fin 1),
        type1Model ncObj (dirMatrix (y 0) (z 0)) (gradDiffMatrix ncObj (y 0) (z 0))
          (errorVector (y 0) (z 0) (x 0)) ncM₁ (x 0) β =
          ncObj 0 - (ncM₁ / 4) * (β 0) ^ 2 + (ncM₁ / 6) * |β 0| ^ 3 := fun β ↦ by
      have hDβ : D₀.toEuclideanLin β = (β 0) • e0_2 := by
        ext i; fin_cases i <;> simp [D₀, e0_2_apply.1, e0_2_apply.2, Matrix.vecHead]
      have hnDβ : ‖D₀.toEuclideanLin β‖ = |β 0| := by
        rw [hDβ, norm_smul, Real.norm_eq_abs, norm_e0_2, mul_one]
      have hgin : ⟪gradient ncObj (x 0), D₀.toEuclideanLin β⟫_ℝ = 0 := by
        rw [show x 0 = 0 from rfl, hgrad0, inner_zero_left]
      have hHin : ⟪β, (!![-ncM₁ / 2] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin β⟫_ℝ =
          (-ncM₁ / 2) * (β 0) ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp [Matrix.toLpLin_apply, dotProduct]; ring
      rw [type1Model_def, hD₀, hT1_mat, hgin, show x 0 = 0 from rfl, hHin, hnDβ]; ring
    have hmin : IsMinOn (type1Model ncObj (dirMatrix (y 0) (z 0))
        (gradDiffMatrix ncObj (y 0) (z 0)) (errorVector (y 0) (z 0) (x 0)) ncM₁ (x 0))
        Set.univ (α 0) := fun β _ ↦ by
      change type1Model ncObj _ _ _ ncM₁ (x 0) (α 0) ≤ type1Model ncObj _ _ _ ncM₁ (x 0) β
      rw [hmodel (α 0), hmodel β, show α 0 0 = -1 from rfl]
      set b : ℝ := β 0
      have hval : ncObj 0 - (ncM₁ / 4) * (-1 : ℝ) ^ 2 + (ncM₁ / 6) * |(-1 : ℝ)| ^ 3 =
          ncObj 0 - ncM₁ / 12 := by norm_num only; ring
      rw [hval]
      have hsos : (ncObj 0 - (ncM₁ / 4) * b ^ 2 + (ncM₁ / 6) * |b| ^ 3) - (ncObj 0 - ncM₁ / 12) =
          (ncM₁ / 12) * ((|b| - 1) ^ 2 * (2 * |b| + 1)) := by
        rw [← sq_abs b]; ring
      have hnn : 0 ≤ (ncM₁ / 12) * ((|b| - 1) ^ 2 * (2 * |b| + 1)) :=
        mul_nonneg (div_nonneg ncM₁_pos.le (by norm_num))
          (mul_nonneg (sq_nonneg _) (by linarith only [abs_nonneg b]))
      linarith only [hsos, hnn]
    have hval_acc : ncObj (x 1) ≤ type1Model ncObj (dirMatrix (y 0) (z 0))
        (gradDiffMatrix ncObj (y 0) (z 0)) (errorVector (y 0) (z 0) (x 0)) ncM₁ (x 0) (α 0) := by
      rw [hmodel (α 0), show α 0 0 = -1 from rfl, show x 1 = -e0_2 from rfl, ncObj_zero_eq,
        ncObj_neg_e0_eq, nca_eq]
      have hM_ub : ncM₁ < 2 * (65 / 54000 : ℝ) := by
        have hD_ge : (1 : ℝ) ≤ (1 + ncC * nch ^ 2) ^ 4 :=
          one_le_pow₀ (by dsimp only [ncC, nch]; norm_num)
        have hdiv_le : 6 * ncA * ncC / (1 + ncC * nch ^ 2) ^ 4 ≤ 6 * ncA * ncC :=
          div_le_self (by dsimp only [ncA, ncC]; positivity) hD_ge
        have hG_ge : -(65 / 54000 : ℝ) ≤ ncG00 := by
          dsimp only [ncG00]; rw [nca_eq]
          have h6 : 6 * ncA * ncC = 3 / 2000 := by dsimp only [ncA, ncC]; norm_num
          linarith only [hdiv_le, h6]
        have hh_gt : (1 : ℝ) < 1 + nch := by dsimp only [nch]; norm_num
        dsimp only [ncM₁]
        exact (div_lt_self (by linarith only [ncG00_neg]) hh_gt).trans_le
          (by linarith only [hG_ge])
      dsimp only [ncA]; linarith only [hM_ub]
    exact ⟨hx1, hmin, hval_acc⟩
  have htraj : IsType1BacktrackTrajectory ncObj x y z M k α 1 := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨le_rfl, by simp [M, k], hacc0, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  have hP : ∀ i ≤ 1, ReqProjectorGrad ncObj (dirMatrix (y i) (z i)) (x i) := fun i hi ↦ by
    interval_cases i
    · rw [reqProjectorGrad_iff, show x 0 = 0 from rfl, hgrad0, map_zero]
    · rw [reqProjectorGrad_iff, hD₁, hP₁_mat, show x 1 = -e0_2 from rfl, hgrad_x1]
      ext j; fin_cases j <;> simp [Matrix.toLpLin_apply]
  have hε : ∀ i ≤ 1, ReqBoundedEpsilon (dirMatrix (y i) (z i))
      (errorVector (y i) (z i) (x i)) nch := fun i hi ↦ by
    have hεi : ∀ j ≤ 1, ‖errorVector (y j) (z j) (x j)‖ = nch := fun j _ ↦ by
      have hzx : z j 0 - x j = 0 := by simp [z]
      have hdiff : ‖y j 0 - z j 0‖ = nch := by
        interval_cases j
        · have hd : y 0 0 - z 0 0 = nch • e0_2 := by simp [y, z, x]
          rw [hd, norm_smul, Real.norm_of_nonneg (by dsimp only [nch]; positivity), norm_e0_2,
            mul_one]
        · have hd : y 1 0 - z 1 0 = nch • e1_2 := by simp [y, z, x]
          rw [hd, norm_smul, Real.norm_of_nonneg (by dsimp only [nch]; positivity), norm_e1_2,
            mul_one]
      have hε0 : errorVector (y j) (z j) (x j) 0 = nch := by
        rw [errorVector_apply, hdiff, hzx, norm_zero, mul_zero, add_zero]
      have hsq : ‖errorVector (y j) (z j) (x j)‖ ^ 2 = nch ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hε0, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (by dsimp only [nch]; positivity)).mp hsq
    rw [reqBoundedEpsilon_iff, hεi i hi]
    refine ⟨by dsimp only [nch]; positivity, ?_⟩
    interval_cases i
    · rw [hD₀, l2_opNorm_col0, mul_one]
    · rw [hD₁, l2_opNorm_col1, mul_one]
  have hκ : ∀ i ≤ 1, ReqBoundedCond (dirMatrix (y i) (z i)) 1 := fun i hi ↦ by
    rw [reqBoundedCond_iff]
    interval_cases i
    · rw [hD₀]; refine ⟨by rw [hD₀D₀]; exact isUnit_one, ?_⟩
      rw [condNumber_def, pseudoInvLeft_def, hD₀D₀, inv_one, Matrix.one_mul, l2_opNorm_transpose,
        l2_opNorm_col0, mul_one]
    · rw [hD₁]; refine ⟨by rw [hD₁D₁]; exact isUnit_one, ?_⟩
      rw [condNumber_def, pseudoInvLeft_def, hD₁D₁, inv_one, Matrix.one_mul, l2_opNorm_transpose,
        l2_opNorm_col1, mul_one]
  refine ⟨ncObj, 1, ncM₁, nch, 1, nca - 1 / 1000000, x, y, z, M, k, α,
    zero_lt_one, by change 0 < 2 * ncM₁; positivity [ncM₁_pos], ?_, ncM₁_pos,
    by dsimp only [nch]; positivity, zero_le_one, ncObj_hasLipschitzHessian,
    ncObj_lower_bound, fun i hi ↦ by
      interval_cases i
      · change ncM₁ ≤ 2 * ncM₁; linarith only [ncM₁_pos]
      · exact le_rfl,
    fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      change ncM₁ ≤ 2 * 1; linarith only [ncM₁_lt_one],
    htraj, hP, hε, hκ, ?_⟩
  · change 2 * ncM₁ ≤ 2 * 1; linarith only [ncM₁_lt_one]
  · intro C₁
    have hH_eq : ∀ u, hessianMatrix ncObj u = ncHess u := fun u ↦ by
      ext i j
      rw [hessianMatrix_apply, ← TauCeti.fderiv_gradient, (ncObj_hasFDerivAt_gradient u).fderiv,
        Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      fin_cases i <;> fin_cases j <;> simp [ncHess, Matrix.mulVec, dotProduct]
    have hsup0 : ‖(1 - gramProj (dirMatrix (y 0) (z 0))) * hessianMatrix ncObj (x 0) *
        gramProj (dirMatrix (y 0) (z 0))‖ = ncb₀ := by
      rw [hD₀, hP₀_mat, hH_eq, show x 0 = 0 from rfl]
      have hmat : (1 - !![1, 0; 0, 0]) * ncHess 0 * !![1, 0; 0, 0] =
          !![(0 : ℝ), (0 : ℝ); ncb₀, (0 : ℝ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ncHess, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmat, l2_opNorm_offdiag10, abs_of_pos (by dsimp only [ncb₀]; positivity)]
    have hsup1 : ‖(1 - gramProj (dirMatrix (y 1) (z 1))) * hessianMatrix ncObj (x 1) *
        gramProj (dirMatrix (y 1) (z 1))‖ = ncb₀ := by
      rw [hD₁, hP₁_mat, hH_eq, show x 1 = -e0_2 from rfl]
      have hmat : (1 - !![0, 0; 0, 1]) * ncHess (-e0_2) * !![0, 0; 0, 1] =
          !![(0 : ℝ), ncb₀; (0 : ℝ), (0 : ℝ)] := by
        have hc0 : (-e0_2 : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by simp [e0_2_apply.1]
        have hc1 : (-e0_2 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e0_2_apply.2]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ncHess, hc0, hc1, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmat, l2_opNorm_offdiag01, abs_of_pos (by dsimp only [ncb₀]; positivity)]
    have hC₁_eq : C₁ = ncb₀ + (3 / 2 : ℝ) * nch := by
      dsimp only [C₁]; rw [nonconvexRateConst_def]
      have hsup : Finset.sup' (Finset.range (1 + 1)) ⟨0, Finset.mem_range.mpr (by norm_num)⟩
          (fun i ↦ ‖(1 - gramProj (dirMatrix (y i) (z i))) * hessianMatrix ncObj (x i) *
            gramProj (dirMatrix (y i) (z i))‖) = ncb₀ := by
        refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
        · have hi' : i = 0 ∨ i = 1 := by have := Finset.mem_range.mp hi; omega
          rcases hi' with rfl | rfl <;> [rw [hsup0]; rw [hsup1]]
        · exact hsup0 ▸ Finset.le_sup' (fun i ↦ ‖(1 - gramProj (dirMatrix (y i) (z i))) *
            hessianMatrix ncObj (x i) * gramProj (dirMatrix (y i) (z i))‖)
            (Finset.mem_range.mpr (by norm_num : (0 : ℕ) < 1 + 1))
      rw [hsup]; ring
    have hrat_le : 12 * (ncObj (x 0) - (nca - 1 / 1000000)) / ncM₁ ≤ (101 / 100 : ℝ) ^ 3 := by
      rw [show x 0 = 0 from rfl, ncObj_zero_eq, div_le_iff₀ ncM₁_pos]
      dsimp only [ncM₁, ncG00, nca, ncA, ncC, nch]; norm_num
    have hrat_nn : 0 ≤ 12 * (ncObj (x 0) - (nca - 1 / 1000000)) / ncM₁ := by
      rw [show x 0 = 0 from rfl, ncObj_zero_eq]
      exact div_nonneg (by dsimp only [nca, ncA, ncC]; norm_num) ncM₁_pos.le
    have hr1 : (12 * (ncObj (x 0) - (nca - 1 / 1000000)) / ncM₁) ^ ((1 : ℝ) / 3) ≤
        101 / 100 := by
      refine (Real.rpow_le_rpow hrat_nn hrat_le (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq ?_
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hr2 : (12 * (ncObj (x 0) - (nca - 1 / 1000000)) / ncM₁) ^ ((2 : ℝ) / 3) ≤
        (101 / 100 : ℝ) ^ 2 := by
      refine (Real.rpow_le_rpow hrat_nn hrat_le (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans_eq ?_
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
    have hb1 : (3 * (1 : ℝ) / (1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (12 * (ncObj (x 0) - (nca - 1 / 1000000)) / ncM₁) ^ ((2 : ℝ) / 3) ≤ 3.0603 := by
      rw [Real.one_rpow, div_one]
      linarith only [mul_le_mul_of_nonneg_left hr2 (by norm_num : (0 : ℝ) ≤ 3 * 1)]
    have hb2 : (C₁ / (1 : ℝ) ^ ((1 : ℝ) / 3)) *
        (12 * (ncObj (x 0) - (nca - 1 / 1000000)) / ncM₁) ^ ((1 : ℝ) / 3) ≤ 3.10 := by
      rw [Real.one_rpow, div_one, hC₁_eq]
      have hm := mul_le_mul_of_nonneg_left hr1 (by dsimp only [ncb₀, nch]; positivity :
        0 ≤ ncb₀ + (3 / 2 : ℝ) * nch)
      have hnum : (ncb₀ + (3 / 2 : ℝ) * nch) * (101 / 100 : ℝ) ≤ 3.10 := by
        dsimp only [ncb₀, nch]; norm_num
      exact hm.trans hnum
    have hinf_eq : Finset.inf' (Finset.Icc 1 1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
        (fun i ↦ ‖gradient ncObj (x i)‖) = ‖gradient ncObj (-e0_2)‖ := by
      simp [x]
    have hgn_ge : (3.16 : ℝ) ≤ ‖gradient ncObj (-e0_2)‖ := by
      rw [hgrad_x1]
      have hn : ‖(WithLp.toLp 2 ![0, -(ncb₀ + 2 * ncB * Real.pi)] :
          EuclideanSpace ℝ (Fin 2))‖ = ncb₀ + 2 * ncB * Real.pi := by
        have hsq : ‖(WithLp.toLp 2 ![0, -(ncb₀ + 2 * ncB * Real.pi)] :
            EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (ncb₀ + 2 * ncB * Real.pi) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]; ring
        exact (sq_eq_sq₀ (norm_nonneg _)
          (by dsimp only [ncb₀, ncB]; positivity [Real.pi_pos])).mp hsq
      rw [hn]
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      dsimp only [ncb₀, ncB]; linarith only [hpi]
    rw [hinf_eq]; linarith only [max_le (hb1.trans (by norm_num)) hb2, hgn_ge]

end ErratumTheorem5FactorTwo

section ErratumTheorem8AccelDenomCube

private def accP : ℝ := 10000

private def accC : ℝ := (accP ^ 2 - 1) / (accP ^ 2 + 1)

private def accS : ℝ := 2 * accP / (accP ^ 2 + 1)

private def accK : ℝ := 1 / 4 + accC / (2 * accS ^ 2)

private lemma accC_pos : 0 < accC := by dsimp only [accC, accP]; norm_num

private lemma accS_pos : 0 < accS := by dsimp only [accS, accP]; norm_num

private lemma accS_le_accC : accS ≤ accC := by dsimp only [accS, accC, accP]; norm_num

private lemma accC_sq_add_accS_sq : accC ^ 2 + accS ^ 2 = 1 := by
  dsimp only [accC, accS, accP]; norm_num

private lemma accK_pos : 0 < accK := by dsimp only [accK, accC, accS, accP]; norm_num

private lemma accK_eq : accK = 1 / 4 + accC / (2 * accS ^ 2) := rfl

private def accObj : EuclideanSpace ℝ (Fin 2) → ℝ :=
  quadObj 0 0 (accK • (1 : Matrix (Fin 2) (Fin 2) ℝ))

private lemma accObj_apply (u : EuclideanSpace ℝ (Fin 2)) :
    accObj u = (accK / 2) * ‖u‖ ^ 2 := by
  dsimp only [accObj]; rw [quadObj_apply, inner_zero_left, zero_add, map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

private lemma accObj_symm : (accK • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma accObj_hf : TauCeti.HasLipschitzHessian 0 accObj :=
  hasLipschitzHessian_zero_quadObj 0 0 accObj_symm

private lemma accObj_hconv : ConvexOn ℝ Set.univ accObj := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [accObj_apply, accObj_apply, accObj_apply]
  simp only [smul_eq_mul]
  have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq ?_) 2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
      a * b * (‖u‖ - ‖v‖) ^ 2 := by
    calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2
        = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
  nlinarith only [accK_pos, hsq, hdiff, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u‖ - ‖v‖))]

private lemma accObj_isMinOn : IsMinOn accObj Set.univ 0 := by
  intro u _; change accObj 0 ≤ accObj u
  rw [accObj_apply, accObj_apply, norm_zero]
  nlinarith only [accK_pos, sq_nonneg ‖u‖]

private lemma accObj_gradient (u : EuclideanSpace ℝ (Fin 2)) :
    gradient accObj u = accK • u := by
  dsimp only [accObj]; rw [gradient_quadObj 0 0 accObj_symm u, zero_add, map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply]

private def accD : Matrix (Fin 2) (Fin 2) ℝ := !![accC, accC; accS, -accS]

private def accDirVec (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  match j with
  | 0 => WithLp.toLp 2 ![accC, accS]
  | 1 => WithLp.toLp 2 ![accC, -accS]

private lemma norm_accDirVec (j : Fin 2) : ‖accDirVec j‖ = 1 := by
  have hsq : ‖accDirVec j‖ ^ 2 = 1 ^ 2 := by
    fin_cases j <;> rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;>
      simp [accDirVec, sq_abs, accC_sq_add_accS_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private def accDirPair (y : EuclideanSpace ℝ (Fin 2)) :
    (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
  (fun j ↦ y + accDirVec j, fun _ ↦ y)

private lemma accDirMatrix_eq (y : EuclideanSpace ℝ (Fin 2)) :
    dirMatrix (accDirPair y).1 (accDirPair y).2 = accD := by
  ext k j
  have hdiff : (accDirPair y).1 j - (accDirPair y).2 j = accDirVec j := by
    dsimp only [accDirPair]; abel
  have hnorm : ‖(accDirPair y).1 j - (accDirPair y).2 j‖ = 1 := by rw [hdiff, norm_accDirVec]
  rw [dirMatrix_apply, hnorm, div_one, congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hdiff]
  fin_cases k <;> fin_cases j <;> simp [accDirVec, accD]

private lemma accGradDiffMatrix_eq (y : EuclideanSpace ℝ (Fin 2)) :
    gradDiffMatrix accObj (accDirPair y).1 (accDirPair y).2 = accK • accD := by
  ext k j
  rw [gradDiffMatrix_apply, accObj_gradient, accObj_gradient, ← smul_sub, PiLp.smul_apply,
    smul_eq_mul, mul_div_assoc, ← dirMatrix_apply, accDirMatrix_eq, Matrix.smul_apply, smul_eq_mul]

private lemma accD_isUnit : IsUnit accD := by
  refine (Matrix.isUnit_iff_isUnit_det accD).mpr ?_
  rw [Matrix.det_fin_two]
  simp only [accD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (by nlinarith only [accC_pos, accS_pos] : accC * (-accS) - accC * accS ≠ 0).isUnit

private lemma accD_transpose_mul_self_isUnit : IsUnit (accDᵀ * accD) := by
  have hdet : IsUnit accD.det := (Matrix.isUnit_iff_isUnit_det accD).mp accD_isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [Matrix.det_mul, Matrix.det_transpose] using hdet.mul hdet)

private lemma accD_gramProj : gramProj accD = 1 := gramProj_eq_one_of_isUnit accD_isUnit

private lemma accD_inv :
    accD⁻¹ = ((1 / 2 : ℝ) • !![accC⁻¹, accS⁻¹; accC⁻¹, -accS⁻¹]) := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [accD, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [accC_pos.ne', accS_pos.ne'] <;> ring

private lemma accD_l2_opNorm : ‖accD‖ = Real.sqrt 2 * accC := by
  have hrhs_nn : 0 ≤ Real.sqrt 2 * accC := mul_nonneg (Real.sqrt_nonneg _) accC_pos.le
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun v ↦ ?_
    have hsq : ‖accD.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt 2 * accC * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [accD, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hpol : (accC * v 0 + accC * v 1) ^ 2 + (accS * v 0 + (-accS) * v 1) ^ 2 =
          accC ^ 2 * (v 0 + v 1) ^ 2 + accS ^ 2 * (v 0 - v 1) ^ 2 := by ring
      have hvpol : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      have hsc : accS ^ 2 ≤ accC ^ 2 := pow_le_pow_left₀ accS_pos.le accS_le_accC 2
      nlinarith only [hpol, hvpol, hsc, sq_nonneg (v 0 - v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrhs_nn (norm_nonneg _))).mp hsq
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have h1 := norm_toEuclideanLin_le accD v
    have hv : ‖v‖ = Real.sqrt 2 := by
      have hsq : ‖v‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    have hDv : ‖accD.toEuclideanLin v‖ = 2 * accC := by
      have hsq : ‖accD.toEuclideanLin v‖ ^ 2 = (2 * accC) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v, accD, Matrix.toLpLin_apply]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity [accC_pos])).mp hsq
    rw [hv, hDv] at h1
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right h1 hsqrt2.le
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul' : 2 * accC * Real.sqrt 2 ≤ ‖accD‖ * 2 := by
      calc 2 * accC * Real.sqrt 2 ≤ ‖accD‖ * Real.sqrt 2 * Real.sqrt 2 := hmul
        _ = ‖accD‖ * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = ‖accD‖ * 2 := by rw [h2]
    nlinarith only [hmul', hsqrt2]

private lemma accD_pseudoInvLeft_eq : pseudoInvLeft accD = accD⁻¹ := by
  have hdet : IsUnit accD.det := (Matrix.isUnit_iff_isUnit_det accD).mp accD_isUnit
  have hdetT : IsUnit accDᵀ.det := by simpa [Matrix.det_transpose] using hdet
  rw [pseudoInvLeft_def, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT,
    Matrix.mul_one]

private lemma accD_pseudoInvLeft_l2_opNorm :
    ‖pseudoInvLeft accD‖ = 1 / (Real.sqrt 2 * accS) := by
  rw [accD_pseudoInvLeft_eq]
  have hrhs_nn : 0 ≤ 1 / (Real.sqrt 2 * accS) := by positivity [accS_pos]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun w ↦ ?_
    have hsq : ‖accD⁻¹.toEuclideanLin w‖ ^ 2 ≤ ((1 / (Real.sqrt 2 * accS)) * ‖w‖) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        accD_inv]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hpol : ((1 / 2 : ℝ) * accC⁻¹ * w 0 + (1 / 2 : ℝ) * accS⁻¹ * w 1) ^ 2 +
          ((1 / 2 : ℝ) * accC⁻¹ * w 0 + (1 / 2 : ℝ) * (-accS⁻¹) * w 1) ^ 2 =
          ((w 0) ^ 2 / accC ^ 2 + (w 1) ^ 2 / accS ^ 2) / 2 := by ring
      have hc_le : (w 0) ^ 2 / accC ^ 2 ≤ (w 0) ^ 2 / accS ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos accS_pos)
          (pow_le_pow_left₀ accS_pos.le accS_le_accC 2)
      have hid : ((w 0) ^ 2 / accS ^ 2 + (w 1) ^ 2 / accS ^ 2) / 2 =
          1 / (2 * accS ^ 2) * ((w 0) ^ 2 + (w 1) ^ 2) := by
        field_simp [accS_pos.ne']
      linarith only [hpol, hc_le, hid]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrhs_nn (norm_nonneg _))).mp hsq
  · have h1 := norm_toEuclideanLin_le accD⁻¹ e1_2
    have hwe : ‖accD⁻¹.toEuclideanLin e1_2‖ = 1 / (Real.sqrt 2 * accS) := by
      have hsq : ‖accD⁻¹.toEuclideanLin e1_2‖ ^ 2 = (1 / (Real.sqrt 2 * accS)) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, accD_inv]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, e1_2_apply.1, e1_2_apply.2, mul_zero, zero_add, mul_one,
          Real.norm_eq_abs, sq_abs]
        field_simp [accS_pos.ne']; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq
    rwa [hwe, norm_e1_2, mul_one] at h1

private lemma accD_condNumber : condNumber accD = accC / accS := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [condNumber_def, accD_pseudoInvLeft_l2_opNorm, accD_l2_opNorm]
  field_simp [h2, accS_pos.ne']

private lemma acc_errorVector_norm (y : EuclideanSpace ℝ (Fin 2)) :
    ‖errorVector (accDirPair y).1 (accDirPair y).2 y‖ = Real.sqrt 2 := by
  have hεj : ∀ j : Fin 2, errorVector (accDirPair y).1 (accDirPair y).2 y j = 1 := fun j ↦ by
    have hdiff : (accDirPair y).1 j - (accDirPair y).2 j = accDirVec j := by
      dsimp only [accDirPair]; abel
    have hzy : (accDirPair y).2 j - y = 0 := by dsimp only [accDirPair]; exact sub_self y
    rw [errorVector_apply, hdiff, hzy, norm_zero, mul_zero, add_zero, norm_accDirVec]
  have hsq : ‖errorVector (accDirPair y).1 (accDirPair y).2 y‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hεj 0, hεj 1]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

private lemma acc_reqP (y u : EuclideanSpace ℝ (Fin 2)) :
    ReqProjectorGrad accObj (dirMatrix (accDirPair y).1 (accDirPair y).2) u := by
  rw [reqProjectorGrad_iff, accDirMatrix_eq, accD_gramProj, toEuclideanLin_one_apply]

private lemma acc_reqε (y : EuclideanSpace ℝ (Fin 2)) :
    ReqBoundedEpsilon (dirMatrix (accDirPair y).1 (accDirPair y).2)
      (errorVector (accDirPair y).1 (accDirPair y).2 y) (1 / accC) := by
  rw [reqBoundedEpsilon_iff, accDirMatrix_eq, accD_l2_opNorm, acc_errorVector_norm]
  refine ⟨div_nonneg zero_le_one accC_pos.le, le_of_eq ?_⟩; field_simp [accC_pos.ne']

private lemma acc_reqκ (y : EuclideanSpace ℝ (Fin 2)) :
    ReqBoundedCond (dirMatrix (accDirPair y).1 (accDirPair y).2) (accC / accS) := by
  rw [reqBoundedCond_iff, accDirMatrix_eq, accD_condNumber]
  exact ⟨accD_transpose_mul_self_isUnit, le_rfl⟩

private def accAlpha0 : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) / (2 * accS)) • WithLp.toLp 2 ![-1, 1]

private lemma accD_mul_accAlpha0 : accD.toEuclideanLin accAlpha0 = (-(1 / 2 : ℝ)) • e1_2 := by
  ext i; fin_cases i
  · simp [accAlpha0, accD, Matrix.toLpLin_apply, e1_2_apply.1]
  · simp [accAlpha0, accD, Matrix.toLpLin_apply, e1_2_apply.2]
    field_simp [accS_pos.ne']; ring

private lemma acc_type1Model_eval (β : EuclideanSpace ℝ (Fin 2)) :
    let u := (accD.toEuclideanLin β) 0
    let v := (accD.toEuclideanLin β) 1
    type1Model accObj accD (accK • accD) (errorVector (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2)
        1 e1_2 β =
      accK / 2 + (accK / 2 + 1 / (4 * accC)) * u ^ 2 +
        accK * v + (accK / 2 + accC / (4 * accS ^ 2)) * v ^ 2 +
        (1 / 6 : ℝ) * (u ^ 2 + v ^ 2) ^ ((3 : ℝ) / 2) := by
  intro u v
  have hf0 : accObj e1_2 = accK / 2 := by rw [accObj_apply, norm_e1_2]; ring
  have hgin : ⟪gradient accObj e1_2, accD.toEuclideanLin β⟫_ℝ = accK * v := by
    rw [accObj_gradient, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e1_2_apply.1, e1_2_apply.2, v]
  have hDDβ : ⟪accD.toEuclideanLin β, (accK • accD).toEuclideanLin β⟫_ℝ =
      accK * (u ^ 2 + v ^ 2) := by
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; rfl
  have hβ_sq : ‖β‖ ^ 2 = ((u / accC) ^ 2 + (v / accS) ^ 2) / 2 := by
    have hu_eq : u = accC * (β 0 + β 1) := by
      simp [u, accD, dotProduct, Fin.sum_univ_two]; ring
    have hv_eq : v = accS * (β 0 - β 1) := by
      simp [v, accD, dotProduct, Fin.sum_univ_two]; ring
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hu_eq, hv_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp [accC_pos.ne', accS_pos.ne']; ring
  have hHin : ((1 : ℝ) / 2) * ⟪β, (type1Matrix accD (accK • accD)
      (errorVector (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2) 1).toEuclideanLin β⟫_ℝ =
      (accK / 2) * (u ^ 2 + v ^ 2) + (1 / (4 * accC)) * u ^ 2 +
        (accC / (4 * accS ^ 2)) * v ^ 2 := by
    rw [inner_type1Matrix_self, hDDβ, accD_l2_opNorm, acc_errorVector_norm, hβ_sq]
    have h2 : Real.sqrt 2 * accC * Real.sqrt 2 = 2 * accC := by
      calc Real.sqrt 2 * accC * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * accC := by ring
        _ = 2 * accC := by rw [Real.mul_self_sqrt (by norm_num)]
    calc ((1 : ℝ) / 2) * (accK * (u ^ 2 + v ^ 2) +
          1 / 2 * (1 * (Real.sqrt 2 * accC) * Real.sqrt 2) *
            (((u / accC) ^ 2 + (v / accS) ^ 2) / 2))
        = (accK / 2) * (u ^ 2 + v ^ 2) +
            ((Real.sqrt 2 * accC * Real.sqrt 2) / 8) * ((u / accC) ^ 2 + (v / accS) ^ 2) := by
          ring
      _ = (accK / 2) * (u ^ 2 + v ^ 2) +
            ((2 * accC) / 8) * ((u / accC) ^ 2 + (v / accS) ^ 2) := by rw [h2]
      _ = (accK / 2) * (u ^ 2 + v ^ 2) + (1 / (4 * accC)) * u ^ 2 +
            (accC / (4 * accS ^ 2)) * v ^ 2 := by
          field_simp [accC_pos.ne', accS_pos.ne']; ring
  have hcube : (1 / 6 : ℝ) * ‖accD.toEuclideanLin β‖ ^ 3 =
      (1 / 6 : ℝ) * (u ^ 2 + v ^ 2) ^ ((3 : ℝ) / 2) := by
    have hnorm : ‖accD.toEuclideanLin β‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; rfl
    have hr : ‖accD.toEuclideanLin β‖ ^ (3 : ℕ) = (u ^ 2 + v ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [← hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hr]
  rw [type1Model_def, hf0, hgin, hHin, hcube]; ring

private lemma acc_type1Model_strict_min {β : EuclideanSpace ℝ (Fin 2)} (hβ : β ≠ accAlpha0) :
    type1Model accObj accD (accK • accD)
        (errorVector (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2) 1 e1_2 accAlpha0 <
      type1Model accObj accD (accK • accD)
        (errorVector (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2) 1 e1_2 β := by
  rw [acc_type1Model_eval accAlpha0, acc_type1Model_eval β]
  set u : ℝ := (accD.toEuclideanLin β) 0
  set v : ℝ := (accD.toEuclideanLin β) 1
  have hu0 : (accD.toEuclideanLin accAlpha0) 0 = 0 := by
    rw [accD_mul_accAlpha0, PiLp.smul_apply, smul_eq_mul, e1_2_apply.1, mul_zero]
  have hv0 : (accD.toEuclideanLin accAlpha0) 1 = -(1 / 2) := by
    rw [accD_mul_accAlpha0, PiLp.smul_apply, smul_eq_mul, e1_2_apply.2, mul_one]
  rw [hu0, hv0]
  have hr_pow : ((0 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2) ^ ((3 : ℝ) / 2) = (1 / 8 : ℝ) := by
    rw [show (0 : ℝ) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hr_pow]
  have hK_eq : accK / 2 + accC / (4 * accS ^ 2) = accK - 1 / 8 := by dsimp only [accK]; ring
  have hval0 : accK / 2 + (accK / 2 + 1 / (4 * accC)) * 0 ^ 2 + accK * (-(1 / 2 : ℝ)) +
      (accK / 2 + accC / (4 * accS ^ 2)) * (-(1 / 2 : ℝ)) ^ 2 + (1 / 6 : ℝ) * (1 / 8 : ℝ) =
      accK / 2 - (accK - 1 / 8) * (1 / 4) - (1 / 3 : ℝ) * (1 / 8) := by
    rw [hK_eq]; ring
  have hv3 : |v| ^ 3 ≤ (u ^ 2 + v ^ 2) ^ ((3 : ℝ) / 2) := by
    have h1 : |v| ^ 2 ≤ u ^ 2 + v ^ 2 := by rw [sq_abs]; linarith only [sq_nonneg u]
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2))
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hmain_lt : accK / 2 - (accK - 1 / 8) * (1 / 4) - (1 / 3 : ℝ) * (1 / 8) <
      accK / 2 + (accK / 2 + 1 / (4 * accC)) * u ^ 2 + accK * v +
        (accK / 2 + accC / (4 * accS ^ 2)) * v ^ 2 + (1 / 6 : ℝ) * |v| ^ 3 := by
    have hquad_pos : 0 < accK / 2 + 1 / (4 * accC) := by
      have := accK_pos; have := accC_pos; positivity
    have hK_mid : (1 / 8 : ℝ) < accK := by dsimp only [accK, accC, accS, accP]; norm_num
    have hu_nn : 0 ≤ (accK / 2 + 1 / (4 * accC)) * u ^ 2 := mul_nonneg hquad_pos.le (sq_nonneg u)
    rcases le_or_gt v 0 with hv_le | hv_pos
    · have habs : |v| = -v := abs_of_nonpos hv_le
      set r : ℝ := -v
      have hr_nn : 0 ≤ r := neg_nonneg.mpr hv_le
      have hdiff_id : (accK * (-r) + (accK - 1 / 8) * (-r) ^ 2 + (1 / 6 : ℝ) * r ^ 3) -
          (-(accK - 1 / 8) * (1 / 4) - (1 / 3 : ℝ) * (1 / 8)) =
          (accK - 1 / 8) * (r - 1 / 2) ^ 2 + (1 / 6 : ℝ) * (r - 1 / 2) ^ 2 * (r + 1) := by
        ring
      have h2_nn : 0 ≤ (1 / 6 : ℝ) * (r - 1 / 2) ^ 2 * (r + 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hr_nn])
      have huv_ne : u ≠ 0 ∨ r ≠ 1 / 2 := by
        by_contra hcon
        push Not at hcon
        apply hβ
        have hD_eq : accD.toEuclideanLin β = accD.toEuclideanLin accAlpha0 := by
          ext i; fin_cases i
          · change u = (accD.toEuclideanLin accAlpha0) 0; rw [hu0, hcon.1]
          · change v = (accD.toEuclideanLin accAlpha0) 1
            rw [hv0]; linarith only [hcon.2, show r = -v from rfl]
        have hdet : IsUnit accD.det := (Matrix.isUnit_iff_isUnit_det accD).mp accD_isUnit
        have hmul : accD.toEuclideanLin (β - accAlpha0) = 0 := by rw [map_sub, hD_eq, sub_self]
        have h0 : β - accAlpha0 = 0 := by
          have := congrArg accD⁻¹.toEuclideanLin hmul
          rwa [toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hdet, toEuclideanLin_one_apply,
            map_zero] at this
        exact sub_eq_zero.mp h0
      have hpos_diff : 0 < (accK / 2 + 1 / (4 * accC)) * u ^ 2 +
          (accK - 1 / 8) * (r - 1 / 2) ^ 2 := by
        rcases huv_ne with hu_ne | hr_ne
        · exact add_pos_of_pos_of_nonneg (mul_pos hquad_pos (sq_pos_of_ne_zero hu_ne))
            (mul_nonneg (by linarith only [hK_mid]) (sq_nonneg _))
        · exact add_pos_of_nonneg_of_pos hu_nn
            (mul_pos (by linarith only [hK_mid]) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne)))
      have hv_neg : v = -r := (neg_neg v).symm
      rw [hK_eq, habs, hv_neg]; linarith only [hdiff_id, h2_nn, hpos_diff]
    · have h1 : 0 ≤ accK * v + (accK - 1 / 8) * v ^ 2 + (1 / 6 : ℝ) * |v| ^ 3 := by
        have hK_nn : 0 ≤ accK := by linarith only [hK_mid]
        have hKm_nn : 0 ≤ accK - 1 / 8 := by linarith only [hK_mid]
        linarith only [mul_nonneg hK_nn hv_pos.le, mul_nonneg hKm_nn (sq_nonneg v),
          pow_nonneg (abs_nonneg v) 3]
      have h2 : 0 < (accK - 1 / 8) * (1 / 4) + (1 / 3 : ℝ) * (1 / 8) := by
        linarith only [hK_mid]
      rw [hK_eq]; linarith only [hu_nn, h1, h2]
  linarith only [hval0, hmain_lt, mul_le_mul_of_nonneg_left hv3 (by norm_num : (0 : ℝ) ≤ 1 / 6)]

/-- **Erratum (`ms.tex:442-453`, `\label{thm:rate_acc_sketch}`; `missingproofs.tex:1075`):**
writing `(t + 1) ^ 3` instead of `B_t = t(t + 1)(t + 2) / 6` in the denominator of the
`\tilde λ` remainder term makes the printed accelerated convergence bound false along a genuine
infinite `IsAccelTrajectory` (`d = N = 2`, `t = 1`, `L = 0`, `M₀ = 1`, `R = 1`). -/
theorem erratum_rate_acc_sketch_denom_cube :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (R δ κ : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (y₀ z₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α₀ : EuclideanSpace ℝ (Fin 2)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (Y_tr Z_tr : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (M lam₁ lam₂ : ℕ → ℝ),
      TauCeti.HasLipschitzHessian 0 f ∧
      ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      HasBoundedSublevel f (x 0) xStar R ∧
      0 < M 0 ∧ 0 ≤ δ ∧ 0 ≤ κ ∧
      ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0) ∧
      ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ ∧
      ReqBoundedCond (dirMatrix y₀ z₀) κ ∧
      (∀ i, 1 ≤ i → ∀ r ≤ m i,
        ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
        ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
          (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) δ ∧
        ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) κ) ∧
      (∀ T : ℕ, IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) ∧
      (let C₄ := accelRateConst f Y_tr Z_tr y_tr m (M 0) 0 δ κ 1
       let til₁ := accelTilLam1 f (dirMatrix y₀ z₀) (x 0) 0 δ κ (M 1)
       let til₂ := accelTilLam2 0 (M 1)
       C₄ * ((3 * R) / ((1 : ℝ) + 3)) ^ 2 +
         9 * max (M 0) (2 * (0 : ℝ)) * ((3 * R) / ((1 : ℝ) + 3)) ^ 3 +
         (til₁ * R ^ 2 / 2 + til₂ * R ^ 3 / 6) / ((1 : ℝ) + 1) ^ 3 <
           f (x 1) - f xStar) := by
  obtain ⟨x, α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂, hx0, hM0, hdir, htraj⟩ :=
    exists_isAccelTrajectory accObj_hf accObj_hconv (by norm_num : 0 < 2) accDirPair
      (fun y ↦ acc_reqP y y) acc_reqε acc_reqκ e1_2 (M₀ := 1) (by norm_num)
  have hsub : HasBoundedSublevel accObj e1_2 0 1 := by
    refine ⟨zero_le_one, fun u hu ↦ ?_⟩
    rw [accObj_apply, accObj_apply, norm_e1_2, one_pow] at hu
    rw [sub_zero]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith only [hu, accK_pos])
  have hacc0 : BacktrackAccept accObj (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2 1 accAlpha0
      ((1 / 2 : ℝ) • e1_2) := by
    have hx_eq : (1 / 2 : ℝ) • e1_2 =
        e1_2 + (dirMatrix (accDirPair e1_2).1 (accDirPair e1_2).2).toEuclideanLin accAlpha0 := by
      rw [accDirMatrix_eq, accD_mul_accAlpha0]; module
    have hmin : IsMinOn (type1Model accObj (dirMatrix (accDirPair e1_2).1 (accDirPair e1_2).2)
        (gradDiffMatrix accObj (accDirPair e1_2).1 (accDirPair e1_2).2)
        (errorVector (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2) 1 e1_2)
        Set.univ accAlpha0 := fun β _ ↦ by
      rw [accDirMatrix_eq, accGradDiffMatrix_eq]
      by_cases hβ : β = accAlpha0
      · subst hβ; exact le_rfl
      · exact (acc_type1Model_strict_min hβ).le
    have hup := (type1_upper_bound accObj_hf (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2
        accAlpha0).trans
      (type1Model_mono_M accObj (dirMatrix (accDirPair e1_2).1 (accDirPair e1_2).2)
        (gradDiffMatrix accObj (accDirPair e1_2).1 (accDirPair e1_2).2)
        (errorVector (accDirPair e1_2).1 (accDirPair e1_2).2 e1_2) zero_le_one e1_2 accAlpha0)
    rw [← hx_eq] at hup
    exact ⟨hx_eq, hmin, hup⟩
  have hstep0 := (htraj 1).1
  have hk0_eq : k₀ = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k₀ := by have := hstep0.1; omega
    have hfail := hstep0.2.2.2 0 (by omega)
    rw [pow_zero, one_mul, hM0, hx0] at hfail
    exact hfail ⟨accAlpha0, (1 / 2 : ℝ) • e1_2, hacc0⟩
  have hM1_eq : M 1 = 1 := by
    rw [hstep0.2.1, hk0_eq, Nat.sub_self, pow_zero, one_mul, hM0]
  have hα0_eq : α₀ = accAlpha0 := by
    by_contra hne
    have hstrict := acc_type1Model_strict_min hne
    have hmin_α := hstep0.2.2.1.2.1
    rw [hx0, hM1_eq, accDirMatrix_eq, accGradDiffMatrix_eq] at hmin_α
    have hle := hmin_α (Set.mem_univ accAlpha0)
    change type1Model accObj accD (accK • accD) _ 1 e1_2 α₀ ≤
      type1Model accObj accD (accK • accD) _ 1 e1_2 accAlpha0 at hle
    linarith only [hstrict, hle]
  have hx1_eq : x 1 = (1 / 2 : ℝ) • e1_2 := by
    have h1 := hstep0.2.2.1.1
    rw [h1, hx0, accDirMatrix_eq, hα0_eq, accD_mul_accAlpha0]; module
  have hreq_all : ∀ i, 1 ≤ i → ∀ r ≤ m i,
      ReqProjectorGrad accObj (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
      ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
        (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) (1 / accC) ∧
      ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) (accC / accS) := fun i hi r hr ↦ by
    obtain ⟨hY, hZ⟩ := hdir i hi r hr
    rw [hY, hZ]
    exact ⟨acc_reqP _ _, acc_reqε _, acc_reqκ _⟩
  refine ⟨accObj, 0, 1, 1 / accC, accC / accS, x, (accDirPair e1_2).1, (accDirPair e1_2).2,
    α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂, accObj_hf, accObj_hconv, accObj_isMinOn,
    hx0 ▸ hsub, by rw [hM0]; norm_num, div_nonneg zero_le_one accC_pos.le,
    div_nonneg accC_pos.le accS_pos.le, hx0 ▸ acc_reqP e1_2 e1_2, hx0 ▸ acc_reqε e1_2,
    acc_reqκ e1_2, hreq_all, htraj, ?_⟩
  intro C₄ til₁ til₂
  have hS0 : accelSubspaceSup accObj Y_tr Z_tr y_tr m 1 = 0 := by
    rw [accelSubspaceSup_def]; simp
  have hC₄_eq : C₄ = 30 * (accC / accS) * ((1 / accC) * 1) := by
    dsimp only [C₄]; rw [accelRateConst_def, hS0, hM0]; norm_num
  have htil₁_eq : til₁ = accC / (2 * accS ^ 2) := by
    dsimp only [til₁]; rw [accelTilLam1_def, accDirMatrix_eq, accD_gramProj, hM1_eq]
    simp only [Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero, zero_mul, zero_add, add_zero]
    field_simp [accC_pos.ne', accS_pos.ne']
  have htil₂_eq : til₂ = 1 := by dsimp only [til₂]; rw [accelTilLam2_def, hM1_eq, add_zero]
  have hfx1 : accObj (x 1) - accObj 0 = accK / 8 := by
    rw [hx1_eq, accObj_apply, accObj_apply, norm_zero, zero_pow (by norm_num), mul_zero, sub_zero,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_e1_2, mul_one]
    ring
  rw [hC₄_eq, htil₁_eq, htil₂_eq, hfx1, hM0, accK_eq]
  dsimp only [accC, accS, accP]; norm_num

end ErratumTheorem8AccelDenomCube

end Papers.arxiv_2305_19179
