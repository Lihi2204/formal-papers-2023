module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias J. Ehrhardt and Lindon Roberts, "Analyzing Inexact Hypergradients for Bilevel Learning",
arXiv:2301.04764 (revised2), https://arxiv.org/abs/2301.04764. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2301_04764.Background

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# A Posteriori and A Priori Hypergradient Error Bounds

Formalization of Section 4.1 (`\label{sec_bounds}`) and Section 2.1 Theorems 1 and 2
(`\label{thm_ift_v1}`, `\label{thm_ift_v2}`) of Matthias J. Ehrhardt and Lindon Roberts,
*Analyzing Inexact Hypergradients for Bilevel Learning* (`arXiv:2301.04764`, revised2).

## Main declarations

- **Error coefficients (`Papers.«arxiv-2301.04764»`)**:
  - `lipD`, `lipD_def`, `lipD_nonneg`,
  - `errCoeff`, `errCoeff_def`, `errCoeff_eq_lipD`, `errCoeff_nonneg`.
- **Core IFT operator and linear-solve error lemmas (`Papers.«arxiv-2301.04764»`)**:
  - `norm_iftEstimate_sub_exact_solve_le`, `norm_iftEstimate_sub_iftMatrix_le`,
    `LowerSmoothStrongConvex.norm_iftEstimate_sub_exact_solve_le`,
  - `l2_opNorm_hessYY_inv_sub_le`, `LowerSmoothStrongConvex.hessYY_inv_lipschitz`,
  - `l2_opNorm_iftMatrix_le`, `l2_opNorm_iftMatrix_sub_le`,
    `norm_iftMatrix_mulVec_grad_sub_le`.
- **Main a posteriori and a priori hypergradient error bounds (`Papers.«arxiv-2301.04764»`)**:
  - `aposteriori_hypergrad_bound_of_lipschitz_inv`, `aposteriori_hypergrad_bound`,
    `aposteriori_hypergrad_and_lowerMin_bound`,
  - `apriori_hypergrad_bound_of_lipschitz_inv`, `apriori_hypergrad_bound`,
    `apriori_hypergrad_bigO`, `apriori_hypergrad_tendsto_zero`.
- **Classical IFT literature bounds and CG realization (`Papers.«arxiv-2301.04764»`)**:
  - `ift_hypergrad_bigO_of_le`, `cgIterate_hessYY_residual_eq_zero`,
    `ift_cg_hypergrad_bigO_of_le`,
  - `ift_hypergrad_linear_bound_of_lt`, `ift_hypergrad_linear_bound_of_lt_div`.
- **Errata counterexamples and `Fin 2` non-vacuity witness (`Papers.«arxiv-2301.04764»`)**:
  - `errata_hessYY_inv_lipschitz_mu_typo_counterexample`,
    `errata_iftMatrix_lipschitz_mu_typo_counterexample`,
  - `hypergrad_error_bounds_fin_two_witness`.

## Source correspondence

From `main_arxiv_revised2.tex`:
- `\label{lem:bound:linsys}`: `norm_iftEstimate_sub_exact_solve_le`,
  `norm_iftEstimate_sub_iftMatrix_le`,
  `LowerSmoothStrongConvex.norm_iftEstimate_sub_exact_solve_le`.
- `\label{lem_lip_Ainv}`: `l2_opNorm_hessYY_inv_sub_le`,
  `LowerSmoothStrongConvex.hessYY_inv_lipschitz`.
- `\label{lem:ld}`: `lipD`, `lipD_def`, `lipD_nonneg`, `l2_opNorm_iftMatrix_sub_le`.
- `\label{lem:bound:df}`: `errCoeff`, `errCoeff_def`, `errCoeff_eq_lipD`, `errCoeff_nonneg`,
  `l2_opNorm_iftMatrix_le`, `norm_iftMatrix_mulVec_grad_sub_le`.
- `\label{thm:aposteriori}`: `aposteriori_hypergrad_bound_of_lipschitz_inv`,
  `aposteriori_hypergrad_bound`, `aposteriori_hypergrad_and_lowerMin_bound`.
- `\label{thm:apriori}`: `apriori_hypergrad_bound_of_lipschitz_inv`,
  `apriori_hypergrad_bound`, `apriori_hypergrad_bigO`, `apriori_hypergrad_tendsto_zero`.
- `\label{thm_ift_v1}`: `ift_hypergrad_bigO_of_le`, `cgIterate_hessYY_residual_eq_zero`,
  `ift_cg_hypergrad_bigO_of_le`.
- `\label{thm_ift_v2}`: `ift_hypergrad_linear_bound_of_lt`,
  `ift_hypergrad_linear_bound_of_lt_div`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_04764

/-! ### Error Coefficients -/

section Coefficients

variable {d n : ℕ}

/-- Local Lipschitz factor $L_D(y) := \|B(y, \theta)\| L_{A^{-1}} + L_B / \mu$ for the IFT matrix
map $y \mapsto D(y, \theta)$. -/
def lipD (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_Ainv L_B μ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖jacYTheta g θ y‖ * L_Ainv + L_B / μ

/-- Definitional formula for `lipD`. -/
theorem lipD_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_Ainv L_B μ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lipD g θ L_Ainv L_B μ y = ‖jacYTheta g θ y‖ * L_Ainv + L_B / μ := rfl

/-- Nonnegativity of `lipD` when `0 ≤ L_Ainv`, `0 ≤ L_B`, and `0 ≤ μ`. -/
theorem lipD_nonneg {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_Ainv L_B μ : ℝ}
    (hLAinv : 0 ≤ L_Ainv) (hLB : 0 ≤ L_B) (hμ : 0 ≤ μ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lipD g θ L_Ainv L_B μ y := by
  rw [lipD_def]
  exact add_nonneg (mul_nonneg (norm_nonneg _) hLAinv) (div_nonneg hLB hμ)

/-- Error coefficient $c(x) := \frac{L_{\nabla f} \|B(x, \theta)\|}{\mu} +
L_{A^{-1}} \|\nabla f(x)\| \|B(x, \theta)\| + \frac{L_B \|\nabla f(x)\|}{\mu}$. -/
def errCoeff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_Ainv L_B L_gradf μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L_gradf * ‖jacYTheta g θ x‖ / μ +
    L_Ainv * ‖gradient f x‖ * ‖jacYTheta g θ x‖ +
    L_B * ‖gradient f x‖ / μ

/-- Definitional formula for `errCoeff`. -/
theorem errCoeff_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_Ainv L_B L_gradf μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    errCoeff f g θ L_Ainv L_B L_gradf μ x =
      L_gradf * ‖jacYTheta g θ x‖ / μ +
        L_Ainv * ‖gradient f x‖ * ‖jacYTheta g θ x‖ +
        L_B * ‖gradient f x‖ / μ := rfl

/-- Expression of `errCoeff` in terms of `lipD`:
`errCoeff f g θ L_Ainv L_B L_gradf μ x =
L_gradf * ‖jacYTheta g θ x‖ / μ + ‖gradient f x‖ * lipD g θ L_Ainv L_B μ x`. -/
theorem errCoeff_eq_lipD (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_Ainv L_B L_gradf μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    errCoeff f g θ L_Ainv L_B L_gradf μ x =
      L_gradf * ‖jacYTheta g θ x‖ / μ +
        ‖gradient f x‖ * lipD g θ L_Ainv L_B μ x := by
  rw [errCoeff_def, lipD_def]
  ring

/-- Nonnegativity of `errCoeff` when `0 ≤ L_Ainv`, `0 ≤ L_B`, `0 ≤ L_gradf`, and `0 ≤ μ`. -/
theorem errCoeff_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_Ainv L_B L_gradf μ : ℝ}
    (hLAinv : 0 ≤ L_Ainv) (hLB : 0 ≤ L_B) (hLf : 0 ≤ L_gradf) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ errCoeff f g θ L_Ainv L_B L_gradf μ x := by
  rw [errCoeff_eq_lipD]
  exact add_nonneg (div_nonneg (mul_nonneg hLf (norm_nonneg _)) hμ)
    (mul_nonneg (norm_nonneg _) (lipD_nonneg hLAinv hLB hμ x))

end Coefficients

/-! ### Core Linear-System, Inverse-Hessian, and IFT Matrix Error Lemmas -/

section CoreLemmas

variable {d n : ℕ}

private lemma l2_opNorm_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose]

private lemma norm_toEuclideanLin_le {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

private lemma hessYY_inv_mulVec_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin d)) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma hessYY_mulVec_inv_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin d)) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Linear-system residual propagation bound**: under `0 < μ`, `IsUnit (hessYY g θ xtilde)`,
and `‖(hessYY g θ xtilde)⁻¹‖ ≤ μ⁻¹`, the IFT linear-solve hypergradient error is bounded by
`(‖jacYTheta g θ xtilde‖ / μ) * ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖`.
-/
theorem norm_iftEstimate_sub_exact_solve_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hμ : 0 < μ)
    {xtilde qtilde : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (hessYY g θ xtilde))
    (hinv : ‖(hessYY g θ xtilde)⁻¹‖ ≤ μ⁻¹) :
    ‖iftEstimate g θ xtilde qtilde -
        iftEstimate g θ xtilde ((hessYY g θ xtilde)⁻¹.toEuclideanLin (gradient f xtilde))‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) *
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ := by
  let A := hessYY g θ xtilde
  let B := jacYTheta g θ xtilde
  let r := A.toEuclideanLin qtilde - gradient f xtilde
  have hdiff : qtilde - A⁻¹.toEuclideanLin (gradient f xtilde) = A⁻¹.toEuclideanLin r := by
    rw [map_sub, hessYY_inv_mulVec_cancel hunit qtilde]
  have hest : iftEstimate g θ xtilde qtilde -
      iftEstimate g θ xtilde (A⁻¹.toEuclideanLin (gradient f xtilde)) =
      -(Bᵀ.toEuclideanLin (A⁻¹.toEuclideanLin r)) := by
    rw [iftEstimate_def, iftEstimate_def, neg_sub_neg, ← map_sub, ← neg_sub qtilde,
      hdiff, map_neg]
  have hBinv : ‖B‖ * ‖A⁻¹‖ ≤ ‖B‖ / μ := by
    refine (le_div_iff₀ hμ).mpr ?_
    have hinv_mul : ‖A⁻¹‖ * μ ≤ 1 := (le_div_iff₀ hμ).mp (by simpa [one_div] using hinv)
    calc ‖B‖ * ‖A⁻¹‖ * μ = ‖B‖ * (‖A⁻¹‖ * μ) := by ring
      _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left hinv_mul (norm_nonneg _)
      _ = ‖B‖ := mul_one _
  calc ‖iftEstimate g θ xtilde qtilde -
          iftEstimate g θ xtilde (A⁻¹.toEuclideanLin (gradient f xtilde))‖
      = ‖Bᵀ.toEuclideanLin (A⁻¹.toEuclideanLin r)‖ := by rw [hest, norm_neg]
    _ ≤ ‖Bᵀ‖ * ‖A⁻¹.toEuclideanLin r‖ := norm_toEuclideanLin_le Bᵀ _
    _ = ‖B‖ * ‖A⁻¹.toEuclideanLin r‖ := by rw [l2_opNorm_transpose]
    _ ≤ ‖B‖ * (‖A⁻¹‖ * ‖r‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A⁻¹ r) (norm_nonneg _)
    _ = (‖B‖ * ‖A⁻¹‖) * ‖r‖ := by ring
    _ ≤ (‖B‖ / μ) * ‖r‖ := mul_le_mul_of_nonneg_right hBinv (norm_nonneg _)

/-- **IFT-matrix form of the linear-system residual bound**. -/
theorem norm_iftEstimate_sub_iftMatrix_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hμ : 0 < μ)
    {xtilde qtilde : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (hessYY g θ xtilde))
    (hinv : ‖(hessYY g θ xtilde)⁻¹‖ ≤ μ⁻¹) :
    ‖iftEstimate g θ xtilde qtilde - (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) *
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ := by
  rw [← iftEstimate_hessYY_inv_eq_iftMatrix]
  exact norm_iftEstimate_sub_exact_solve_le hμ hunit hinv

/-- Corollary of the linear-system residual bound under `LowerSmoothStrongConvex`. -/
theorem LowerSmoothStrongConvex.norm_iftEstimate_sub_exact_solve_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (xtilde qtilde : EuclideanSpace ℝ (Fin d)) :
    ‖iftEstimate g θ xtilde qtilde -
        iftEstimate g θ xtilde ((hessYY g θ xtilde)⁻¹.toEuclideanLin (gradient f xtilde))‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) *
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ :=
  Papers.arxiv_2301_04764.norm_iftEstimate_sub_exact_solve_le hg.mu_pos
    (hg.isUnit_hessYY xtilde) (hg.l2_opNorm_hessYY_inv_le xtilde)

/-- **Lipschitz continuity of the inverse Hessian**: under `0 < μ`, pointwise invertibility of
`hessYY g θ`, `‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹`, and `L_A`-Lipschitzness of `y ↦ hessYY g θ y` (`0 ≤ L_A`),
`y ↦ (hessYY g θ y)⁻¹` is Lipschitz with constant `L_A / μ ^ 2`. -/
theorem l2_opNorm_hessYY_inv_sub_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L_A : ℝ} (hμ : 0 < μ)
    (hunit : ∀ y, IsUnit (hessYY g θ y))
    (hinv : ∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹)
    (hLA : 0 ≤ L_A)
    (hlip : ∀ y₁ y₂, ‖hessYY g θ y₁ - hessYY g θ y₂‖ ≤ L_A * ‖y₁ - y₂‖)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤ (L_A / μ ^ 2) * ‖y₁ - y₂‖ := by
  have hres : ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤
      ‖(hessYY g θ y₁)⁻¹‖ * ‖hessYY g θ y₂ - hessYY g θ y₁‖ * ‖(hessYY g θ y₂)⁻¹‖ := by
    have hdet₁ := (Matrix.isUnit_iff_isUnit_det _).mp (hunit y₁)
    have hdet₂ := (Matrix.isUnit_iff_isUnit_det _).mp (hunit y₂)
    have hid : (hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹ =
        (hessYY g θ y₁)⁻¹ * (hessYY g θ y₂ - hessYY g θ y₁) * (hessYY g θ y₂)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet₂,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet₁, Matrix.one_mul]
    rw [hid]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hμinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have hdiff : ‖hessYY g θ y₂ - hessYY g θ y₁‖ ≤ L_A * ‖y₁ - y₂‖ := by
    rw [norm_sub_rev y₁ y₂]
    exact hlip y₂ y₁
  calc ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖
      ≤ ‖(hessYY g θ y₁)⁻¹‖ * ‖hessYY g θ y₂ - hessYY g θ y₁‖ * ‖(hessYY g θ y₂)⁻¹‖ := hres
    _ ≤ μ⁻¹ * (L_A * ‖y₁ - y₂‖) * μ⁻¹ :=
        mul_le_mul (mul_le_mul (hinv y₁) hdiff (norm_nonneg _) hμinv) (hinv y₂)
          (norm_nonneg _) (mul_nonneg hμinv (mul_nonneg hLA (norm_nonneg _)))
    _ = (L_A / μ ^ 2) * ‖y₁ - y₂‖ := by ring

/-- Under `LowerSmoothStrongConvex` and `LowerJacobianLipschitz`, the inverse Hessian
`y ↦ (hessYY g θ y)⁻¹` is `(L_A / μ ^ 2)`-Lipschitz in the $\ell_2$ operator norm. -/
theorem LowerSmoothStrongConvex.hessYY_inv_lipschitz
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤ (L_A / μ ^ 2) * ‖y₁ - y₂‖ :=
  l2_opNorm_hessYY_inv_sub_le hg.mu_pos hg.isUnit_hessYY hg.l2_opNorm_hessYY_inv_le
    hjac.nonneg_LA hjac.hess_lipschitz y₁ y₂

/-- Operator-norm bound `‖iftMatrix g θ x‖ ≤ ‖jacYTheta g θ x‖ / μ` when `0 < μ` and
`‖(hessYY g θ x)⁻¹‖ ≤ μ⁻¹`. -/
theorem l2_opNorm_iftMatrix_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) (hinv : ‖(hessYY g θ x)⁻¹‖ ≤ μ⁻¹) :
    ‖iftMatrix g θ x‖ ≤ ‖jacYTheta g θ x‖ / μ := by
  have h1 : ‖(hessYY g θ x)⁻¹‖ * μ ≤ 1 := (le_div_iff₀ hμ).mp (by simpa [one_div] using hinv)
  refine (le_div_iff₀ hμ).mpr ?_
  calc ‖iftMatrix g θ x‖ * μ
      = ‖(jacYTheta g θ x)ᵀ * (hessYY g θ x)⁻¹‖ * μ := by rw [iftMatrix_eq_neg_mul, norm_neg]
    _ ≤ (‖(jacYTheta g θ x)ᵀ‖ * ‖(hessYY g θ x)⁻¹‖) * μ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hμ.le
    _ = ‖jacYTheta g θ x‖ * (‖(hessYY g θ x)⁻¹‖ * μ) := by rw [l2_opNorm_transpose, mul_assoc]
    _ ≤ ‖jacYTheta g θ x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖jacYTheta g θ x‖ := mul_one _

/-- **Local Lipschitz bound for the IFT matrix**: under `0 < μ`, `‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹`,
`L_Ainv`-Lipschitzness of `y ↦ (hessYY g θ y)⁻¹`, and `L_B`-Lipschitzness of `y ↦ jacYTheta g θ y`,
we have `‖iftMatrix g θ x₁ - iftMatrix g θ x₂‖ ≤ lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖`. -/
theorem l2_opNorm_iftMatrix_sub_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L_Ainv L_B : ℝ} (hμ : 0 < μ)
    (hinv : ∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹)
    (hAinv_lip : ∀ y₁ y₂, ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤ L_Ainv * ‖y₁ - y₂‖)
    (hB_lip : ∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖iftMatrix g θ x₁ - iftMatrix g θ x₂‖ ≤ lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖ := by
  let B₁ := jacYTheta g θ x₁
  let B₂ := jacYTheta g θ x₂
  let A₁i := (hessYY g θ x₁)⁻¹
  let A₂i := (hessYY g θ x₂)⁻¹
  have hsplit : iftMatrix g θ x₁ - iftMatrix g θ x₂ =
      -(B₁ᵀ * (A₁i - A₂i)) - (B₁ - B₂)ᵀ * A₂i := by
    rw [iftMatrix_eq_neg_mul, iftMatrix_eq_neg_mul]
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hμinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have h1 : ‖-(B₁ᵀ * (A₁i - A₂i))‖ ≤ ‖B₁‖ * (L_Ainv * ‖x₁ - x₂‖) := by
    rw [norm_neg]
    calc ‖B₁ᵀ * (A₁i - A₂i)‖
        ≤ ‖B₁ᵀ‖ * ‖A₁i - A₂i‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖B₁‖ * ‖A₁i - A₂i‖ := by rw [l2_opNorm_transpose]
      _ ≤ ‖B₁‖ * (L_Ainv * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hAinv_lip x₁ x₂) (norm_nonneg _)
  have h2 : ‖(B₁ - B₂)ᵀ * A₂i‖ ≤ (L_B * ‖x₁ - x₂‖) * μ⁻¹ := by
    calc ‖(B₁ - B₂)ᵀ * A₂i‖
        ≤ ‖(B₁ - B₂)ᵀ‖ * ‖A₂i‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖B₁ - B₂‖ * ‖A₂i‖ := by rw [l2_opNorm_transpose]
      _ ≤ ‖B₁ - B₂‖ * μ⁻¹ := mul_le_mul_of_nonneg_left (hinv x₂) (norm_nonneg _)
      _ ≤ (L_B * ‖x₁ - x₂‖) * μ⁻¹ := mul_le_mul_of_nonneg_right (hB_lip x₁ x₂) hμinv
  calc ‖iftMatrix g θ x₁ - iftMatrix g θ x₂‖
      = ‖-(B₁ᵀ * (A₁i - A₂i)) - (B₁ - B₂)ᵀ * A₂i‖ := by rw [hsplit]
    _ ≤ ‖-(B₁ᵀ * (A₁i - A₂i))‖ + ‖(B₁ - B₂)ᵀ * A₂i‖ := norm_sub_le _ _
    _ ≤ ‖B₁‖ * (L_Ainv * ‖x₁ - x₂‖) + (L_B * ‖x₁ - x₂‖) * μ⁻¹ := add_le_add h1 h2
    _ = lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖ := by rw [lipD_def]; ring

/-- **Joint stability of `D(x) ∇f(x)`**: under the hypotheses of `l2_opNorm_iftMatrix_sub_le`
together with `UpperGradLipschitz f L_gradf`, we have
`‖(iftMatrix g θ x₁).toEuclideanLin (gradient f x₁) -
(iftMatrix g θ x₂).toEuclideanLin (gradient f x₂)‖ ≤
errCoeff f g θ L_Ainv L_B L_gradf μ x₁ * ‖x₁ - x₂‖ + L_B * L_gradf / μ * ‖x₁ - x₂‖ ^ 2`. -/
theorem norm_iftMatrix_mulVec_grad_sub_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L_Ainv L_B L_gradf : ℝ} (hμ : 0 < μ)
    (hinv : ∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹)
    (hAinv_lip : ∀ y₁ y₂, ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤ L_Ainv * ‖y₁ - y₂‖)
    (hB_lip : ∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖)
    (hf : UpperGradLipschitz f L_gradf)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(iftMatrix g θ x₁).toEuclideanLin (gradient f x₁) -
        (iftMatrix g θ x₂).toEuclideanLin (gradient f x₂)‖ ≤
      errCoeff f g θ L_Ainv L_B L_gradf μ x₁ * ‖x₁ - x₂‖ +
        L_B * L_gradf / μ * ‖x₁ - x₂‖ ^ 2 := by
  let D₁ := iftMatrix g θ x₁
  let D₂ := iftMatrix g θ x₂
  have hsplit : D₁.toEuclideanLin (gradient f x₁) - D₂.toEuclideanLin (gradient f x₂) =
      (D₁ - D₂).toEuclideanLin (gradient f x₁) +
        D₂.toEuclideanLin (gradient f x₁ - gradient f x₂) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  have hterm1 : ‖(D₁ - D₂).toEuclideanLin (gradient f x₁)‖ ≤
      lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖ * ‖gradient f x₁‖ := by
    calc ‖(D₁ - D₂).toEuclideanLin (gradient f x₁)‖
        ≤ ‖D₁ - D₂‖ * ‖gradient f x₁‖ := norm_toEuclideanLin_le (D₁ - D₂) _
      _ ≤ lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖ * ‖gradient f x₁‖ :=
          mul_le_mul_of_nonneg_right
            (l2_opNorm_iftMatrix_sub_le hμ hinv hAinv_lip hB_lip x₁ x₂) (norm_nonneg _)
  have hB₂_le : ‖jacYTheta g θ x₂‖ ≤ ‖jacYTheta g θ x₁‖ + L_B * ‖x₁ - x₂‖ := by
    have htri : ‖jacYTheta g θ x₂‖ ≤
        ‖jacYTheta g θ x₁‖ + ‖jacYTheta g θ x₁ - jacYTheta g θ x₂‖ := by
      calc ‖jacYTheta g θ x₂‖
          = ‖jacYTheta g θ x₁ - (jacYTheta g θ x₁ - jacYTheta g θ x₂)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖jacYTheta g θ x₁‖ + ‖jacYTheta g θ x₁ - jacYTheta g θ x₂‖ := norm_sub_le _ _
    exact htri.trans (add_le_add le_rfl (hB_lip x₁ x₂))
  have hgrad_div_nn : 0 ≤ L_gradf * ‖x₁ - x₂‖ / μ :=
    div_nonneg (mul_nonneg hf.nonneg (norm_nonneg _)) hμ.le
  have hterm2 : ‖D₂.toEuclideanLin (gradient f x₁ - gradient f x₂)‖ ≤
      (‖jacYTheta g θ x₁‖ + L_B * ‖x₁ - x₂‖) / μ * (L_gradf * ‖x₁ - x₂‖) := by
    calc ‖D₂.toEuclideanLin (gradient f x₁ - gradient f x₂)‖
        ≤ ‖D₂‖ * ‖gradient f x₁ - gradient f x₂‖ := norm_toEuclideanLin_le D₂ _
      _ ≤ (‖jacYTheta g θ x₂‖ / μ) * (L_gradf * ‖x₁ - x₂‖) :=
          mul_le_mul (l2_opNorm_iftMatrix_le hμ x₂ (hinv x₂)) (hf.lipschitz x₁ x₂)
            (norm_nonneg _) (div_nonneg (norm_nonneg _) hμ.le)
      _ = ‖jacYTheta g θ x₂‖ * (L_gradf * ‖x₁ - x₂‖ / μ) := by ring
      _ ≤ (‖jacYTheta g θ x₁‖ + L_B * ‖x₁ - x₂‖) * (L_gradf * ‖x₁ - x₂‖ / μ) :=
          mul_le_mul_of_nonneg_right hB₂_le hgrad_div_nn
      _ = (‖jacYTheta g θ x₁‖ + L_B * ‖x₁ - x₂‖) / μ * (L_gradf * ‖x₁ - x₂‖) := by ring
  calc ‖D₁.toEuclideanLin (gradient f x₁) - D₂.toEuclideanLin (gradient f x₂)‖
      = ‖(D₁ - D₂).toEuclideanLin (gradient f x₁) +
          D₂.toEuclideanLin (gradient f x₁ - gradient f x₂)‖ := by rw [hsplit]
    _ ≤ ‖(D₁ - D₂).toEuclideanLin (gradient f x₁)‖ +
          ‖D₂.toEuclideanLin (gradient f x₁ - gradient f x₂)‖ := norm_add_le _ _
    _ ≤ lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖ * ‖gradient f x₁‖ +
          (‖jacYTheta g θ x₁‖ + L_B * ‖x₁ - x₂‖) / μ * (L_gradf * ‖x₁ - x₂‖) :=
        add_le_add hterm1 hterm2
    _ = errCoeff f g θ L_Ainv L_B L_gradf μ x₁ * ‖x₁ - x₂‖ +
          L_B * L_gradf / μ * ‖x₁ - x₂‖ ^ 2 := by
        rw [errCoeff_eq_lipD]
        ring

end CoreLemmas

/-! ### A Posteriori and A Priori Hypergradient Error Bounds -/

section MainBounds

variable {d n : ℕ}

/-- **A posteriori hypergradient error bound (general `L_Ainv` version)**: computable bound in
terms of `epsT := ‖gradY g θ xtilde‖ / μ` and
`deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖` without needing
`lowerMin g θ`. -/
theorem aposteriori_hypergrad_bound_of_lipschitz_inv
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_Ainv L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hLAinv : 0 ≤ L_Ainv)
    (hAinv_lip : ∀ y₁ y₂, ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤ L_Ainv * ‖y₁ - y₂‖)
    (hLB : 0 ≤ L_B)
    (hB_lip : ∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖)
    (hf : UpperGradLipschitz f L_gradf)
    (xtilde qtilde : EuclideanSpace ℝ (Fin d)) :
    let epsT := ‖gradY g θ xtilde‖ / μ
    let deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ L_Ainv L_B L_gradf μ xtilde * epsT +
        (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
        (L_B * L_gradf / μ) * epsT ^ 2 := by
  intro epsT deltaT
  have hx : ‖xtilde - lowerMin g θ‖ ≤ epsT := hg.norm_sub_lowerMin_le_norm_gradY_div xtilde
  have hlin : ‖iftEstimate g θ xtilde qtilde -
      (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) * deltaT :=
    norm_iftEstimate_sub_iftMatrix_le hg.mu_pos (hg.isUnit_hessYY xtilde)
      (hg.l2_opNorm_hessYY_inv_le xtilde)
  have hstep1 : ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
        ‖(iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde) -
          (iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ))‖ := by
    calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
        = ‖(iftEstimate g θ xtilde qtilde -
              (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)) +
            ((iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde) -
              exactHypergrad f g θ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖iftEstimate g θ xtilde qtilde -
              (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ +
            ‖(iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde) -
              (iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ))‖ := by
          rw [exactHypergrad_def]
          exact norm_add_le _ _
      _ ≤ (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
            ‖(iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde) -
              (iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ))‖ :=
          add_le_add hlin le_rfl
  have hstep2 := norm_iftMatrix_mulVec_grad_sub_le hg.mu_pos hg.l2_opNorm_hessYY_inv_le
    hAinv_lip hB_lip hf xtilde (lowerMin g θ)
  have hcerr : 0 ≤ errCoeff f g θ L_Ainv L_B L_gradf μ xtilde :=
    errCoeff_nonneg hLAinv hLB hf.nonneg hg.mu_pos.le xtilde
  have hquad : 0 ≤ L_B * L_gradf / μ :=
    div_nonneg (mul_nonneg hLB hf.nonneg) hg.mu_pos.le
  have hxsq : ‖xtilde - lowerMin g θ‖ ^ 2 ≤ epsT ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
      ≤ (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
          (errCoeff f g θ L_Ainv L_B L_gradf μ xtilde * ‖xtilde - lowerMin g θ‖ +
            L_B * L_gradf / μ * ‖xtilde - lowerMin g θ‖ ^ 2) :=
        hstep1.trans (add_le_add le_rfl hstep2)
    _ ≤ (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
          (errCoeff f g θ L_Ainv L_B L_gradf μ xtilde * epsT +
            L_B * L_gradf / μ * epsT ^ 2) :=
        add_le_add le_rfl
          (add_le_add (mul_le_mul_of_nonneg_left hx hcerr) (mul_le_mul_of_nonneg_left hxsq hquad))
    _ = errCoeff f g θ L_Ainv L_B L_gradf μ xtilde * epsT +
          (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
          (L_B * L_gradf / μ) * epsT ^ 2 := by ring

/-- **A posteriori hypergradient error bound**: under `LowerSmoothStrongConvex`,
`LowerJacobianLipschitz`, and `UpperGradLipschitz`, bounds the hypergradient error purely in
terms of the computable residuals `epsT := ‖gradY g θ xtilde‖ / μ` and
`deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖`, with inverse-Hessian
Lipschitz constant `L_A / μ ^ 2`. -/
theorem aposteriori_hypergrad_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    (xtilde qtilde : EuclideanSpace ℝ (Fin d)) :
    let epsT := ‖gradY g θ xtilde‖ / μ
    let deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ xtilde * epsT +
        (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
        (L_B * L_gradf / μ) * epsT ^ 2 :=
  aposteriori_hypergrad_bound_of_lipschitz_inv hg
    (div_nonneg hjac.nonneg_LA (sq_nonneg μ)) (hg.hessYY_inv_lipschitz hjac)
    hjac.nonneg_LB hjac.jac_lipschitz hf xtilde qtilde

/-- Combined a posteriori bound pairing `‖xtilde - lowerMin g θ‖ ≤ epsT` with the
hypergradient error bound. -/
theorem aposteriori_hypergrad_and_lowerMin_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    (xtilde qtilde : EuclideanSpace ℝ (Fin d)) :
    let epsT := ‖gradY g θ xtilde‖ / μ
    let deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖
    ‖xtilde - lowerMin g θ‖ ≤ epsT ∧
      ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
        errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ xtilde * epsT +
          (‖jacYTheta g θ xtilde‖ / μ) * deltaT +
          (L_B * L_gradf / μ) * epsT ^ 2 :=
  ⟨hg.norm_sub_lowerMin_le_norm_gradY_div xtilde,
    aposteriori_hypergrad_bound hg hjac hf xtilde qtilde⟩

/-- **A priori hypergradient error bound (general `L_Ainv` version)**: bounds the hypergradient
error in terms of the tolerances `‖xtilde - lowerMin g θ‖ ≤ ε` and
`‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ` with coefficients evaluated
at the exact minimizer `lowerMin g θ`. -/
theorem apriori_hypergrad_bound_of_lipschitz_inv
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_Ainv L_B L_gradf ε δ : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hLAinv : 0 ≤ L_Ainv)
    (hAinv_lip : ∀ y₁ y₂, ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ ≤ L_Ainv * ‖y₁ - y₂‖)
    (hLB : 0 ≤ L_B)
    (hB_lip : ∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖)
    (hf : UpperGradLipschitz f L_gradf)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {xtilde qtilde : EuclideanSpace ℝ (Fin d)}
    (hx : ‖xtilde - lowerMin g θ‖ ≤ ε)
    (hq : ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ) :
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ L_Ainv L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ +
        (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε := by
  have hx_rev : ‖lowerMin g θ - xtilde‖ ≤ ε := by rwa [norm_sub_rev]
  have hlin : ‖iftEstimate g θ xtilde qtilde -
      (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) *
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ :=
    norm_iftEstimate_sub_iftMatrix_le hg.mu_pos (hg.isUnit_hessYY xtilde)
      (hg.l2_opNorm_hessYY_inv_le xtilde)
  have hstep1 : ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      (‖jacYTheta g θ xtilde‖ / μ) *
          ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ +
        ‖(iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ)) -
          (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ := by
    calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
        = ‖(iftEstimate g θ xtilde qtilde -
              (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)) +
            ((iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde) -
              exactHypergrad f g θ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖iftEstimate g θ xtilde qtilde -
              (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ +
            ‖(iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde) -
              exactHypergrad f g θ‖ := norm_add_le _ _
      _ ≤ (‖jacYTheta g θ xtilde‖ / μ) *
              ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ +
            ‖(iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ)) -
              (iftMatrix g θ xtilde).toEuclideanLin (gradient f xtilde)‖ := by
          rw [norm_sub_rev _ (exactHypergrad f g θ), exactHypergrad_def]
          exact add_le_add hlin le_rfl
  have hstep2 := norm_iftMatrix_mulVec_grad_sub_le hg.mu_pos hg.l2_opNorm_hessYY_inv_le
    hAinv_lip hB_lip hf (lowerMin g θ) xtilde
  have hcerr : 0 ≤ errCoeff f g θ L_Ainv L_B L_gradf μ (lowerMin g θ) :=
    errCoeff_nonneg hLAinv hLB hf.nonneg hg.mu_pos.le (lowerMin g θ)
  have hquad : 0 ≤ L_B * L_gradf / μ :=
    div_nonneg (mul_nonneg hLB hf.nonneg) hg.mu_pos.le
  have hxsq : ‖lowerMin g θ - xtilde‖ ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hε).mpr hx_rev
  have hB_xt : ‖jacYTheta g θ xtilde‖ ≤ ‖jacYTheta g θ (lowerMin g θ)‖ + L_B * ε := by
    have htri : ‖jacYTheta g θ xtilde‖ ≤
        ‖jacYTheta g θ (lowerMin g θ)‖ +
          ‖jacYTheta g θ xtilde - jacYTheta g θ (lowerMin g θ)‖ := by
      calc ‖jacYTheta g θ xtilde‖
          = ‖jacYTheta g θ (lowerMin g θ) +
              (jacYTheta g θ xtilde - jacYTheta g θ (lowerMin g θ))‖ := by rw [add_sub_cancel]
        _ ≤ ‖jacYTheta g θ (lowerMin g θ)‖ +
              ‖jacYTheta g θ xtilde - jacYTheta g θ (lowerMin g θ)‖ := norm_add_le _ _
    exact htri.trans (add_le_add le_rfl
      ((hB_lip xtilde (lowerMin g θ)).trans (mul_le_mul_of_nonneg_left hx hLB)))
  have hlin_term : (‖jacYTheta g θ xtilde‖ / μ) *
      ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤
      (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B / μ) * δ * ε := by
    calc (‖jacYTheta g θ xtilde‖ / μ) *
            ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖
        ≤ (‖jacYTheta g θ xtilde‖ / μ) * δ :=
          mul_le_mul_of_nonneg_left hq (div_nonneg (norm_nonneg _) hg.mu_pos.le)
      _ = ‖jacYTheta g θ xtilde‖ * (δ / μ) := by ring
      _ ≤ (‖jacYTheta g θ (lowerMin g θ)‖ + L_B * ε) * (δ / μ) :=
          mul_le_mul_of_nonneg_right hB_xt (div_nonneg hδ hg.mu_pos.le)
      _ = (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B / μ) * δ * ε := by ring
  calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
      ≤ (‖jacYTheta g θ xtilde‖ / μ) *
            ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ +
          (errCoeff f g θ L_Ainv L_B L_gradf μ (lowerMin g θ) * ‖lowerMin g θ - xtilde‖ +
            L_B * L_gradf / μ * ‖lowerMin g θ - xtilde‖ ^ 2) :=
        hstep1.trans (add_le_add le_rfl hstep2)
    _ ≤ ((‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B / μ) * δ * ε) +
          (errCoeff f g θ L_Ainv L_B L_gradf μ (lowerMin g θ) * ε +
            L_B * L_gradf / μ * ε ^ 2) :=
        add_le_add hlin_term
          (add_le_add (mul_le_mul_of_nonneg_left hx_rev hcerr)
            (mul_le_mul_of_nonneg_left hxsq hquad))
    _ = errCoeff f g θ L_Ainv L_B L_gradf μ (lowerMin g θ) * ε +
          (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ +
          (L_B * L_gradf / μ) * ε ^ 2 +
          (L_B / μ) * δ * ε := by ring

/-- **A priori hypergradient error bound**: under `LowerSmoothStrongConvex`,
`LowerJacobianLipschitz`, and `UpperGradLipschitz`, if `‖xtilde - lowerMin g θ‖ ≤ ε` and
`‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ` (`0 ≤ ε`, `0 ≤ δ`), then
the hypergradient error obeys the explicit `O(ε + δ + ε^2 + δ ε)` bound with `L_Ainv = L_A / μ^2`.
-/
theorem apriori_hypergrad_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf ε δ : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {xtilde qtilde : EuclideanSpace ℝ (Fin d)}
    (hx : ‖xtilde - lowerMin g θ‖ ≤ ε)
    (hq : ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ) :
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ +
        (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε :=
  apriori_hypergrad_bound_of_lipschitz_inv hg
    (div_nonneg hjac.nonneg_LA (sq_nonneg μ)) (hg.hessYY_inv_lipschitz hjac)
    hjac.nonneg_LB hjac.jac_lipschitz hf hε hδ hx hq

/-- **Asymptotic big-`O` consequence of the a priori bound**: there exists `C > 0` independent of
`ε, δ ≥ 0` such that `‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
C * (ε + δ + ε ^ 2 + δ ^ 2)`. -/
theorem apriori_hypergrad_bigO
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) :
    ∃ C > 0, ∀ ε ≥ 0, ∀ δ ≥ 0, ∀ xtilde qtilde : EuclideanSpace ℝ (Fin d),
      ‖xtilde - lowerMin g θ‖ ≤ ε →
      ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ →
      ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
        C * (ε + δ + ε ^ 2 + δ ^ 2) := by
  let c₁ := errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ)
  let c₂ := ‖jacYTheta g θ (lowerMin g θ)‖ / μ
  let c₃ := L_B * L_gradf / μ
  let c₄ := L_B / μ
  have hc₁ : 0 ≤ c₁ := errCoeff_nonneg (div_nonneg hjac.nonneg_LA (sq_nonneg μ))
    hjac.nonneg_LB hf.nonneg hg.mu_pos.le (lowerMin g θ)
  have hc₂ : 0 ≤ c₂ := div_nonneg (norm_nonneg _) hg.mu_pos.le
  have hc₃ : 0 ≤ c₃ := div_nonneg (mul_nonneg hjac.nonneg_LB hf.nonneg) hg.mu_pos.le
  have hc₄ : 0 ≤ c₄ := div_nonneg hjac.nonneg_LB hg.mu_pos.le
  let C := c₁ + c₂ + c₃ + c₄ + 1
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, fun ε hε δ hδ xtilde qtilde hx hq ↦ ?_⟩
  have hbound := apriori_hypergrad_bound hg hjac hf hε hδ hx hq
  have hcross : δ * ε ≤ ε ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg (ε - δ)]
  have h1 : c₁ * ε ≤ C * ε := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hε
  have h2 : c₂ * δ ≤ C * δ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hδ
  have h3 : c₃ * ε ^ 2 + c₄ * δ * ε ≤ C * (ε ^ 2 + δ ^ 2) := by
    calc c₃ * ε ^ 2 + c₄ * δ * ε
        = c₃ * ε ^ 2 + c₄ * (δ * ε) := by ring
      _ ≤ c₃ * ε ^ 2 + c₄ * (ε ^ 2 + δ ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hcross hc₄)
      _ = (c₃ + c₄) * ε ^ 2 + c₄ * δ ^ 2 := by ring
      _ ≤ C * ε ^ 2 + C * δ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg ε))
            (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg δ))
      _ = C * (ε ^ 2 + δ ^ 2) := by ring
  calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
      ≤ c₁ * ε + c₂ * δ + (c₃ * ε ^ 2 + c₄ * δ * ε) := by
        dsimp only [c₁, c₂, c₃, c₄]
        linarith [hbound]
    _ ≤ C * ε + C * δ + C * (ε ^ 2 + δ ^ 2) := add_le_add (add_le_add h1 h2) h3
    _ = C * (ε + δ + ε ^ 2 + δ ^ 2) := by ring

/-- **Convergence to zero of the IFT hypergradient error**: for every `r > 0`, there exists
`η > 0` such that `‖xtilde - lowerMin g θ‖ ≤ η` and
`‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ η` imply
`‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤ r`. -/
theorem apriori_hypergrad_tendsto_zero
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) :
    ∀ r > 0, ∃ η > 0, ∀ xtilde qtilde : EuclideanSpace ℝ (Fin d),
      ‖xtilde - lowerMin g θ‖ ≤ η →
      ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ η →
      ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤ r := by
  obtain ⟨C, hC, hbigO⟩ := apriori_hypergrad_bigO hg hjac hf
  intro r hr
  let η := min 1 (r / (4 * C))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hr (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_le_div : η ≤ r / (4 * C) := min_le_right _ _
  refine ⟨η, hη_pos, fun xtilde qtilde hx hq ↦ ?_⟩
  have hη_sq : η ^ 2 ≤ η := by nlinarith
  have hstep := hbigO η hη_pos.le η hη_pos.le xtilde qtilde hx hq
  calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
      ≤ C * (η + η + η ^ 2 + η ^ 2) := hstep
    _ ≤ C * (4 * η) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = 4 * C * η := by ring
    _ ≤ 4 * C * (r / (4 * C)) := mul_le_mul_of_nonneg_left hη_le_div (by positivity)
    _ = r := by field_simp [hC.ne']

end MainBounds

/-! ### Classical IFT Linear Bounds and Conjugate Gradient Realization -/

section LiteratureBounds

variable {d n : ℕ}

/-- **Pedregosa (2016) `O(ε)` IFT error bound on bounded tolerances**: for every upper tolerance
`ε₀ > 0`, there exists `C > 0` such that whenever `ε ∈ Set.Icc 0 ε₀`,
`‖xtilde - lowerMin g θ‖ ≤ ε`, and
`‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ ε`, the hypergradient error
is at most `C * ε`. -/
theorem ift_hypergrad_bigO_of_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf ε₀ : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ ε ∈ Set.Icc 0 ε₀, ∀ xtilde qtilde : EuclideanSpace ℝ (Fin d),
      ‖xtilde - lowerMin g θ‖ ≤ ε →
      ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ ε →
      ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤ C * ε := by
  obtain ⟨C₀, hC₀, hbigO⟩ := apriori_hypergrad_bigO hg hjac hf
  let C := 2 * C₀ * (1 + ε₀)
  have hC : 0 < C := mul_pos (mul_pos two_pos hC₀) (add_pos one_pos hε₀)
  refine ⟨C, hC, fun ε hε xtilde qtilde hx hq ↦ ?_⟩
  have hε0 : 0 ≤ ε := hε.1
  have hε_ub : ε ≤ ε₀ := hε.2
  have hsq : ε ^ 2 ≤ ε₀ * ε := by nlinarith
  calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
      ≤ C₀ * (ε + ε + ε ^ 2 + ε ^ 2) := hbigO ε hε0 ε hε0 xtilde qtilde hx hq
    _ ≤ C₀ * (2 * ε + 2 * (ε₀ * ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    _ = C * ε := by dsimp only [C]; ring

/-- **Finite termination residual of Conjugate Gradients on the IFT linear system**: after
`k ≥ d` steps of `Matrix.cgIterate`, the residual
`‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖` vanishes identically. -/
theorem cgIterate_hessYY_residual_eq_zero
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (xtilde q₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : d ≤ k) :
    ‖(hessYY g θ xtilde).toEuclideanLin
        ((hessYY g θ xtilde).cgIterate (gradient f xtilde) q₀ k) - gradient f xtilde‖ = 0 := by
  have hcg : (hessYY g θ xtilde).cgIterate (gradient f xtilde) q₀ k =
      (hessYY g θ xtilde)⁻¹.toEuclideanLin (gradient f xtilde) :=
    Matrix.cgIterate_eq_of_card_le (hg.posDef_hessYY xtilde) (gradient f xtilde) q₀
      (by simpa only [Fintype.card_fin] using hk)
  rw [hcg, hessYY_mulVec_inv_cancel (hg.isUnit_hessYY xtilde), sub_self, norm_zero]

/-- **Explicit IFT+CG `O(ε)` bound**: for any upper tolerance `ε₀ > 0`, running Conjugate
Gradients for `k ≥ d` steps yields an `O(ε)` hypergradient error whenever
`‖xtilde - lowerMin g θ‖ ≤ ε` and `ε ∈ Set.Icc 0 ε₀`. -/
theorem ift_cg_hypergrad_bigO_of_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf ε₀ : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ ε ∈ Set.Icc 0 ε₀, ∀ xtilde q₀ : EuclideanSpace ℝ (Fin d), ∀ k : ℕ, d ≤ k →
      ‖xtilde - lowerMin g θ‖ ≤ ε →
      ‖iftEstimate g θ xtilde ((hessYY g θ xtilde).cgIterate (gradient f xtilde) q₀ k) -
          exactHypergrad f g θ‖ ≤ C * ε := by
  obtain ⟨C, hC, hbound⟩ := ift_hypergrad_bigO_of_le hg hjac hf hε₀
  refine ⟨C, hC, fun ε hε xtilde q₀ k hk hx ↦ hbound ε hε xtilde _ hx ?_⟩
  rw [cgIterate_hessYY_residual_eq_zero hg xtilde q₀ hk]
  exact hε.1

/-- **Zucchet–Sacramento (2022) linear bound (product-form tolerance threshold)**: there exists
`C > 0` independent of `ε, δ ≥ 0` such that whenever `2 * max L_A L_B * ε < μ`,
`‖xtilde - lowerMin g θ‖ ≤ ε`, and
`‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ`, the hypergradient error is
at most `C * (ε + δ)`. -/
theorem ift_hypergrad_linear_bound_of_lt
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) :
    ∃ C > 0, ∀ ε ≥ 0, ∀ δ ≥ 0, 2 * max L_A L_B * ε < μ →
      ∀ xtilde qtilde : EuclideanSpace ℝ (Fin d),
        ‖xtilde - lowerMin g θ‖ ≤ ε →
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ →
        ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤ C * (ε + δ) := by
  let c₁ := errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) + L_gradf / 2
  let c₂ := ‖jacYTheta g θ (lowerMin g θ)‖ / μ + 1 / 2
  let C := max c₁ c₂
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂]
    linarith [div_nonneg (norm_nonneg (jacYTheta g θ (lowerMin g θ))) hg.mu_pos.le]
  have hC_pos : 0 < C := lt_of_lt_of_le hc₂_pos (le_max_right c₁ c₂)
  refine ⟨C, hC_pos, fun ε hε δ hδ hsmall xtilde qtilde hx hq ↦ ?_⟩
  have hbound := apriori_hypergrad_bound hg hjac hf hε hδ hx hq
  have hLB_eps : 2 * L_B * ε < μ := by
    have hle : 2 * L_B * ε ≤ 2 * max L_A L_B * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right L_A L_B) zero_le_two) hε
    exact lt_of_le_of_lt hle hsmall
  have hfrac : L_B * ε / μ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hg.mu_pos zero_lt_two]
    linarith
  have hquad : (L_B * L_gradf / μ) * ε ^ 2 ≤ (L_gradf / 2) * ε := by
    calc (L_B * L_gradf / μ) * ε ^ 2
        = (L_B * ε / μ) * (L_gradf * ε) := by ring
      _ ≤ (1 / 2) * (L_gradf * ε) :=
          mul_le_mul_of_nonneg_right hfrac (mul_nonneg hf.nonneg hε)
      _ = (L_gradf / 2) * ε := by ring
  have hcross : (L_B / μ) * δ * ε ≤ (1 / 2) * δ := by
    calc (L_B / μ) * δ * ε
        = (L_B * ε / μ) * δ := by ring
      _ ≤ (1 / 2) * δ := mul_le_mul_of_nonneg_right hfrac hδ
  have hc₁_le : c₁ ≤ C := le_max_left c₁ c₂
  have hc₂_le : c₂ ≤ C := le_max_right c₁ c₂
  calc ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖
      ≤ errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
          (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ +
          (L_B * L_gradf / μ) * ε ^ 2 +
          (L_B / μ) * δ * ε := hbound
    _ ≤ errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
          (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ +
          (L_gradf / 2) * ε + (1 / 2) * δ := by
        linarith [hquad, hcross]
    _ = c₁ * ε + c₂ * δ := by dsimp only [c₁, c₂]; ring
    _ ≤ C * ε + C * δ :=
        add_le_add (mul_le_mul_of_nonneg_right hc₁_le hε) (mul_le_mul_of_nonneg_right hc₂_le hδ)
    _ = C * (ε + δ) := by ring

/-- **Zucchet–Sacramento (2022) linear bound (division-form tolerance threshold)**: when
`0 < max L_A L_B`, there exists `C > 0` independent of `ε, δ ≥ 0` such that
`ε < μ / (2 * max L_A L_B)` implies `‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
C * (ε + δ)`. -/
theorem ift_hypergrad_linear_bound_of_lt_div
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    (hmax : 0 < max L_A L_B) :
    ∃ C > 0, ∀ ε ≥ 0, ∀ δ ≥ 0, ε < μ / (2 * max L_A L_B) →
      ∀ xtilde qtilde : EuclideanSpace ℝ (Fin d),
        ‖xtilde - lowerMin g θ‖ ≤ ε →
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ →
        ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤ C * (ε + δ) := by
  obtain ⟨C, hC, hbound⟩ := ift_hypergrad_linear_bound_of_lt hg hjac hf
  refine ⟨C, hC, fun ε hε δ hδ hlt xtilde qtilde hx hq ↦ ?_⟩
  exact hbound ε hε δ hδ ((lt_div_iff₀' (mul_pos two_pos hmax)).mp hlt) xtilde qtilde hx hq

end LiteratureBounds

/-! ### Errata Counterexamples and Non-Vacuity `Fin 2` Witness -/

section CounterexamplesAndWitness

private lemma fin1_l2_opNorm_diagonal_scalar (a : ℝ) :
    ‖(Matrix.diagonal (fun _ : Fin 1 ↦ a))‖ = |a| := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg a)).mpr fun _ ↦ le_rfl) ?_
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun _ : Fin 1 ↦ a) 0

private lemma fin1_norm_single (a : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 1) a‖ = |a| := by
  simp [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private lemma single_apply_eq {m : ℕ} (i j : Fin m) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin m)) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma proj_apply {m : ℕ} (i : Fin m) (v : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace.proj (ι := Fin m) (𝕜 := ℝ) i) v = v i := rfl

private lemma hasFDerivAt_coord {m : ℕ} (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z i)
      (EuclideanSpace.proj (ι := Fin m) (𝕜 := ℝ) i) y :=
  (EuclideanSpace.proj (ι := Fin m) (𝕜 := ℝ) i).hasFDerivAt (x := y)

private lemma hasFDerivAt_coord_sq {m : ℕ} (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (z i) ^ 2)
      ((2 * y i) • EuclideanSpace.proj (ι := Fin m) (𝕜 := ℝ) i) y := by
  have hp := hasFDerivAt_coord i y
  refine ((hp.mul hp).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    change (z i) ^ 2 = z i * z i; rw [sq])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, proj_apply]
  ring

private lemma hasFDerivAt_cos_coord {m : ℕ} (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ Real.cos (z i))
      ((-Real.sin (y i)) • EuclideanSpace.proj (ι := Fin m) (𝕜 := ℝ) i) y :=
  ((Real.hasDerivAt_cos (y i)).comp_hasFDerivAt y (hasFDerivAt_coord i y)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasFDerivAt_sin_coord {m : ℕ} (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ Real.sin (z i))
      ((Real.cos (y i)) • EuclideanSpace.proj (ι := Fin m) (𝕜 := ℝ) i) y :=
  ((Real.hasDerivAt_sin (y i)).comp_hasFDerivAt y (hasFDerivAt_coord i y)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma gradY_eq_of_hasFDerivAt {m k : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {t : EuclideanSpace ℝ (Fin k)} {y u : EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hfd : HasFDerivAt (fun z ↦ g z t) L y) (hL : ∀ v, L v = ⟪u, v⟫_ℝ) :
    gradY g t y = u := by
  have hL' : L = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u :=
    ContinuousLinearMap.ext fun v ↦ (hL v).trans (InnerProductSpace.toDual_apply_apply).symm
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hL')).gradient

private lemma loewner_diagonal_bounds {m : ℕ} {μ L : ℝ} {d : Fin m → ℝ}
    (hlo : ∀ i, μ ≤ d i) (hhi : ∀ i, d i ≤ L) :
    μ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ Matrix.diagonal d ∧
      Matrix.diagonal d ≤ L • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hd : Matrix.diagonal d - μ • (1 : Matrix (Fin m) (Fin m) ℝ) =
        Matrix.diagonal (fun i ↦ d i - μ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd]
    exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hlo i)
  · rw [Matrix.le_iff]
    have hd : L • (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ L - d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd]
    exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hhi i)

private lemma hessYY_eq_of_hasFDerivAt {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin m) (Fin m) ℝ}
    (hfd : HasFDerivAt (gradY g θ) (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A) y) :
    hessYY g θ y = A := by
  rw [hessYY_def, hfd.fderiv, StarAlgEquiv.symm_apply_apply]

/-- **Counterexample to the literal `‖A(x)⁻¹‖ ≤ μ` inverse-Hessian Lipschitz hypothesis**: on
`EuclideanSpace ℝ (Fin 1)` with `θ = 0` and `g(y, θ) = (3 / 8) * (y 0) ^ 2 - cos (y 0) / 4`,
the lower-level problem satisfies `LowerSmoothStrongConvex g 0 (1 / 2) 1`, every Hessian satisfies
`IsUnit (hessYY g 0 y)` and `‖(hessYY g 0 y)⁻¹‖ ≤ 2`, `hessYY g 0` is `(1 / 4)`-Lipschitz, yet
`(1 / 4 / 2 ^ 2) * ‖y₁ - y₂‖ < ‖(hessYY g 0 y₁)⁻¹ - (hessYY g 0 y₂)⁻¹‖` at `y₁ = 0`,
`y₂ = single 0 π`. -/
theorem errata_hessYY_inv_lipschitz_mu_typo_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)) (μ L_A : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin 1)),
      LowerSmoothStrongConvex g θ (1 / 2) 1 ∧
      0 < μ ∧ (∀ y, IsUnit (hessYY g θ y)) ∧ (∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ μ) ∧
      0 ≤ L_A ∧ (∀ u v, ‖hessYY g θ u - hessYY g θ v‖ ≤ L_A * ‖u - v‖) ∧
      (L_A / μ ^ 2) * ‖y₁ - y₂‖ < ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y _ ↦ (3 / 8) * (y 0) ^ 2 - Real.cos (y 0) / 4
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hgradY : ∀ y : EuclideanSpace ℝ (Fin 1),
      gradY g θ y = (3 / 4 * y 0 + Real.sin (y 0) / 4) • EuclideanSpace.single 0 1 := fun y ↦ by
    have h1 := ((hasFDerivAt_coord_sq (0 : Fin 1) y).const_mul (3 / 8))
    have h2 := ((hasFDerivAt_cos_coord (0 : Fin 1) y).const_mul (4⁻¹ : ℝ))
    have hfd : HasFDerivAt (fun z ↦ g z θ)
        ((3 / 8 : ℝ) • ((2 * y 0) • p0) - (4⁻¹ : ℝ) • ((-Real.sin (y 0)) • p0)) y := by
      simpa only [g, div_eq_inv_mul, mul_comm (4⁻¹ : ℝ)] using h1.fun_sub h2
    refine gradY_eq_of_hasFDerivAt hfd fun v ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_one, PiLp.smul_apply, single_apply_eq, Fin.isValue,
      ↓reduceIte, mul_one, p0, proj_apply]
    ring
  have hhess : ∀ y : EuclideanSpace ℝ (Fin 1),
      hessYY g θ y = Matrix.diagonal (fun _ ↦ 3 / 4 + Real.cos (y 0) / 4) := fun y ↦ by
    have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 3 / 4 * z 0 + Real.sin (z 0) / 4)
        ((3 / 4 : ℝ) • p0 + (4⁻¹ : ℝ) • ((Real.cos (y 0)) • p0)) y := by
      simpa only [div_eq_inv_mul, mul_comm (4⁻¹ : ℝ)] using
        ((hasFDerivAt_coord (0 : Fin 1) y).const_mul (3 / 4)).fun_add
          ((hasFDerivAt_sin_coord (0 : Fin 1) y).const_mul (4⁻¹ : ℝ))
    refine hessYY_eq_of_hasFDerivAt ?_
    rw [show gradY g θ =
        fun z ↦ (3 / 4 * z 0 + Real.sin (z 0) / 4) • EuclideanSpace.single 0 1 from
      funext hgradY]
    refine (hc.smul_const (EuclideanSpace.single 0 1)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i; fin_cases i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, add_apply, smul_apply, p0]
    ring
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ g y θ) := by
    have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff.of_le le_top
    have hcos : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (y 0)) :=
      (Real.contDiff_cos.of_le le_top).comp h0
    simpa only [g, sq] using (contDiff_const.mul (h0.mul h0)).sub (hcos.div_const 4)
  have hloew : ∀ y, (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ hessYY g θ y ∧
      hessYY g θ y ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun y ↦ by
    rw [hhess y]
    exact loewner_diagonal_bounds
      (fun _ ↦ by linarith [Real.neg_one_le_cos (y 0)])
      (fun _ ↦ by linarith [Real.cos_le_one (y 0)])
  have hsc : LowerSmoothStrongConvex g θ (1 / 2) 1 := ⟨by norm_num, by norm_num, hcd, hloew⟩
  have hinv_le : ∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ 2 := fun y ↦
    (hsc.l2_opNorm_hessYY_inv_le y).trans (by norm_num)
  have hlip : ∀ u v, ‖hessYY g θ u - hessYY g θ v‖ ≤ (1 / 4 : ℝ) * ‖u - v‖ := fun u v ↦ by
    have hd : hessYY g θ u - hessYY g θ v =
        Matrix.diagonal (fun _ : Fin 1 ↦ (Real.cos (u 0) - Real.cos (v 0)) / 4) := by
      rw [hhess u, hhess v]; ext i j; fin_cases i; fin_cases j; simp; ring
    rw [hd, fin1_l2_opNorm_diagonal_scalar, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hcos_lip := LipschitzWith.dist_le_mul Real.lipschitzWith_cos (u 0) (v 0)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos_lip
    have hu0 : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    linarith
  let y₁ : EuclideanSpace ℝ (Fin 1) := 0
  let y₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 Real.pi
  have hA₁ : hessYY g θ y₁ = 1 := by
    rw [hhess y₁, show y₁ 0 = 0 from rfl, Real.cos_zero]
    ext i j; fin_cases i; fin_cases j; norm_num
  have hA₂ : hessYY g θ y₂ = (1 / 2 : ℝ) • 1 := by
    rw [hhess y₂, show y₂ 0 = Real.pi by simp [y₂], Real.cos_pi]
    ext i j; fin_cases i; fin_cases j; norm_num
  have hA₂_inv : (hessYY g θ y₂)⁻¹ = (2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv; rw [hA₂]; ext i j; fin_cases i; fin_cases j; norm_num
  have hdiff_inv : ‖(hessYY g θ y₁)⁻¹ - (hessYY g θ y₂)⁻¹‖ = 1 := by
    rw [hA₁, inv_one, hA₂_inv]
    have hd : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • 1 =
        Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [hd, fin1_l2_opNorm_diagonal_scalar, abs_neg, abs_one]
  have hy_dist : ‖y₁ - y₂‖ = Real.pi := by
    rw [show y₁ - y₂ = -(EuclideanSpace.single 0 Real.pi) by simp [y₁, y₂], norm_neg,
      fin1_norm_single, abs_of_pos Real.pi_pos]
  refine ⟨g, θ, 2, 1 / 4, y₁, y₂, hsc, zero_lt_two, hsc.isUnit_hessYY, hinv_le,
    by norm_num, hlip, ?_⟩
  rw [hdiff_inv, hy_dist]
  linarith [Real.pi_lt_four]

/-- **Counterexample to the literal `‖A(x)⁻¹‖ ≤ μ` IFT-matrix Lipschitz hypothesis**: on
`EuclideanSpace ℝ (Fin 1)` with `θ = 0` and `g(y, θ) = (y 0) ^ 2 / 4 + ((y 0) ^ 2 / 2) * (θ 0)`,
`LowerSmoothStrongConvex g 0 (1 / 2) (1 / 2)` holds, `‖(hessYY g 0 y)⁻¹‖ ≤ 2` (`μ = 2`),
`(hessYY g 0 ·)⁻¹` is `0`-Lipschitz, `jacYTheta g 0` is `1`-Lipschitz, yet
`lipD g 0 0 1 2 0 * ‖0 - single 0 1‖ < ‖iftMatrix g 0 0 - iftMatrix g 0 (single 0 1)‖`. -/
theorem errata_iftMatrix_lipschitz_mu_typo_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)) (μ L_Ainv L_B : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 1)),
      LowerSmoothStrongConvex g θ (1 / 2) (1 / 2) ∧
      0 < μ ∧ (∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ μ) ∧
      0 ≤ L_Ainv ∧ (∀ u v, ‖(hessYY g θ u)⁻¹ - (hessYY g θ v)⁻¹‖ ≤ L_Ainv * ‖u - v‖) ∧
      0 ≤ L_B ∧ (∀ u v, ‖jacYTheta g θ u - jacYTheta g θ v‖ ≤ L_B * ‖u - v‖) ∧
      lipD g θ L_Ainv L_B μ x₁ * ‖x₁ - x₂‖ < ‖iftMatrix g θ x₁ - iftMatrix g θ x₂‖ := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y t ↦ (y 0) ^ 2 / 4 + ((y 0) ^ 2 / 2) * (t 0)
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hgradY : ∀ t y : EuclideanSpace ℝ (Fin 1),
      gradY g t y = ((1 / 2 + t 0) * y 0) • EuclideanSpace.single 0 1 := fun t y ↦ by
    have hsq := hasFDerivAt_coord_sq (0 : Fin 1) y
    have hfd : HasFDerivAt (fun z ↦ g z t)
        ((4⁻¹ : ℝ) • ((2 * y 0) • p0) + (t 0 * 2⁻¹ : ℝ) • ((2 * y 0) • p0)) y := by
      simpa only [g, div_eq_inv_mul, mul_comm (4⁻¹ : ℝ), mul_comm (2⁻¹ : ℝ),
        mul_assoc, smul_smul] using (hsq.const_mul (4⁻¹ : ℝ)).fun_add
          ((hsq.const_mul (2⁻¹ : ℝ)).mul_const (t 0))
    refine gradY_eq_of_hasFDerivAt hfd fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_one, PiLp.smul_apply, single_apply_eq, Fin.isValue,
      ↓reduceIte, mul_one, p0, proj_apply]
    ring
  have hhess : ∀ y : EuclideanSpace ℝ (Fin 1), hessYY g θ y = (1 / 2 : ℝ) • 1 := fun y ↦ by
    refine hessYY_eq_of_hasFDerivAt ?_
    rw [show gradY g θ = fun z ↦ ((1 / 2 : ℝ) * z 0) • EuclideanSpace.single 0 1 from
      funext fun z ↦ by simp [hgradY, θ]]
    refine (((hasFDerivAt_coord (0 : Fin 1) y).const_mul (1 / 2)).smul_const
      (EuclideanSpace.single 0 1)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i; fin_cases i
    simp [smul_apply]
  have hhess_inv : ∀ y : EuclideanSpace ℝ (Fin 1), (hessYY g θ y)⁻¹ = (2 : ℝ) • 1 := fun y ↦ by
    apply Matrix.inv_eq_right_inv; rw [hhess y]; ext i j; fin_cases i; fin_cases j; norm_num
  have hjac : ∀ y : EuclideanSpace ℝ (Fin 1),
      jacYTheta g θ y = Matrix.diagonal (fun _ ↦ y 0) := fun y ↦ by
    have hfd : HasFDerivAt (fun t ↦ gradY g t y)
        (p0.smulRight (y 0 • EuclideanSpace.single 0 1)) θ := by
      have hsum : (fun t ↦ gradY g t y) = fun t ↦
          (1 / 2 * y 0) • EuclideanSpace.single 0 1 +
            (t 0) • (y 0 • EuclideanSpace.single 0 1) := by
        ext t i; fin_cases i
        simp [hgradY t y]
        ring
      rw [hsum]
      exact ((hasFDerivAt_const _ θ).fun_add
        ((hasFDerivAt_coord (0 : Fin 1) θ).smul_const _)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [p0])
    ext j k; fin_cases j; fin_cases k
    rw [jacYTheta_apply, hfd.fderiv]
    simp [p0]
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ g y θ) := by
    have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff.of_le le_top
    simpa only [g, sq, show θ 0 = 0 from rfl, mul_zero, add_zero] using (h0.mul h0).div_const 4
  have hsc : LowerSmoothStrongConvex g θ (1 / 2) (1 / 2) :=
    ⟨by norm_num, le_rfl, hcd, fun y ↦ by rw [hhess y]; exact ⟨le_rfl, le_rfl⟩⟩
  have hinv_le : ∀ y, ‖(hessYY g θ y)⁻¹‖ ≤ 2 := fun y ↦ by
    rw [hhess_inv y]
    have hd : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ 2) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hd, fin1_l2_opNorm_diagonal_scalar]; norm_num
  have hinv_lip : ∀ u v, ‖(hessYY g θ u)⁻¹ - (hessYY g θ v)⁻¹‖ ≤ 0 * ‖u - v‖ := fun u v ↦ by
    rw [hhess_inv u, hhess_inv v, sub_self, norm_zero, zero_mul]
  have hB_lip : ∀ u v, ‖jacYTheta g θ u - jacYTheta g θ v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    have hd : jacYTheta g θ u - jacYTheta g θ v =
        Matrix.diagonal (fun _ : Fin 1 ↦ u 0 - v 0) := by
      rw [hjac u, hjac v]; ext i j; fin_cases i; fin_cases j; simp
    rw [hd, fin1_l2_opNorm_diagonal_scalar, one_mul]
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := 0
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hD₁ : iftMatrix g θ x₁ = 0 := by
    rw [iftMatrix_def, hjac x₁, show x₁ 0 = 0 from rfl]; simp
  have hD₂ : iftMatrix g θ x₂ = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℝ)) := by
    rw [iftMatrix_def, hjac x₂, hhess_inv x₂, show x₂ 0 = 1 by simp [x₂]]
    ext i j; fin_cases i; fin_cases j; norm_num
  have hD_diff : ‖iftMatrix g θ x₁ - iftMatrix g θ x₂‖ = 2 := by
    rw [hD₁, zero_sub, norm_neg, hD₂, fin1_l2_opNorm_diagonal_scalar]; norm_num
  have hlipD_val : lipD g θ 0 1 2 x₁ * ‖x₁ - x₂‖ = 1 / 2 := by
    rw [lipD_def, mul_zero, zero_add, show x₁ - x₂ = -(EuclideanSpace.single 0 1) by simp [x₁, x₂],
      norm_neg, fin1_norm_single, abs_one, mul_one]
  refine ⟨g, θ, 2, 0, 1, x₁, x₂, hsc, zero_lt_two, hinv_le, le_rfl, hinv_lip, zero_le_one,
    hB_lip, ?_⟩
  rw [hD_diff, hlipD_val]
  norm_num

/-- **Non-trivial `Fin 2` non-vacuity witness** for `aposteriori_hypergrad_bound` and
`apriori_hypergrad_bound`: on `EuclideanSpace ℝ (Fin 2)` at `θ = 0` with upper-level objective
`f(y) = ‖y - (1, 2)‖ ^ 2 / 2` and lower-level objective
`g(y, t) = y₀ ^ 2 + y₁ ^ 2 / 2 - cos y₀ / 4 + (y₀ ^ 2 / 2) t₀ - y₀ t₀ - y₁ t₁`, every structural
parameter is strictly positive (`μ = 1 < L = 3`, `L_A = 1 / 4 > 0`, `L_B = 1 > 0`,
`L_gradf = 1 > 0`), and at `(xtilde, qtilde) = ((0, 1), (0, 0))` both residuals `epsT`, `deltaT`
and the true hypergradient error are strictly positive and satisfy both the a posteriori and
a priori error bounds. -/
theorem hypergrad_error_bounds_fin_two_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ xtilde qtilde : EuclideanSpace ℝ (Fin 2)),
      LowerSmoothStrongConvex g θ 1 3 ∧
      LowerJacobianLipschitz g θ (1 / 4) 1 ∧
      UpperGradLipschitz f 1 ∧
      0 < ‖gradY g θ xtilde‖ / 1 ∧
      0 < ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ∧
      0 < ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ∧
      (let epsT := ‖gradY g θ xtilde‖ / 1
       let deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖
       ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
         errCoeff f g θ ((1 / 4) / 1 ^ 2) 1 1 1 xtilde * epsT +
           (‖jacYTheta g θ xtilde‖ / 1) * deltaT + (1 * 1 / 1) * epsT ^ 2) ∧
      (∀ ε δ, 0 ≤ ε → 0 ≤ δ → ‖xtilde - lowerMin g θ‖ ≤ ε →
        ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤ δ →
        ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
          errCoeff f g θ ((1 / 4) / 1 ^ 2) 1 1 1 (lowerMin g θ) * ε +
            (‖jacYTheta g θ (lowerMin g θ)‖ / 1) * δ + (1 * 1 / 1) * ε ^ 2 +
            (1 / 1) * δ * ε) := by
  let target : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y - target‖ ^ 2 / 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun y t ↦
    (y 0) ^ 2 + (y 1) ^ 2 / 2 - Real.cos (y 0) / 4 +
      ((y 0) ^ 2 / 2) * (t 0) - (y 0) * (t 0) - (y 1) * (t 1)
  let θ : EuclideanSpace ℝ (Fin 2) := 0
  let xtilde : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let qtilde : EuclideanSpace ℝ (Fin 2) := 0
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf_hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), HasGradientAt f (y - target) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (TauCeti.hasGradientAt_norm_sq_sub target y).hasFDerivAt.const_mul (2⁻¹ : ℝ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [f, div_eq_inv_mul])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hf_grad : ∀ y : EuclideanSpace ℝ (Fin 2), gradient f y = y - target :=
    fun y ↦ (hf_hgrad y).gradient
  have hf_upper : UpperGradLipschitz f 1 :=
    ⟨zero_le_one, fun y ↦ (hf_hgrad y).differentiableAt, fun y₁ y₂ ↦ by
      rw [hf_grad y₁, hf_grad y₂, one_mul]
      simp [sub_sub_sub_cancel_right]⟩
  have hgradY : ∀ t y : EuclideanSpace ℝ (Fin 2),
      gradY g t y = WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then 2 * y 0 + Real.sin (y 0) / 4 + y 0 * t 0 - t 0 else y 1 - t 1) := by
    intro t y
    have h0_sq := hasFDerivAt_coord_sq (0 : Fin 2) y
    have h1_sq := hasFDerivAt_coord_sq (1 : Fin 2) y
    have hcos := hasFDerivAt_cos_coord (0 : Fin 2) y
    have h0 := hasFDerivAt_coord (0 : Fin 2) y
    have h1 := hasFDerivAt_coord (1 : Fin 2) y
    have hfd := ((((h0_sq.fun_add (h1_sq.const_mul (2⁻¹ : ℝ))).fun_sub
      (hcos.const_mul (4⁻¹ : ℝ))).fun_add
      ((h0_sq.const_mul (2⁻¹ : ℝ)).mul_const (t 0))).fun_sub
      (h0.mul_const (t 0))).fun_sub (h1.mul_const (t 1))
    refine gradY_eq_of_hasFDerivAt
      (hfd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp only [g, div_eq_inv_mul])) fun v ↦ ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, proj_apply]
    ring
  have hhess : ∀ y : EuclideanSpace ℝ (Fin 2),
      hessYY g θ y = Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then 2 + Real.cos (y 0) / 4 else 1) := fun y ↦ by
    have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 + Real.sin (z 0) / 4)
        ((2 : ℝ) • p0 + (4⁻¹ : ℝ) • ((Real.cos (y 0)) • p0)) y := by
      simpa only [div_eq_inv_mul, mul_comm (4⁻¹ : ℝ)] using
        ((hasFDerivAt_coord (0 : Fin 2) y).const_mul 2).fun_add
          ((hasFDerivAt_sin_coord (0 : Fin 2) y).const_mul (4⁻¹ : ℝ))
    refine hessYY_eq_of_hasFDerivAt ?_
    have hgrad_sum : gradY g θ = fun z ↦
        (2 * z 0 + Real.sin (z 0) / 4) • EuclideanSpace.single 0 1 +
          (z 1) • EuclideanSpace.single 1 1 := by
      ext z i
      fin_cases i <;> simp [hgradY θ z, θ]
    rw [hgrad_sum]
    refine ((hc0.smul_const _).fun_add
      ((hasFDerivAt_coord (1 : Fin 2) y).smul_const _)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    ext i
    fin_cases i
    · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, add_apply, smul_apply, p0]
      ring
    · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, add_apply, smul_apply, p0]
  have hjac : ∀ y : EuclideanSpace ℝ (Fin 2),
      jacYTheta g θ y =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then y 0 - 1 else -1) := fun y ↦ by
    have hfd : HasFDerivAt (fun t ↦ gradY g t y)
        (p0.smulRight ((y 0 - 1) • EuclideanSpace.single 0 1) +
          p1.smulRight ((-1 : ℝ) • EuclideanSpace.single 1 1)) θ := by
      have hsum : (fun t ↦ gradY g t y) = fun t ↦
          ((2 * y 0 + Real.sin (y 0) / 4) • EuclideanSpace.single 0 1 +
            (y 1) • EuclideanSpace.single 1 1) +
          ((t 0) • ((y 0 - 1) • EuclideanSpace.single 0 1) +
            (t 1) • ((-1 : ℝ) • EuclideanSpace.single 1 1)) := by
        ext t i
        fin_cases i <;> simp [hgradY t y] <;> ring
      rw [hsum]
      exact ((hasFDerivAt_const _ θ).fun_add
        (((hasFDerivAt_coord (0 : Fin 2) θ).smul_const _).fun_add
          ((hasFDerivAt_coord (1 : Fin 2) θ).smul_const _))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [p0, p1])
    ext j k
    rw [jacYTheta_apply, hfd.fderiv]
    fin_cases j <;> fin_cases k <;> simp [p0, p1]
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ g y θ) := by
    have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff.of_le le_top
    have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff.of_le le_top
    have hcos : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0)) :=
      (Real.contDiff_cos.of_le le_top).comp h0
    simpa only [g, sq, show θ 0 = 0 from rfl, show θ 1 = 0 from rfl,
      mul_zero, add_zero, sub_zero] using
      ((h0.mul h0).add ((h1.mul h1).div_const 2)).sub (hcos.div_const 4)
  have hloew : ∀ y, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ hessYY g θ y ∧
      hessYY g θ y ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun y ↦ by
    rw [hhess y]
    exact loewner_diagonal_bounds
      (fun i ↦ by fin_cases i <;> simp; linarith [Real.neg_one_le_cos (y 0)])
      (fun i ↦ by fin_cases i <;> simp; linarith [Real.cos_le_one (y 0)])
  have hsc : LowerSmoothStrongConvex g θ 1 3 := ⟨zero_lt_one, by norm_num, hcd, hloew⟩
  have hjac_lip : LowerJacobianLipschitz g θ (1 / 4) 1 := by
    refine ⟨by norm_num, zero_le_one, fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · have hd : hessYY g θ y₁ - hessYY g θ y₂ =
          Matrix.diagonal (fun i : Fin 2 ↦
            if i = 0 then (Real.cos (y₁ 0) - Real.cos (y₂ 0)) / 4 else 0) := by
        rw [hhess y₁, hhess y₂]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
      rw [hd, Matrix.l2_opNorm_diagonal]
      have hcos_lip := LipschitzWith.dist_le_mul Real.lipschitzWith_cos (y₁ 0) (y₂ 0)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcos_lip
      have h0 : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 0
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i
      · change |(Real.cos (y₁ 0) - Real.cos (y₂ 0)) / 4| ≤ 1 / 4 * ‖y₁ - y₂‖
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · change ‖(0 : ℝ)‖ ≤ 1 / 4 * ‖y₁ - y₂‖
        rw [norm_zero]
        positivity
    · have hd : jacYTheta g θ y₁ - jacYTheta g θ y₂ =
          Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then y₁ 0 - y₂ 0 else 0) := by
        rw [hjac y₁, hjac y₂]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, Matrix.l2_opNorm_diagonal, one_mul]
      have h0 : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 0
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      fin_cases i
      · change |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖
        exact h0
      · change ‖(0 : ℝ)‖ ≤ ‖y₁ - y₂‖
        rw [norm_zero]
        exact norm_nonneg _
  have hmin : lowerMin g θ = 0 := by
    refine (hsc.eq_lowerMin_of_gradY_eq_zero ?_).symm
    ext i
    fin_cases i <;> simp [hgradY θ 0, θ]
  have heps_pos : 0 < ‖gradY g θ xtilde‖ / 1 := by
    rw [div_one, norm_pos_iff]
    intro h0
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) 1
    simp [hgradY θ xtilde, θ, xtilde] at h1
  have hdelta_pos : 0 < ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [qtilde, hf_grad xtilde, xtilde, target] at h1
  have herr_pos : 0 < ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ := by
    have hq0 : iftEstimate g θ xtilde qtilde = 0 := by simp [qtilde, iftEstimate_zero_right]
    rw [hq0, zero_sub, norm_neg, norm_pos_iff]
    intro hex
    have hD0 : (hessYY g θ 0)⁻¹.toEuclideanLin (gradient f 0) ≠ 0 := by
      intro hinv0
      have hgf0 := congr_arg (hessYY g θ 0).toEuclideanLin hinv0
      rw [hessYY_mulVec_inv_cancel (hsc.isUnit_hessYY 0), map_zero] at hgf0
      have h1 := congr_fun (congr_arg WithLp.ofLp hgf0) 1
      simp [hf_grad 0, target] at h1
    have hB0 : (jacYTheta g θ 0)ᵀ = -1 := by
      rw [hjac 0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have h_ex : exactHypergrad f g θ =
        -((jacYTheta g θ 0)ᵀ.toEuclideanLin ((hessYY g θ 0)⁻¹.toEuclideanLin (gradient f 0))) := by
      rw [exactHypergrad_eq_neg_jacYTheta_transpose_hessYY_inv, hmin]
    rw [h_ex, hB0, map_neg, LinearMap.neg_apply, neg_neg,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hex
    exact hD0 hex
  refine ⟨f, g, θ, xtilde, qtilde, hsc, hjac_lip, hf_upper, heps_pos, hdelta_pos, herr_pos,
    aposteriori_hypergrad_bound hsc hjac_lip hf_upper xtilde qtilde,
    fun ε δ hε hδ hx hq ↦ apriori_hypergrad_bound hsc hjac_lip hf_upper hε hδ hx hq⟩

end CounterexamplesAndWitness

end Papers.arxiv_2301_04764

end
