module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Analysis.Matrix.Rpow

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Geometric Mean on the Positive Semidefinite Cone

This module formalizes the real symmetric matrix geometric mean $A \# B$ on the positive
semidefinite cone and its Loewner-greatest block characterization under standard Lean axioms,
corresponding to the matrix geometric mean machinery of Harris and Parrilo (`arXiv:2309.10675v1`).

For positive definite matrices $A, B \succ 0$, the geometric mean is given by
$$A \# B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2},$$
and extends to all positive semidefinite matrices $A, B \succeq 0$ by right-hand continuity along
strictly positive identity shifts:
$$A \# B = \lim_{\varepsilon \downarrow 0} (A + \varepsilon I) \# (B + \varepsilon I).$$
Unlike direct algebraic definitions via generalized or ring inverses (which collapse to zero when
$A$ is singular), this continuous extension satisfies the Lawson–Lim extremal characterization over
all $A, B \succeq 0$: $A \# B$ is the Loewner-greatest real symmetric matrix $X$ such that the
$2 \times 2$ block matrix $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive semidefinite.

## Main declarations

- `Papers.arxiv_2309_10675.matrixGeomMean`, `Papers.arxiv_2309_10675.matrixGeomMean_def`:
  continuous extension of the matrix geometric mean to `Matrix n n ℝ` via
  `limUnder (𝓝[>] 0) (fun ε ↦ TauCeti.geometricMean (A + ε • 1) (B + ε • 1))`.
- `Papers.arxiv_2309_10675.tendsto_matrixGeomMean`,
  `Papers.arxiv_2309_10675.posSemidef_matrixGeomMean`,
  `Papers.arxiv_2309_10675.isSymm_matrixGeomMean`: convergence of the shifted positive-definite
  approximants as `ε → 0⁺`, positive semidefiniteness, and symmetry on `PosSemidef` inputs.
- `Papers.arxiv_2309_10675.fromBlocks_matrixGeomMean_posSemidef`,
  `Papers.arxiv_2309_10675.le_matrixGeomMean_of_fromBlocks_posSemidef`,
  `Papers.arxiv_2309_10675.matrixGeomMean_isGreatest_fromBlocks`: the Lawson–Lim block
  characterization showing `matrixGeomMean A B` is the Loewner-greatest symmetric matrix `X` with
  `(Matrix.fromBlocks A X X B).PosSemidef`.
- `Papers.arxiv_2309_10675.scalar_geomMean_isGreatest`: scalar $2 \times 2$ block
  characterization of $\sqrt{a b}$.
- `Papers.arxiv_2309_10675.matrixGeomMean_eq_tauCeti_of_posDef`,
  `Papers.arxiv_2309_10675.matrixGeomMean_eq_rpow_of_posDef`: agreement with
  `TauCeti.geometricMean A B` and $A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}$ for `A.PosDef`.
- `Papers.arxiv_2309_10675.matrixGeomMean_comm`,
  `Papers.arxiv_2309_10675.matrixGeomMean_zero_left`,
  `Papers.arxiv_2309_10675.matrixGeomMean_zero_right`,
  `Papers.arxiv_2309_10675.matrixGeomMean_self`,
  `Papers.arxiv_2309_10675.matrixGeomMean_smul`,
  `Papers.arxiv_2309_10675.matrixGeomMean_mono`,
  `Papers.arxiv_2309_10675.matrixGeomMean_conj`,
  `Papers.arxiv_2309_10675.matrixGeomMean_diag`,
  `Papers.arxiv_2309_10675.matrixGeomMean_fin_one`,
  `Papers.arxiv_2309_10675.exists_singular_matrixGeomMean_fin_two`: symmetry, boundary values,
  homogeneity, monotonicity, congruence equivariance, diagonal/scalar evaluations, and singular
  rank-deficient `Fin 2` witness.

## Source correspondence

`sections/matrix_positivity.tex`:
- Scalar geometric mean $2 \times 2$ block property (lines 43–45): `scalar_geomMean_isGreatest`.
- Block positivity condition `\label{eqn:geomeankeyfact}` (lines 46–49):
  `fromBlocks_matrixGeomMean_posSemidef`, `fromBlocks_neg_smul_matrixGeomMean_posSemidef`.
- Definition 13 (`\label{def:geomean}`, lines 50–58): `matrixGeomMean`, `matrixGeomMean_def`,
  `tendsto_matrixGeomMean`, `matrixGeomMean_eq_rpow_of_posDef`,
  `matrixGeomMean_eq_tauCeti_of_posDef`.
- Symmetry $A \# B = B \# A$ (line 59): `matrixGeomMean_comm`.
- Fact 1 (`\label{fact:key-geom-mean}`, lines 61–62): `le_matrixGeomMean_of_fromBlocks_posSemidef`,
  `matrixGeomMean_isGreatest_fromBlocks`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_10675

public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators MatrixOrder

/-! ### Definition of the Matrix Geometric Mean on the PSD Cone -/

/-- The matrix geometric mean $A \# B$ of real square matrices, defined via right-hand limit of
strictly positive identity perturbations:
$$\lim_{\varepsilon \downarrow 0} (A + \varepsilon I) \# (B + \varepsilon I).$$
For $A, B \succeq 0$, this limit always exists in `Matrix n n ℝ`, coincides with
$A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}$ whenever $A \succ 0$, and extends continuously to
singular positive semidefinite matrices. -/
def matrixGeomMean {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
    TauCeti.geometricMean (A + ε • (1 : Matrix n n ℝ)) (B + ε • (1 : Matrix n n ℝ))

/-- Definitional unfolding of `matrixGeomMean` as the right-hand limit along `ε → 0⁺`. -/
lemma matrixGeomMean_def {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    matrixGeomMean A B = limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
      TauCeti.geometricMean (A + ε • (1 : Matrix n n ℝ)) (B + ε • (1 : Matrix n n ℝ)) := by
  rfl

/-! ### Private Algebraic, Spectral, and Analytic Helpers -/

section Helpers

private lemma conjTranspose_real {m k : Type*} (M : Matrix m k ℝ) : Mᴴ = Mᵀ := by
  ext i j; simp

private lemma sumElim_dotProduct_fromBlocks_mulVec {m : Type*} [Fintype m]
    (A B C D : Matrix m m ℝ) (u v : m → ℝ) :
    Sum.elim u v ⬝ᵥ (fromBlocks A B C D *ᵥ Sum.elim u v) =
      u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (B *ᵥ v) + (v ⬝ᵥ (C *ᵥ u) + v ⬝ᵥ (D *ᵥ v)) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsum : ∀ x₁ x₂ y₁ y₂ : m → ℝ,
      Sum.elim x₁ x₂ ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by
    intro x₁ x₂ y₁ y₂
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsum, dotProduct_add, dotProduct_add]

private lemma tendsto_matrix_of_apply {α m k : Type*} {l : Filter α}
    {F : α → Matrix m k ℝ} {M : Matrix m k ℝ}
    (h : ∀ i j, Tendsto (fun a ↦ F a i j) l (𝓝 (M i j))) :
    Tendsto F l (𝓝 M) := by
  have hpi : Tendsto (fun a i j ↦ F a i j) l (𝓝 fun i j ↦ M i j) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    exact h i j
  have hcont : Continuous (fun f : m → k → ℝ ↦ Matrix.of f) := by fun_prop
  exact (hcont.tendsto _).comp hpi

private lemma posDef_add_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + ε • (1 : Matrix n n ℝ)).PosDef := by
  cases nonempty_fintype n
  exact PosDef.posSemidef_add hA ((Matrix.PosDef.one (n := n) (R := ℝ)).smul hε)

private lemma conjugate_le_conjugate_real {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (C : Matrix n n ℝ) (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

private lemma fromBlocks_upperLeft_posSemidef {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (fromBlocks A (0 : Matrix n n ℝ) 0 0).PosSemidef := by
  cases nonempty_fintype n
  have hherm : (fromBlocks A (0 : Matrix n n ℝ) 0 0).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, conjTranspose_zero]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext k; cases k <;> rfl
  rw [hz]
  simp only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec, zero_mulVec, dotProduct_zero,
    add_zero]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl)

private lemma posSemidef_lowerRight_of_fromBlocks {n : Type*} [Finite n]
    {A B C D : Matrix n n ℝ} (h : (fromBlocks A B C D).PosSemidef) : D.PosSemidef := by
  cases nonempty_fintype n
  have hherm : D.IsHermitian := by
    have h0 := h.isHermitian.eq
    rw [fromBlocks_conjTranspose] at h0
    exact congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ M.toBlocks₂₂) h0
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  have h0 := h.dotProduct_mulVec_nonneg (Sum.elim 0 v)
  simpa only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec, mulVec_zero, zero_dotProduct,
    dotProduct_zero, zero_add] using h0

private lemma posSemidef_upperLeft_of_fromBlocks {n : Type*} [Finite n]
    {A B C D : Matrix n n ℝ} (h : (fromBlocks A B C D).PosSemidef) : A.PosSemidef := by
  cases nonempty_fintype n
  have hherm : A.IsHermitian := by
    have h0 := h.isHermitian.eq
    rw [fromBlocks_conjTranspose] at h0
    exact congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ M.toBlocks₁₁) h0
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  have h0 := h.dotProduct_mulVec_nonneg (Sum.elim v 0)
  simpa only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec, mulVec_zero, zero_dotProduct,
    dotProduct_zero, add_zero] using h0

private lemma isHermitian_offDiag_of_fromBlocks {n : Type*} {A X B : Matrix n n ℝ}
    (h : (fromBlocks A X X B).PosSemidef) : X.IsHermitian := by
  have h0 := h.isHermitian.eq
  rw [fromBlocks_conjTranspose] at h0
  exact congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ M.toBlocks₁₂) h0

section FintypeDecidableHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every real Hermitian matrix `Y` is bounded above in the Loewner order by `(Y * Y) ^ (1 / 2)`. -/
private lemma isHermitian_le_rpow_half_mul_self {Y : Matrix n n ℝ} (hY : Y.IsHermitian) :
    Y ≤ (Y * Y) ^ ((1 : ℝ) / 2) := by
  set U : Matrix n n ℝ := (hY.eigenvectorUnitary : Matrix n n ℝ)
  have hU : U ∈ unitaryGroup n ℝ := hY.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hY.eigenvectorUnitary
  set d : n → ℝ := hY.eigenvalues
  have hspec : Y = U * diagonal d * Uᴴ := by
    have h0 := hY.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hYY : Y * Y = U * diagonal (fun i ↦ d i * d i) * Uᴴ := by
    calc Y * Y = (U * diagonal d * Uᴴ) * (U * diagonal d * Uᴴ) := by rw [hspec]
      _ = U * diagonal d * (Uᴴ * U) * diagonal d * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal d) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ d i * d i) * Uᴴ := by rw [diagonal_mul_diagonal]
  have hDsq : (diagonal (fun i ↦ d i * d i)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ mul_self_nonneg (d i)
  have hrpow : (Y * Y) ^ ((1 : ℝ) / 2) = U * diagonal (fun i ↦ |d i|) * Uᴴ := by
    rw [hYY, hDsq.rpow_unitary_conj hU]
    have hdiag := Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) (fun i ↦ mul_self_nonneg (d i)) ((1 : ℝ) / 2)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdiag
    have hfn : (fun i ↦ (d i * d i) ^ ((1 : ℝ) / 2)) = fun i ↦ |d i| := by
      funext i
      rw [← Real.sqrt_eq_rpow, ← sq, Real.sqrt_sq_eq_abs]
    rw [hdiag, hfn]
  have hdiff : (Y * Y) ^ ((1 : ℝ) / 2) - Y = U * diagonal (fun i ↦ |d i| - d i) * Uᴴ := by
    rw [hrpow, hspec, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  rw [Matrix.le_iff, hdiff]
  exact (PosSemidef.diagonal fun i ↦
    sub_nonneg.mpr (le_abs_self (d i))).mul_mul_conjTranspose_same U

private lemma geometricMean_mul_inv_mul_geometricMean {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    TauCeti.geometricMean A B * A⁻¹ * TauCeti.geometricMean A B = B := by
  have h1 := hA.inv.mul_mul_conjTranspose_geometricMean hB
  have hinv : Ring.inverse A⁻¹ = A := by
    rw [← Matrix.nonsing_inv_eq_ringInverse,
      Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)]
  rw [hinv, Matrix.isHermitian_geometricMean.eq] at h1
  exact h1

/-- Block positivity when `A` is positive definite and `B` is positive semidefinite. -/
private lemma fromBlocks_posSemidef_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (fromBlocks A (TauCeti.geometricMean A B) (TauCeti.geometricMean A B) B).PosSemidef := by
  set G := TauCeti.geometricMean A B
  have hG : Gᴴ = G := Matrix.isHermitian_geometricMean.eq
  have hAinv_herm : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian.eq
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set L : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 (A⁻¹ * G) 0 1
  have hLh : Lᴴ = fromBlocks 1 0 (G * A⁻¹) 1 := by
    simp only [L, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_mul, hG, hAinv_herm]
  have hcong : Lᴴ * fromBlocks A 0 0 0 * L = fromBlocks A G G B := by
    rw [hLh, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, add_zero]
    have hGA : G * A⁻¹ * A = G := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
    have hAG : A * (A⁻¹ * G) = G := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
    have hGAG : G * (A⁻¹ * G) = B := by
      rw [← Matrix.mul_assoc, geometricMean_mul_inv_mul_geometricMean hA hB]
    rw [hGA, hAG, hGAG]
  exact hcong ▸ (fromBlocks_upperLeft_posSemidef hA.posSemidef).conjTranspose_mul_mul_same L

/-- Maximality of `TauCeti.geometricMean A B` when `A` is positive definite. -/
private lemma le_geometricMean_of_posDef_of_fromBlocks_posSemidef {A B X : Matrix n n ℝ}
    (hA : A.PosDef) (hblk : (fromBlocks A X X B).PosSemidef) :
    X ≤ TauCeti.geometricMean A B := by
  have hX : X.IsHermitian := isHermitian_offDiag_of_fromBlocks hblk
  have hAinv_herm : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian.eq
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  set R : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 (-(A⁻¹ * X)) 0 1
  have hRh : Rᴴ = fromBlocks 1 0 (-(X * A⁻¹)) 1 := by
    simp only [R, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_mul, hX.eq, hAinv_herm]
  have hschur_blk : Rᴴ * fromBlocks A X X B * R = fromBlocks A 0 0 (B - X * A⁻¹ * X) := by
    rw [hRh, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero]
    have h1 : -(X * A⁻¹) * A + X = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one,
        neg_add_cancel]
    have h2 : A * -(A⁻¹ * X) + X = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul,
        neg_add_cancel]
    have h3 : -(X * A⁻¹) * X + B = B - X * A⁻¹ * X := by
      rw [Matrix.neg_mul, sub_eq_add_neg, add_comm]
    rw [h1, h2, h3, Matrix.zero_mul, zero_add]
  have hschur : X * A⁻¹ * X ≤ B := by
    rw [Matrix.le_iff]
    exact posSemidef_lowerRight_of_fromBlocks (hschur_blk ▸ hblk.conjTranspose_mul_mul_same R)
  set S : Matrix n n ℝ := A ^ (-(1 : ℝ) / 2)
  set Q : Matrix n n ℝ := A ^ ((1 : ℝ) / 2)
  have hS : S.PosDef := hA.rpow_posDef (-(1 : ℝ) / 2)
  have hQ : Q.PosDef := hA.rpow_posDef ((1 : ℝ) / 2)
  have hSS : S * S = A⁻¹ := by
    have h1 : S * S = A ^ (-1 : ℝ) := by
      simp only [S]
      rw [← CFC.rpow_add hA.isUnit]
      congr 1
      ring
    have h2 : A⁻¹ = A ^ (-1 : ℝ) := by
      calc A⁻¹ = (A ^ (1 : ℝ))⁻¹ := by rw [CFC.rpow_one A hA.posSemidef.nonneg]
        _ = A ^ (-1 : ℝ) := by
              rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A 1 hA.isStrictlyPositive]
    exact h1.trans h2.symm
  have hQS : Q * S = 1 := by
    simp only [Q, S]
    rw [← CFC.rpow_add hA.isUnit, show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  have hSQ : S * Q = 1 := by
    simp only [Q, S]
    rw [← CFC.rpow_add hA.isUnit, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  set Y : Matrix n n ℝ := S * X * S
  have hYh : Y.IsHermitian := by
    simpa only [Y, hS.isHermitian.eq] using isHermitian_conjTranspose_mul_mul S hX
  have hYY_eq : Y * Y = S * (X * A⁻¹ * X) * S := by
    calc Y * Y = S * X * (S * S) * X * S := by simp only [Y, Matrix.mul_assoc]
      _ = S * (X * A⁻¹ * X) * S := by rw [hSS]; simp only [Matrix.mul_assoc]
  have hYY_le : Y * Y ≤ S * B * S := by
    rw [hYY_eq]
    simpa only [hS.isHermitian.eq] using conjugate_le_conjugate_real S hschur
  have hYY_psd : (Y * Y).PosSemidef := by
    simpa only [hYh.eq, Matrix.mul_one] using
      (PosSemidef.one (n := n) (R := ℝ)).conjTranspose_mul_mul_same Y
  have hsqrt_le : Y ≤ (S * B * S) ^ ((1 : ℝ) / 2) :=
    (isHermitian_le_rpow_half_mul_self hYh).trans
      (hYY_psd.rpow_le_rpow_of_mem_Icc_zero_one ⟨by norm_num, by norm_num⟩ hYY_le)
  have hconj := conjugate_le_conjugate_real Q hsqrt_le
  rw [hQ.isHermitian.eq] at hconj
  have hQXQ : Q * Y * Q = X := by
    calc Q * (S * X * S) * Q = (Q * S) * X * (S * Q) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hQS, hSQ, Matrix.one_mul, Matrix.mul_one]
  have hQBQ : Q * (S * B * S) ^ ((1 : ℝ) / 2) * Q = TauCeti.geometricMean A B := by
    rw [← hA.weightedGeometricMean_half B, Matrix.weightedGeometricMean_def]
  rwa [hQXQ, hQBQ] at hconj

/-- Monotonicity of `ε ↦ TauCeti.geometricMean (A + ε • 1) (B + ε • 1)` on `(0, ∞)`. -/
private lemma geometricMean_add_smul_one_mono {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    TauCeti.geometricMean (A + ε₁ • (1 : Matrix n n ℝ)) (B + ε₁ • (1 : Matrix n n ℝ)) ≤
      TauCeti.geometricMean (A + ε₂ • (1 : Matrix n n ℝ)) (B + ε₂ • (1 : Matrix n n ℝ)) := by
  set G₁ := TauCeti.geometricMean (A + ε₁ • (1 : Matrix n n ℝ)) (B + ε₁ • (1 : Matrix n n ℝ))
  have hblk₁ := fromBlocks_posSemidef_of_posDef (posDef_add_smul_one hA hε₁)
    (posDef_add_smul_one hB hε₁).posSemidef
  have hshift_eq :
      fromBlocks (A + ε₂ • (1 : Matrix n n ℝ)) G₁ G₁ (B + ε₂ • (1 : Matrix n n ℝ)) =
        fromBlocks (A + ε₁ • (1 : Matrix n n ℝ)) G₁ G₁ (B + ε₁ • (1 : Matrix n n ℝ)) +
          (ε₂ - ε₁) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, fromBlocks_add]
    have hε : ∀ M : Matrix n n ℝ,
        M + ε₁ • (1 : Matrix n n ℝ) + (ε₂ - ε₁) • (1 : Matrix n n ℝ) =
          M + ε₂ • (1 : Matrix n n ℝ) := by
      intro M
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [hε A, hε B, add_zero]
  have hblk₂ :
      (fromBlocks (A + ε₂ • (1 : Matrix n n ℝ)) G₁ G₁
        (B + ε₂ • (1 : Matrix n n ℝ))).PosSemidef := by
    rw [hshift_eq]
    exact hblk₁.add ((PosSemidef.one (n := n ⊕ n) (R := ℝ)).smul (sub_nonneg.mpr h12))
  exact le_geometricMean_of_posDef_of_fromBlocks_posSemidef
    (posDef_add_smul_one hA (hε₁.trans_le h12)) hblk₂

/-- Symmetric polarization identity recovering `M i j` from three real quadratic forms. -/
private lemma isSymm_apply_eq_quadForm {M : Matrix n n ℝ} (hM : M.IsSymm) (i j : n) :
    M i j = ((Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
        (M *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) -
      Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ)) -
      Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ))) / 2 := by
  have hij : ∀ a b : n, Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℝ)) = M a b := by
    intro a b
    simp [mulVec_single, single_dotProduct]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hij, hij, hij, hij, hM.apply j i]
  ring

end FintypeDecidableHelpers

/-- Right-hand limit at `0` of any monotone-increasing non-negative real function on `(0, ∞)`. -/
private lemma tendsto_nhdsWithin_Ioi_of_monotoneOn {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ioi (0 : ℝ))) (hnonneg : ∀ x > 0, 0 ≤ f x) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (sInf (f '' Ioi (0 : ℝ)))) := by
  set L := sInf (f '' Ioi (0 : ℝ))
  have hbdd : BddBelow (f '' Ioi (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hnonneg x hx
  have hne : (f '' Ioi (0 : ℝ)).Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨y, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hδ)
  refine ⟨x₀, hx₀, fun x hx hdist ↦ ?_⟩
  have hx_pos : 0 < x := hx
  have hx_lt_x₀ : x < x₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
    exact hdist
  have hL_le : L ≤ f x := csInf_le hbdd ⟨x, hx_pos, rfl⟩
  have hfx_le : f x ≤ f x₀ := hf hx_pos hx₀ hx_lt_x₀.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL_le)]
  linarith

/-- Closedness of `PosSemidef` under limits along non-trivial filters in `Matrix m m ℝ`. -/
private lemma posSemidef_of_tendsto {α m : Type*} [Finite m] {l : Filter α} [NeBot l]
    {F : α → Matrix m m ℝ} {M : Matrix m m ℝ}
    (htend : Tendsto F l (𝓝 M)) (hpsd : ∀ᶠ a in l, (F a).PosSemidef) :
    M.PosSemidef := by
  cases nonempty_fintype m
  have hherm : M.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial]
    have hproj : ∀ p q : m, Continuous (fun N : Matrix m m ℝ ↦ N p q) := by
      intro p q; fun_prop
    have hji : Tendsto (fun a ↦ F a j i) l (𝓝 (M j i)) := (hproj j i).tendsto M |>.comp htend
    have hij : Tendsto (fun a ↦ F a i j) l (𝓝 (M i j)) := (hproj i j).tendsto M |>.comp htend
    refine tendsto_nhds_unique hji (hij.congr' ?_)
    filter_upwards [hpsd] with a ha
    exact ha.isHermitian.isSymm.apply j i
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial]
  have hcont : Continuous (fun N : Matrix m m ℝ ↦ v ⬝ᵥ N *ᵥ v) := by fun_prop
  refine ge_of_tendsto ((hcont.tendsto M).comp htend) ?_
  filter_upwards [hpsd] with a ha
  exact ha.dotProduct_mulVec_nonneg v

private lemma tendsto_fromBlocks {α m : Type*} {l : Filter α}
    {F₁₁ F₁₂ F₂₁ F₂₂ : α → Matrix m m ℝ} {M₁₁ M₁₂ M₂₁ M₂₂ : Matrix m m ℝ}
    (h11 : Tendsto F₁₁ l (𝓝 M₁₁)) (h12 : Tendsto F₁₂ l (𝓝 M₁₂))
    (h21 : Tendsto F₂₁ l (𝓝 M₂₁)) (h22 : Tendsto F₂₂ l (𝓝 M₂₂)) :
    Tendsto (fun a ↦ fromBlocks (F₁₁ a) (F₁₂ a) (F₂₁ a) (F₂₂ a)) l
      (𝓝 (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)) := by
  refine tendsto_matrix_of_apply fun i j ↦ ?_
  have hentry : ∀ {G : α → Matrix m m ℝ} {N : Matrix m m ℝ},
      Tendsto G l (𝓝 N) → ∀ p q : m, Tendsto (fun a ↦ G a p q) l (𝓝 (N p q)) := by
    intro G N hG p q
    have hproj : Continuous (fun K : Matrix m m ℝ ↦ K p q) := by fun_prop
    exact (hproj.tendsto N).comp hG
  cases i <;> cases j <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  · exact hentry h11 _ _
  · exact hentry h12 _ _
  · exact hentry h21 _ _
  · exact hentry h22 _ _

end Helpers

/-! ### Convergence, Positivity, and Symmetry on the PSD Cone -/

section ConvergenceAndPositivity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For positive semidefinite matrices `A` and `B`, the strictly positive approximants
`(A + ε • 1) # (B + ε • 1)` converge entrywise as `ε → 0⁺` to `matrixGeomMean A B`. -/
theorem tendsto_matrixGeomMean {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ ↦
      TauCeti.geometricMean (A + ε • (1 : Matrix n n ℝ)) (B + ε • (1 : Matrix n n ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (matrixGeomMean A B)) := by
  set G : ℝ → Matrix n n ℝ := fun ε ↦
    TauCeti.geometricMean (A + ε • (1 : Matrix n n ℝ)) (B + ε • (1 : Matrix n n ℝ))
  have hquad : ∀ v : n → ℝ, ∃ c : ℝ,
      Tendsto (fun ε : ℝ ↦ v ⬝ᵥ (G ε *ᵥ v)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    intro v
    refine ⟨_, tendsto_nhdsWithin_Ioi_of_monotoneOn (fun ε₁ hε₁ ε₂ _ h12 ↦ ?_) (fun ε hε ↦ ?_)⟩
    · have hle := geometricMean_add_smul_one_mono hA hB hε₁ h12
      have h0 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
      simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at h0
      exact h0
    · have hpsd : (G ε).PosSemidef :=
        nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  have hentry : ∀ i j : n, ∃ c : ℝ, Tendsto (fun ε : ℝ ↦ G ε i j) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    intro i j
    obtain ⟨c_ij, h_ij⟩ := hquad (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    obtain ⟨c_i, h_i⟩ := hquad (Pi.single i (1 : ℝ))
    obtain ⟨c_j, h_j⟩ := hquad (Pi.single j (1 : ℝ))
    refine ⟨(c_ij - c_i - c_j) / 2, ?_⟩
    have hlin : Tendsto (fun ε : ℝ ↦
        ((Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
            (G ε *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) -
          Pi.single i (1 : ℝ) ⬝ᵥ (G ε *ᵥ Pi.single i (1 : ℝ)) -
          Pi.single j (1 : ℝ) ⬝ᵥ (G ε *ᵥ Pi.single j (1 : ℝ))) / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((c_ij - c_i - c_j) / 2)) :=
      ((h_ij.sub h_i).sub h_j).div_const 2
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact (isSymm_apply_eq_quadForm Matrix.isHermitian_geometricMean.isSymm i j).symm
  choose L hL using fun i j ↦ hentry i j
  have htendL : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.of L)) :=
    tendsto_matrix_of_apply fun i j ↦ hL i j
  have hlim : matrixGeomMean A B = Matrix.of L := htendL.limUnder_eq
  rwa [hlim]

/-- The matrix geometric mean of positive semidefinite real matrices is positive semidefinite. -/
theorem posSemidef_matrixGeomMean {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (matrixGeomMean A B).PosSemidef := by
  refine posSemidef_of_tendsto (tendsto_matrixGeomMean hA hB) ?_
  exact Eventually.of_forall fun _ ↦
    nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)

/-- The matrix geometric mean of positive semidefinite real matrices is Hermitian. -/
theorem isHermitian_matrixGeomMean {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (matrixGeomMean A B).IsHermitian :=
  (posSemidef_matrixGeomMean hA hB).isHermitian

/-- The matrix geometric mean of positive semidefinite real matrices is symmetric. -/
theorem isSymm_matrixGeomMean {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (matrixGeomMean A B).IsSymm :=
  (isHermitian_matrixGeomMean hA hB).isSymm

/-- For positive semidefinite `A` and `B`, the $2 \times 2$ block matrix
$\begin{pmatrix} A & A \# B \\ A \# B & B \end{pmatrix}$ is positive semidefinite. -/
theorem fromBlocks_matrixGeomMean_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A (matrixGeomMean A B) (matrixGeomMean A B) B).PosSemidef := by
  have hshift : ∀ M : Matrix n n ℝ,
      Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    intro M
    have hcont : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix n n ℝ)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hblk_tend := tendsto_fromBlocks (hshift A) (tendsto_matrixGeomMean hA hB)
    (tendsto_matrixGeomMean hA hB) (hshift B)
  refine posSemidef_of_tendsto hblk_tend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact fromBlocks_posSemidef_of_posDef (posDef_add_smul_one hA hε)
    (posDef_add_smul_one hB hε).posSemidef

end ConvergenceAndPositivity

/-! ### Lawson–Lim Block Characterization and Scalar Benchmark -/

section BlockCharacterization

/-- Negating the off-diagonal blocks of $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ preserves
positive semidefiniteness via block signature conjugation. -/
private lemma fromBlocks_neg_posSemidef_iff {n : Type*} [Finite n] {A B X : Matrix n n ℝ} :
    (fromBlocks A (-X) (-X) B).PosSemidef ↔ (fromBlocks A X X B).PosSemidef := by
  classical
  cases nonempty_fintype n
  set S : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 (-1)
  have hSh : Sᴴ = S := by
    simp only [S, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_neg]
  have hconj : ∀ Y : Matrix n n ℝ,
      Sᴴ * fromBlocks A Y Y B * S = fromBlocks A (-Y) (-Y) B := by
    intro Y
    rw [hSh, fromBlocks_multiply, fromBlocks_multiply]
    simp
  constructor
  · intro h
    have h0 := h.conjTranspose_mul_mul_same S
    rwa [hconj (-X), neg_neg] at h0
  · intro h
    have h0 := h.conjTranspose_mul_mul_same S
    rwa [hconj X] at h0

/-- If $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive semidefinite, then `A` is
positive semidefinite. -/
private lemma posSemidef_left_of_fromBlocks_posSemidef {n : Type*} [Finite n]
    {A B X : Matrix n n ℝ} (h : (fromBlocks A X X B).PosSemidef) : A.PosSemidef :=
  posSemidef_upperLeft_of_fromBlocks h

/-- If $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive semidefinite, then `B` is
positive semidefinite. -/
private lemma posSemidef_right_of_fromBlocks_posSemidef {n : Type*} [Finite n]
    {A B X : Matrix n n ℝ} (h : (fromBlocks A X X B).PosSemidef) : B.PosSemidef :=
  posSemidef_lowerRight_of_fromBlocks h

/-- If $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive semidefinite, then `X` is
symmetric. -/
private lemma isSymm_of_fromBlocks_posSemidef {n : Type*} {A B X : Matrix n n ℝ}
    (h : (fromBlocks A X X B).PosSemidef) : X.IsSymm :=
  (isHermitian_offDiag_of_fromBlocks h).isSymm

section BlockCharacterizationFintype

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For positive semidefinite `A` and `B`, the negated off-diagonal block matrix
$\begin{pmatrix} A & -(A \# B) \\ -(A \# B) & B \end{pmatrix}$ is positive semidefinite. -/
theorem fromBlocks_neg_matrixGeomMean_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A (-matrixGeomMean A B) (-matrixGeomMean A B) B).PosSemidef :=
  fromBlocks_neg_posSemidef_iff.mpr (fromBlocks_matrixGeomMean_posSemidef hA hB)

/-- **Lawson–Lim block upper bound**: any real matrix `X` such that
$\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive semidefinite satisfies
`X ≤ matrixGeomMean A B` in the Loewner order. -/
theorem le_matrixGeomMean_of_fromBlocks_posSemidef {A B X : Matrix n n ℝ}
    (hblk : (fromBlocks A X X B).PosSemidef) :
    X ≤ matrixGeomMean A B := by
  have hA : A.PosSemidef := posSemidef_left_of_fromBlocks_posSemidef hblk
  have hB : B.PosSemidef := posSemidef_right_of_fromBlocks_posSemidef hblk
  rw [Matrix.le_iff]
  have htend : Tendsto (fun ε : ℝ ↦
      TauCeti.geometricMean (A + ε • (1 : Matrix n n ℝ)) (B + ε • (1 : Matrix n n ℝ)) - X)
      (𝓝[>] (0 : ℝ)) (𝓝 (matrixGeomMean A B - X)) :=
    (tendsto_matrixGeomMean hA hB).sub tendsto_const_nhds
  refine posSemidef_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← Matrix.le_iff]
  have hblk_ε : (fromBlocks (A + ε • (1 : Matrix n n ℝ)) X X
      (B + ε • (1 : Matrix n n ℝ))).PosSemidef := by
    have heq : fromBlocks (A + ε • (1 : Matrix n n ℝ)) X X (B + ε • (1 : Matrix n n ℝ)) =
        fromBlocks A X X B + ε • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
      rw [← fromBlocks_one, fromBlocks_smul, smul_zero, fromBlocks_add]
      simp only [add_zero]
    rw [heq]
    exact hblk.add ((PosSemidef.one (n := n ⊕ n) (R := ℝ)).smul hε.le)
  exact le_geometricMean_of_posDef_of_fromBlocks_posSemidef (posDef_add_smul_one hA hε) hblk_ε

/-- **Lawson–Lim extremal characterization of the matrix geometric mean**: for positive
semidefinite real matrices `A` and `B`, `matrixGeomMean A B` is the Loewner-greatest symmetric
matrix `X` such that $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive semidefinite. -/
theorem matrixGeomMean_isGreatest_fromBlocks {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsGreatest {X : Matrix n n ℝ | X.IsSymm ∧ (fromBlocks A X X B).PosSemidef}
      (matrixGeomMean A B) :=
  ⟨⟨isSymm_matrixGeomMean hA hB, fromBlocks_matrixGeomMean_posSemidef hA hB⟩,
    fun _ hX ↦ le_matrixGeomMean_of_fromBlocks_posSemidef hX.2⟩

/-- Positive-semidefinite variant of the Lawson–Lim extremal characterization: for positive
semidefinite real matrices `A` and `B`, `matrixGeomMean A B` is the Loewner-greatest positive
semidefinite matrix `X` such that $\begin{pmatrix} A & X \\ X & B \end{pmatrix}$ is positive
semidefinite. -/
theorem matrixGeomMean_isGreatest_posSemidef_fromBlocks {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsGreatest {X : Matrix n n ℝ | X.PosSemidef ∧ (fromBlocks A X X B).PosSemidef}
      (matrixGeomMean A B) :=
  ⟨⟨posSemidef_matrixGeomMean hA hB, fromBlocks_matrixGeomMean_posSemidef hA hB⟩,
    fun _ hX ↦ le_matrixGeomMean_of_fromBlocks_posSemidef hX.2⟩

end BlockCharacterizationFintype

/-- **Scalar $2 \times 2$ block characterization of the geometric mean**: for non-negative real
numbers `a` and `b`, `Real.sqrt (a * b)` is the largest non-negative real number `x` such that
$\begin{pmatrix} a & x \\ x & b \end{pmatrix}$ is positive semidefinite. -/
theorem scalar_geomMean_isGreatest {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ (Matrix.of ![![a, x], ![x, b]]).PosSemidef}
      (Real.sqrt (a * b)) := by
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩, fun x hx ↦ ?_⟩
  · have hherm : (Matrix.of ![![a, Real.sqrt (a * b)], ![Real.sqrt (a * b), b]]).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, of_apply,
      cons_val_zero, cons_val_one]
    have hsq : v 0 * (a * v 0 + Real.sqrt (a * b) * v 1) +
        v 1 * (Real.sqrt (a * b) * v 0 + b * v 1) =
        (Real.sqrt a * v 0 + Real.sqrt b * v 1) ^ 2 := by
      rw [Real.sqrt_mul ha]
      ring_nf
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
      ring
    rw [hsq]
    exact sq_nonneg _
  · have hdet : 0 ≤ (Matrix.of ![![a, x], ![x, b]]).det := hx.2.det_nonneg
    rw [det_fin_two_of] at hdet
    have hx2 : x ^ 2 ≤ a * b := by linarith
    calc x ≤ |x| := le_abs_self x
      _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hx2

end BlockCharacterization

/-! ### Positive-Definite Formula, Symmetry, Homogeneity, and Diagonal Evaluation -/

section AlgebraicAndOrderAPI

/-- Any matrix `X` making $\begin{pmatrix} 0 & X \\ X & B \end{pmatrix}$ positive semidefinite
must vanish identically. -/
private lemma eq_zero_of_fromBlocks_zero_left_posSemidef {n : Type*} [Finite n]
    {B X : Matrix n n ℝ} (hblk : (fromBlocks 0 X X B).PosSemidef) : X = 0 := by
  classical
  cases nonempty_fintype n
  have hX : X.IsSymm := isSymm_of_fromBlocks_posSemidef hblk
  ext i j
  change X i j = 0
  by_contra hij
  set t : ℝ := -(B j j + 1) / (2 * X i j)
  have h0 := hblk.dotProduct_mulVec_nonneg (Sum.elim (Pi.single i t) (Pi.single j (1 : ℝ)))
  simp only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec, zero_mulVec, dotProduct_zero,
    zero_add] at h0
  have h1 : Pi.single i t ⬝ᵥ (X *ᵥ Pi.single j (1 : ℝ)) = t * X i j := by
    simp [mulVec_single, single_dotProduct]
  have h2 : Pi.single j (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single i t) = t * X i j := by
    simp [mulVec_single, single_dotProduct, hX.apply j i, mul_comm]
  have h3 : Pi.single j (1 : ℝ) ⬝ᵥ (B *ᵥ Pi.single j (1 : ℝ)) = B j j := by
    simp [mulVec_single, single_dotProduct]
  rw [h1, h2, h3] at h0
  have hcalc : t * X i j + (t * X i j + B j j) = -1 := by
    simp only [t]
    field_simp [hij]
    ring
  linarith

/-- Non-negative scalar block scaling for any block positive semidefinite matrix. -/
private lemma fromBlocks_smul_posSemidef {n : Type*} [Finite n] {A B X : Matrix n n ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hblk : (fromBlocks A X X B).PosSemidef) :
    (fromBlocks (a • A) (Real.sqrt (a * b) • X) (Real.sqrt (a * b) • X) (b • B)).PosSemidef := by
  classical
  cases nonempty_fintype n
  set D : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks (Real.sqrt a • 1) 0 0 (Real.sqrt b • 1)
  have hDh : Dᴴ = D := by
    simp only [D, fromBlocks_conjTranspose, conjTranspose_smul, star_trivial, conjTranspose_one,
      conjTranspose_zero]
  have hcong : Dᴴ * fromBlocks A X X B * D =
      fromBlocks (a • A) (Real.sqrt (a * b) • X) (Real.sqrt (a * b) • X) (b • B) := by
    rw [hDh, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, mul_comm (Real.sqrt b) (Real.sqrt a),
      ← Real.sqrt_mul ha]
  exact hcong ▸ hblk.conjTranspose_mul_mul_same D

section AlgebraicAndOrderFintype

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `A` is positive definite and `B` is positive semidefinite, the continuous extension
`matrixGeomMean A B` agrees with `TauCeti.geometricMean A B`. -/
theorem matrixGeomMean_eq_tauCeti_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    matrixGeomMean A B = TauCeti.geometricMean A B :=
  le_antisymm
    (le_geometricMean_of_posDef_of_fromBlocks_posSemidef hA
      (fromBlocks_matrixGeomMean_posSemidef hA.posSemidef hB))
    (le_matrixGeomMean_of_fromBlocks_posSemidef (fromBlocks_posSemidef_of_posDef hA hB))

/-- When `A` is positive definite and `B` is positive semidefinite, `matrixGeomMean A B` agrees
with `Matrix.weightedGeometricMean (1 / 2) A B`. -/
theorem matrixGeomMean_eq_weightedGeometricMean_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    matrixGeomMean A B = Matrix.weightedGeometricMean (1 / 2) A B := by
  rw [matrixGeomMean_eq_tauCeti_of_posDef hA hB, hA.weightedGeometricMean_half B]

/-- Explicit real-power formula for positive definite matrices:
$$A \# B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}.$$ -/
theorem matrixGeomMean_eq_rpow_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    matrixGeomMean A B =
      A ^ ((1 : ℝ) / 2) * (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) *
        A ^ ((1 : ℝ) / 2) := by
  rw [matrixGeomMean_eq_weightedGeometricMean_of_posDef hA hB.posSemidef,
    Matrix.weightedGeometricMean_def]

/-- The matrix geometric mean of two positive definite real matrices is positive definite. -/
theorem posDef_matrixGeomMean {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (matrixGeomMean A B).PosDef := by
  rw [matrixGeomMean_eq_weightedGeometricMean_of_posDef hA hB.posSemidef]
  exact hA.weightedGeometricMean_posDef hB (1 / 2)

/-- **Symmetry of the matrix geometric mean** on the entire positive semidefinite cone:
`matrixGeomMean A B = matrixGeomMean B A`. -/
theorem matrixGeomMean_comm {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matrixGeomMean A B = matrixGeomMean B A := by
  have hswap : ∀ {M₁ M₂ X : Matrix n n ℝ},
      (fromBlocks M₁ X X M₂).PosSemidef → (fromBlocks M₂ X X M₁).PosSemidef := by
    intro M₁ M₂ X h
    set J : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 1 1 0
    have hJh : Jᴴ = J := by
      simp only [J, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]
    have hJ : Jᴴ * fromBlocks M₁ X X M₂ * J = fromBlocks M₂ X X M₁ := by
      rw [hJh, fromBlocks_multiply, fromBlocks_multiply]
      simp
    exact hJ ▸ h.conjTranspose_mul_mul_same J
  exact le_antisymm
    (le_matrixGeomMean_of_fromBlocks_posSemidef
      (hswap (fromBlocks_matrixGeomMean_posSemidef hA hB)))
    (le_matrixGeomMean_of_fromBlocks_posSemidef
      (hswap (fromBlocks_matrixGeomMean_posSemidef hB hA)))

/-- Left absorption by zero: `matrixGeomMean 0 B = 0` for positive semidefinite `B`. -/
theorem matrixGeomMean_zero_left {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    matrixGeomMean 0 B = 0 :=
  eq_zero_of_fromBlocks_zero_left_posSemidef
    (fromBlocks_matrixGeomMean_posSemidef PosSemidef.zero hB)

/-- Right absorption by zero: `matrixGeomMean A 0 = 0` for positive semidefinite `A`. -/
theorem matrixGeomMean_zero_right {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    matrixGeomMean A 0 = 0 := by
  rw [matrixGeomMean_comm hA PosSemidef.zero, matrixGeomMean_zero_left hA]

/-- Zero-zero evaluation of `matrixGeomMean`. -/
@[simp, grind =]
theorem matrixGeomMean_zero_zero :
    matrixGeomMean (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) = 0 :=
  matrixGeomMean_zero_left PosSemidef.zero

/-- **Operator arithmetic–geometric mean inequality** on the positive semidefinite cone:
`matrixGeomMean A B ≤ (1 / 2) • (A + B)`. -/
theorem matrixGeomMean_le_arithMean {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matrixGeomMean A B ≤ (1 / 2 : ℝ) • (A + B) := by
  set G := matrixGeomMean A B
  have hblk := fromBlocks_matrixGeomMean_posSemidef hA hB
  rw [Matrix.le_iff]
  have hherm : ((1 / 2 : ℝ) • (A + B) - G).IsHermitian :=
    ((hA.isHermitian.add hB.isHermitian).smul (IsSelfAdjoint.all (1 / 2 : ℝ))).sub
      (isHermitian_matrixGeomMean hA hB)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  have h0 := hblk.dotProduct_mulVec_nonneg (Sum.elim v (-v))
  simp only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec, mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg] at h0
  have hexp : v ⬝ᵥ (((1 / 2 : ℝ) • (A + B) - G) *ᵥ v) =
      (v ⬝ᵥ (A *ᵥ v) + -(v ⬝ᵥ (G *ᵥ v)) + (-(v ⬝ᵥ (G *ᵥ v)) + v ⬝ᵥ (B *ᵥ v))) / 2 := by
    simp only [sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_add, smul_eq_mul]
    ring
  simp only [star_trivial]
  linarith

/-- Idempotence of the matrix geometric mean on positive semidefinite matrices:
`matrixGeomMean A A = A`. -/
theorem matrixGeomMean_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    matrixGeomMean A A = A := by
  have hle : matrixGeomMean A A ≤ A := by
    simpa [← two_smul ℝ A, smul_smul] using matrixGeomMean_le_arithMean hA hA
  have hblkA : (fromBlocks A A A A).PosSemidef := by
    have hherm : (fromBlocks A A A A).IsHermitian := by
      rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext k; cases k <;> rfl
    rw [hz]
    simp only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec]
    have hsum : (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inr)) +
        ((z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inr))) =
        (z ∘ Sum.inl + z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl + z ∘ Sum.inr)) := by
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    rw [hsum]
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg _
  exact le_antisymm hle (le_matrixGeomMean_of_fromBlocks_posSemidef hblkA)

/-- Identity evaluation of `matrixGeomMean`. -/
@[simp, grind =]
theorem matrixGeomMean_one_one :
    matrixGeomMean (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) = 1 :=
  matrixGeomMean_self PosSemidef.one

/-- **Joint Loewner monotonicity** of `matrixGeomMean` on the positive semidefinite cone:
if `0 ≤ A₁ ≤ A₂` and `0 ≤ B₁ ≤ B₂`, then `matrixGeomMean A₁ B₁ ≤ matrixGeomMean A₂ B₂`. -/
theorem matrixGeomMean_mono {A₁ A₂ B₁ B₂ : Matrix n n ℝ}
    (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    matrixGeomMean A₁ B₁ ≤ matrixGeomMean A₂ B₂ := by
  set G₁ := matrixGeomMean A₁ B₁
  have hblk₁ := fromBlocks_matrixGeomMean_posSemidef hA₁ hB₁
  have hdiff : (fromBlocks (A₂ - A₁) (0 : Matrix n n ℝ) 0 (B₂ - B₁)).PosSemidef := by
    have hA_diff := Matrix.le_iff.mp hA
    have hB_diff := Matrix.le_iff.mp hB
    have hherm : (fromBlocks (A₂ - A₁) (0 : Matrix n n ℝ) 0 (B₂ - B₁)).IsHermitian := by
      rw [IsHermitian, fromBlocks_conjTranspose, hA_diff.isHermitian.eq, hB_diff.isHermitian.eq,
        conjTranspose_zero]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext k; cases k <;> rfl
    rw [hz]
    simp only [star_trivial, sumElim_dotProduct_fromBlocks_mulVec, zero_mulVec, dotProduct_zero,
      add_zero, zero_add]
    exact add_nonneg
      (by simpa only [star_trivial] using hA_diff.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hB_diff.dotProduct_mulVec_nonneg _)
  have hsum : fromBlocks A₂ G₁ G₁ B₂ =
      fromBlocks A₁ G₁ G₁ B₁ + fromBlocks (A₂ - A₁) 0 0 (B₂ - B₁) := by
    rw [fromBlocks_add, add_sub_cancel, add_zero, add_sub_cancel]
  exact le_matrixGeomMean_of_fromBlocks_posSemidef (hsum ▸ hblk₁.add hdiff)

/-- **Scaling homogeneity** of `matrixGeomMean` on the positive semidefinite cone:
`matrixGeomMean (a • A) (b • B) = √(a * b) • matrixGeomMean A B` for `a, b ≥ 0`. -/
theorem matrixGeomMean_smul {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    matrixGeomMean (a • A) (b • B) = Real.sqrt (a * b) • matrixGeomMean A B := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [matrixGeomMean_zero_left (hB.smul hb)]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [matrixGeomMean_zero_right (hA.smul ha)]
  have h1 : Real.sqrt (a * b) • matrixGeomMean A B ≤ matrixGeomMean (a • A) (b • B) :=
    le_matrixGeomMean_of_fromBlocks_posSemidef
      (fromBlocks_smul_posSemidef ha hb (fromBlocks_matrixGeomMean_posSemidef hA hB))
  have h2_blk := fromBlocks_smul_posSemidef (inv_nonneg.mpr ha) (inv_nonneg.mpr hb)
    (fromBlocks_matrixGeomMean_posSemidef (hA.smul ha) (hB.smul hb))
  rw [inv_smul_smul₀ ha_pos.ne', inv_smul_smul₀ hb_pos.ne', ← mul_inv, Real.sqrt_inv] at h2_blk
  have h2 := le_matrixGeomMean_of_fromBlocks_posSemidef h2_blk
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
  have h2' : matrixGeomMean (a • A) (b • B) ≤ Real.sqrt (a * b) • matrixGeomMean A B := by
    rw [Matrix.le_iff] at h2 ⊢
    have hscaled := h2.smul hsqrt_pos.le
    rwa [smul_sub, smul_inv_smul₀ hsqrt_pos.ne'] at hscaled
  exact le_antisymm h2' h1

/-- Weighted $2 \times 2$ block positivity for `matrixGeomMean A B` with non-negative scalar
weights `a, b ≥ 0`. -/
theorem fromBlocks_smul_matrixGeomMean_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fromBlocks (a • A) (Real.sqrt (a * b) • matrixGeomMean A B)
      (Real.sqrt (a * b) • matrixGeomMean A B) (b • B)).PosSemidef :=
  fromBlocks_smul_posSemidef ha hb (fromBlocks_matrixGeomMean_posSemidef hA hB)

/-- Weighted $2 \times 2$ block positivity with negated off-diagonal blocks
`-√(a * b) • matrixGeomMean A B`, directly matching the tridiagonal Gram block in Bernstein
matrix positivity certificates. -/
theorem fromBlocks_neg_smul_matrixGeomMean_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fromBlocks (a • A) (-(Real.sqrt (a * b) • matrixGeomMean A B))
      (-(Real.sqrt (a * b) • matrixGeomMean A B)) (b • B)).PosSemidef :=
  fromBlocks_neg_posSemidef_iff.mpr (fromBlocks_smul_matrixGeomMean_posSemidef hA hB ha hb)

/-- **Congruence equivariance** of `matrixGeomMean` under any invertible real matrix `C`:
`matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) = C * matrixGeomMean A B * Cᵀ`. -/
theorem matrixGeomMean_conj {A B C : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : IsUnit C) :
    matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) = C * matrixGeomMean A B * Cᵀ := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hblk_conj : ∀ {M₁ M₂ X Y : Matrix n n ℝ},
      (fromBlocks M₁ X X M₂).PosSemidef →
      (fromBlocks (Y * M₁ * Yᵀ) (Y * X * Yᵀ) (Y * X * Yᵀ) (Y * M₂ * Yᵀ)).PosSemidef := by
    intro M₁ M₂ X Y h
    set K : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks Yᵀ 0 0 Yᵀ
    have hKh : Kᴴ = fromBlocks Y 0 0 Y := by
      simp only [K, fromBlocks_conjTranspose, conjTranspose_zero]
      rw [conjTranspose_real, transpose_transpose]
    have hK : Kᴴ * fromBlocks M₁ X X M₂ * K =
        fromBlocks (Y * M₁ * Yᵀ) (Y * X * Yᵀ) (Y * X * Yᵀ) (Y * M₂ * Yᵀ) := by
      rw [hKh, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    exact hK ▸ h.conjTranspose_mul_mul_same K
  have hle₁ : C * matrixGeomMean A B * Cᵀ ≤ matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) :=
    le_matrixGeomMean_of_fromBlocks_posSemidef
      (hblk_conj (fromBlocks_matrixGeomMean_posSemidef hA hB))
  have hCA : (C * A * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_real] using hA.mul_mul_conjTranspose_same C
  have hCB : (C * B * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_real] using hB.mul_mul_conjTranspose_same C
  have hblk₂ := hblk_conj (Y := C⁻¹) (fromBlocks_matrixGeomMean_posSemidef hCA hCB)
  have hcancel : ∀ M : Matrix n n ℝ, C⁻¹ * (C * M * Cᵀ) * (C⁻¹)ᵀ = M := by
    intro M
    have hCt_inv : Cᵀ * (C⁻¹)ᵀ = 1 := by
      rw [← transpose_mul, Matrix.nonsing_inv_mul C hCdet, transpose_one]
    calc C⁻¹ * (C * M * Cᵀ) * (C⁻¹)ᵀ
        = (C⁻¹ * C) * M * (Cᵀ * (C⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [Matrix.nonsing_inv_mul C hCdet, hCt_inv, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel A, hcancel B] at hblk₂
  have hle₂ := le_matrixGeomMean_of_fromBlocks_posSemidef hblk₂
  have hle₂' : matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) ≤ C * matrixGeomMean A B * Cᵀ := by
    have hc := conjugate_le_conjugate_real C hle₂
    rw [conjTranspose_real] at hc
    have hcancel' : C * (C⁻¹ * matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) * (C⁻¹)ᵀ) * Cᵀ =
        matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) := by
      have hCt_inv' : (C⁻¹)ᵀ * Cᵀ = 1 := by
        rw [← transpose_mul, Matrix.mul_nonsing_inv C hCdet, transpose_one]
      calc C * (C⁻¹ * matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) * (C⁻¹)ᵀ) * Cᵀ
          = (C * C⁻¹) * matrixGeomMean (C * A * Cᵀ) (C * B * Cᵀ) * ((C⁻¹)ᵀ * Cᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv C hCdet, hCt_inv', Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel'] at hc
  exact le_antisymm hle₂' hle₁

/-- **Diagonal evaluation**: on non-negative diagonal matrices, `matrixGeomMean` acts entrywise
as the scalar geometric mean `i ↦ √(a i * b i)`. -/
theorem matrixGeomMean_diag {a b : n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    matrixGeomMean (diagonal a) (diagonal b) =
      diagonal (fun i ↦ Real.sqrt (a i * b i)) := by
  have hA : (diagonal a).PosSemidef := PosSemidef.diagonal ha
  have hB : (diagonal b).PosSemidef := PosSemidef.diagonal hb
  have hpos_diag : ∀ {α β : n → ℝ}, (∀ i, 0 < α i) → (∀ i, 0 ≤ β i) →
      TauCeti.geometricMean (diagonal α) (diagonal β) =
        diagonal (fun i ↦ Real.sqrt (α i * β i)) := by
    intro α β hα hβ
    have hDα : (diagonal α).PosDef := PosDef.diagonal hα
    have hDβ : (diagonal β).PosSemidef := PosSemidef.diagonal hβ
    refine ((hDα.inv.existsUnique_posSemidef_mul_mul hDβ).unique
      ⟨nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _),
        geometricMean_mul_inv_mul_geometricMean hDα hDβ⟩
      ⟨PosSemidef.diagonal (fun i ↦ Real.sqrt_nonneg _), ?_⟩)
    have hdiag_inv : (diagonal α)⁻¹ = diagonal (fun i ↦ (α i)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [diagonal_mul_diagonal]
      convert diagonal_one using 2
      ext i
      exact mul_inv_cancel₀ (hα i).ne'
    rw [hdiag_inv, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    have hmul : Real.sqrt (α i * β i) * (α i)⁻¹ * Real.sqrt (α i * β i) =
        (Real.sqrt (α i * β i) * Real.sqrt (α i * β i)) * (α i)⁻¹ := by ring
    rw [hmul, Real.mul_self_sqrt (mul_nonneg (hα i).le (hβ i)), mul_comm (α i) (β i),
      mul_inv_cancel_right₀ (hα i).ne']
  have htend_rhs : Tendsto
      (fun ε : ℝ ↦ diagonal (fun i ↦ Real.sqrt ((a i + ε) * (b i + ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 (diagonal (fun i ↦ Real.sqrt (a i * b i)))) := by
    refine tendsto_matrix_of_apply fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt ((a i + ε) * (b i + ε))) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · simp [hij]
  refine tendsto_nhds_unique (tendsto_matrixGeomMean hA hB) (htend_rhs.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hshift : ∀ d : n → ℝ,
      diagonal d + ε • (1 : Matrix n n ℝ) = diagonal (fun i ↦ d i + ε) := by
    intro d; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hshift a, hshift b,
    hpos_diag (fun i ↦ add_pos_of_nonneg_of_pos (ha i) hε)
      (fun i ↦ (add_pos_of_nonneg_of_pos (hb i) hε).le)]

end AlgebraicAndOrderFintype

/-- **`Fin 1` evaluation**: on $1 \times 1$ non-negative matrices `fun _ _ ↦ a` and `fun _ _ ↦ b`,
`matrixGeomMean` evaluates to `fun _ _ ↦ √(a * b)`. -/
theorem matrixGeomMean_fin_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    matrixGeomMean (fun _ _ : Fin 1 ↦ a) (fun _ _ : Fin 1 ↦ b) =
      fun _ _ : Fin 1 ↦ Real.sqrt (a * b) := by
  have hdiag : ∀ c : ℝ, (fun _ _ : Fin 1 ↦ c) = diagonal (fun _ : Fin 1 ↦ c) := by
    intro c; ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag a, hdiag b, matrixGeomMean_diag (fun _ ↦ ha) (fun _ ↦ hb), ← hdiag]

/-- Entrywise `Fin 1` evaluation of `matrixGeomMean` at `(0, 0)`. -/
theorem matrixGeomMean_fin_one_apply {A B : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matrixGeomMean A B 0 0 = Real.sqrt (A 0 0 * B 0 0) := by
  have heq : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, M = fun _ _ ↦ M 0 0 := by
    intro M; ext i j; fin_cases i; fin_cases j; rfl
  have hnn : ∀ {M : Matrix (Fin 1) (Fin 1) ℝ}, M.PosSemidef → 0 ≤ M 0 0 := by
    intro M hM
    have h0 := hM.dotProduct_mulVec_nonneg (fun _ ↦ 1)
    simpa [dotProduct, mulVec] using h0
  conv_lhs => rw [heq A, heq B]
  rw [matrixGeomMean_fin_one (hnn hA) (hnn hB)]

/-- **Non-vacuity on singular rank-deficient `Fin 2` matrices**: for the singular rank-1 matrices
$A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $B = 2 A$, both are positive semidefinite
and neither is positive definite, `TauCeti.geometricMean A B = 0` due to the singular ring inverse,
whereas the continuous extension `matrixGeomMean A B = √2 • A ≠ 0`. -/
theorem exists_singular_matrixGeomMean_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • A
    A.PosSemidef ∧ B.PosSemidef ∧ ¬ A.PosDef ∧ ¬ B.PosDef ∧
      matrixGeomMean A B = Real.sqrt 2 • A ∧
      matrixGeomMean A B ≠ 0 ∧
      TauCeti.geometricMean A B = 0 := by
  intro A B
  have hA : A.PosSemidef := by
    have hherm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    simp only [A, star_trivial, dotProduct, Fin.sum_univ_two, mulVec, of_apply,
      cons_val_zero, cons_val_one, one_mul]
    have hsq : v 0 * (v 0 + v 1) + v 1 * (v 0 + v 1) = (v 0 + v 1) ^ 2 := by ring
    rw [hsq]; exact sq_nonneg _
  have hB : B.PosSemidef := hA.smul (by norm_num)
  have hAdet : A.det = 0 := by simp [A, det_fin_two_of]
  have hnotA : ¬ A.PosDef := fun h ↦ (hAdet ▸ h.det_pos).false
  have hnotB : ¬ B.PosDef := by
    intro h
    have hBdet : B.det = 0 := by simp [B, hAdet]
    exact (hBdet ▸ h.det_pos).false
  have hmean : matrixGeomMean A B = Real.sqrt 2 • A := by
    have h1A : A = (1 : ℝ) • A := (one_smul ℝ A).symm
    conv_lhs => rw [h1A]
    rw [matrixGeomMean_smul hA hA zero_le_one (by norm_num), matrixGeomMean_self hA, one_mul]
  have hne : matrixGeomMean A B ≠ 0 := by
    rw [hmean]
    intro h0
    have h00 : Real.sqrt 2 = 0 := by
      simpa [A] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' h00
  have htau : TauCeti.geometricMean A B = 0 := by
    have hsqrt_sing : ¬ IsUnit (CFC.sqrt A) := by
      intro hu
      have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
      have hAunit : IsUnit A := hsq ▸ hu.mul hu
      have hdet_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
      rw [hAdet] at hdet_unit
      exact not_isUnit_zero hdet_unit
    rw [TauCeti.geometricMean_eq_sqrt_mul_mul, Ring.inverse_non_unit _ hsqrt_sing,
      Matrix.zero_mul, Matrix.zero_mul, CFC.sqrt_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hA, hB, hnotA, hnotB, hmean, hne, htau⟩

end AlgebraicAndOrderAPI

end

end

end Papers.arxiv_2309_10675
