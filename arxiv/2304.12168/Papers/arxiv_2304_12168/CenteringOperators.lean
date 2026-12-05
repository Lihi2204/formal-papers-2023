module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Centering Triangle Algorithm Moments, Hankel Systems, and Residual Operators

This module formalizes the operator foundations of Section 3.1 of Chun Lau and Bahman Kalantari,
*"On the Performance of a Novel Class of Linear System Solvers and Comparison with State-of-The-Art
Algorithms"* (`arXiv:2304.12168v1`), under standard Lean axioms:

1. **CTA moments, Krylov matrices, and auxiliary Hankel system (`ctaMoment`, `ctaKrylovMatrix`,
   `ctaHankelMatrix`, `ctaMomentVec`, `ctaAlpha`)**: generalized PSD Cauchy–Schwarz and operator
   norm moment bounds, Gram factorization `B_tᵀ B_t = ctaHankelMatrix`, equivalence of residual
   minimization with the `t × t` Hankel system, universal solvability, and unique minimum-norm
   coefficient vector `ctaAlpha`.
2. **CTA residual operator `F_t`, residual polynomials, and kernel-range splitting
   (`ctaResidualStep`, `ctaResidualPoly`)**: 1-homogeneity, variational optimality, order
   monotonicity, Krylov orthogonality, Pythagorean identity, realization in
   `Polynomial.residualPolySet ℝ t`, and orthogonal `ker H ⊕ range H` equivariance.

## Main declarations

- `Papers.arxiv_2304_12168.ctaMoment`, `Papers.arxiv_2304_12168.ctaKrylovMatrix`,
  `Papers.arxiv_2304_12168.ctaHankelMatrix`, `Papers.arxiv_2304_12168.ctaMomentVec`,
  `Papers.arxiv_2304_12168.ctaAlpha`,
  `Papers.arxiv_2304_12168.isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq`,
  `Papers.arxiv_2304_12168.exists_aux_eq_ctaHankelMatrix`,
  `Papers.arxiv_2304_12168.existsUnique_aux_eq_norm_eq_ctaAlpha`.
- `Papers.arxiv_2304_12168.ctaResidualStep`, `Papers.arxiv_2304_12168.ctaResidualPoly`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_anti`,
  `Papers.arxiv_2304_12168.inner_ctaResidualStep_pow_eq_zero`,
  `Papers.arxiv_2304_12168.norm_ctaResidualStep_le_of_mem_residualPolySet`,
  `Papers.arxiv_2304_12168.ctaResidualStep_add_left_of_toEuclideanLin_eq_zero`,
  `Papers.arxiv_2304_12168.ker_range_decomp_of_isSymm`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section 3.1:
  - Equations (3)–(5) (`\label{eqcoeff}`, lines 239–274): `ctaMoment`, `ctaKrylovMatrix`,
    `ctaHankelMatrix`, `ctaMomentVec`, `ctaAlpha`, `isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq`,
    `exists_aux_eq_ctaHankelMatrix`, `existsUnique_aux_eq_norm_eq_ctaAlpha`.
  - Equation (6) (`\label{CTAGEN7}`, lines 277–279): `ctaResidualStep`, `ctaResidualPoly`,
    `norm_ctaResidualStep_le_of_mem_residualPolySet`, `ker_range_decomp_of_isSymm`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix Polynomial
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### CTA Moments, Krylov Direction Matrix, and Auxiliary Hankel System -/

section MomentsAndHankel

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The order-`k` CTA quadratic moment $\phi_k(r) = r^T H^k r = \langle r, H^k r \rangle$ of a
square real matrix `H : Matrix m m ℝ` at a vector `r : EuclideanSpace ℝ m`. -/
noncomputable def ctaMoment (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (k : ℕ) : ℝ :=
  ⟪r, (H ^ k).toEuclideanLin r⟫_ℝ
@[grind =] theorem ctaMoment_def (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (k : ℕ) :
    ctaMoment H r k = ⟪r, (H ^ k).toEuclideanLin r⟫_ℝ := rfl
/-- Coordinate `dotProduct` formula $\phi_k(r) = r^T (H^k r)$ for `ctaMoment`. -/
@[grind =] theorem ctaMoment_eq_dotProduct (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (k : ℕ) :
    ctaMoment H r k = dotProduct r.ofLp ((H ^ k) *ᵥ r.ofLp) := by
  rw [ctaMoment_def, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((H ^ k) *ᵥ r.ofLp) i * r.ofLp i = r.ofLp i * ((H ^ k) *ᵥ r.ofLp) i
  exact mul_comm _ _
@[grind =] theorem ctaMoment_one_eq_inner (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaMoment H r 1 = ⟪r, H.toEuclideanLin r⟫_ℝ := by rw [ctaMoment_def, pow_one]
@[grind =] theorem ctaMoment_one_eq_dotProduct (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaMoment H r 1 = dotProduct r.ofLp (H *ᵥ r.ofLp) := by rw [ctaMoment_eq_dotProduct, pow_one]
@[simp, grind =] theorem ctaMoment_zero_index (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaMoment H r 0 = ‖r‖ ^ 2 := by
  rw [ctaMoment_def, pow_zero, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]
@[simp, grind =] theorem ctaMoment_zero_vec (H : Matrix m m ℝ) (k : ℕ) :
    ctaMoment H 0 k = 0 := by rw [ctaMoment_def, map_zero, inner_zero_left]
@[simp, grind =] theorem ctaMoment_smul (H : Matrix m m ℝ) (c : ℝ) (r : EuclideanSpace ℝ m)
    (k : ℕ) : ctaMoment H (c • r) k = c ^ 2 * ctaMoment H r k := by
  rw [ctaMoment_def, ctaMoment_def, map_smul, real_inner_smul_left, real_inner_smul_right]; ring

private lemma isSymm_pow_real {H : Matrix m m ℝ} (hH : H.IsSymm) (k : ℕ) :
    (H ^ k).IsSymm := by
  induction k with
  | zero => exact isSymm_one
  | succ k ih =>
    rw [IsSymm, pow_succ, transpose_mul, ih.eq, hH.eq, ((Commute.refl H).pow_right k).eq]
private lemma isSymm_of_posSemidef_real {k : Type*} {H : Matrix k k ℝ} (hH : H.PosSemidef) :
    H.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hH.isHermitian.eq]

/-- For a symmetric matrix `H`, the even-order moment $\phi_{2k}(r)$ equals $\|H^k r\|^2$. -/
theorem ctaMoment_symm_eq_norm_sq {H : Matrix m m ℝ} (hH : H.IsSymm) (r : EuclideanSpace ℝ m)
    (k : ℕ) : ctaMoment H r (2 * k) = ‖(H ^ k).toEuclideanLin r‖ ^ 2 := by
  have hk : (H ^ k)ᴴ = H ^ k := by
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_pow_real hH k).eq]
  have hmul : H ^ (2 * k) = (H ^ k)ᴴ * (1 : Matrix m m ℝ) * H ^ k := by
    rw [hk, Matrix.mul_one, ← pow_add, two_mul]
  rw [ctaMoment_def, hmul, ← inner_toEuclideanLin_toEuclideanLin, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]
/-- For a symmetric matrix `H`, the second moment $\phi_2(r)$ equals $\|H r\|^2$. -/
theorem ctaMoment_two_eq_norm_sq {H : Matrix m m ℝ} (hH : H.IsSymm) (r : EuclideanSpace ℝ m) :
    ctaMoment H r 2 = ‖H.toEuclideanLin r‖ ^ 2 := by simpa using ctaMoment_symm_eq_norm_sq hH r 1
/-- For a symmetric positive semidefinite matrix `H`, every moment $\phi_k(r)$ is nonnegative. -/
theorem ctaMoment_posSemidef_nonneg {H : Matrix m m ℝ} (hH : H.PosSemidef)
    (r : EuclideanSpace ℝ m) (k : ℕ) : 0 ≤ ctaMoment H r k := by
  rw [ctaMoment_eq_dotProduct]; simpa using (hH.pow k).dotProduct_mulVec_nonneg r.ofLp
/-- For a symmetric positive semidefinite matrix `H`, $\phi_1(r) = 0$ if and only if $H r = 0$. -/
theorem ctaMoment_one_eq_zero_iff {H : Matrix m m ℝ} (hH : H.PosSemidef)
    (r : EuclideanSpace ℝ m) : ctaMoment H r 1 = 0 ↔ H.toEuclideanLin r = 0 := by
  rw [ctaMoment_one_eq_dotProduct, ← (WithLp.ofLp_injective 2).eq_iff]
  simpa using hH.dotProduct_mulVec_zero_iff (x := r.ofLp)

/-- **Generalized Cauchy–Schwarz inequality for positive semidefinite matrices.** For `H.PosSemidef`
and all `x, y : EuclideanSpace ℝ m`,
$\langle x, H y \rangle^2 \le \langle x, H x \rangle \langle y, H y \rangle$. -/
theorem inner_toEuclideanLin_sq_le_of_posSemidef {H : Matrix m m ℝ} (hH : H.PosSemidef)
    (x y : EuclideanSpace ℝ m) :
    ⟪x, H.toEuclideanLin y⟫_ℝ ^ 2 ≤ ⟪x, H.toEuclideanLin x⟫_ℝ * ⟪y, H.toEuclideanLin y⟫_ℝ := by
  have hH_symm : H.IsSymm := isSymm_of_posSemidef_real hH
  have hsymm_xy : ⟪y, H.toEuclideanLin x⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ := by
    have hH_herm : Hᴴ = H := by rw [conjTranspose_eq_transpose_of_trivial, hH_symm.eq]
    rw [real_inner_comm, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hH_herm]
  rcases eq_or_ne (ctaMoment H y 1) 0 with hy0 | hy_ne
  · have hHy : H.toEuclideanLin y = 0 := (ctaMoment_one_eq_zero_iff hH y).mp hy0
    simp [hHy]
  · have hy_pos : 0 < ⟪y, H.toEuclideanLin y⟫_ℝ := by
      rw [← ctaMoment_one_eq_inner]
      exact lt_of_le_of_ne (ctaMoment_posSemidef_nonneg hH y 1) hy_ne.symm
    let s : ℝ := ⟪x, H.toEuclideanLin y⟫_ℝ / ⟪y, H.toEuclideanLin y⟫_ℝ
    have hquad : 0 ≤ ctaMoment H (x - s • y) 1 := ctaMoment_posSemidef_nonneg hH (x - s • y) 1
    rw [ctaMoment_one_eq_inner, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hsymm_xy] at hquad
    have hmul : 0 ≤ (⟪x, H.toEuclideanLin x⟫_ℝ - 2 * s * ⟪x, H.toEuclideanLin y⟫_ℝ +
        s ^ 2 * ⟪y, H.toEuclideanLin y⟫_ℝ) * ⟪y, H.toEuclideanLin y⟫_ℝ :=
      mul_nonneg (by linarith) hy_pos.le
    have hident : (⟪x, H.toEuclideanLin x⟫_ℝ - 2 * s * ⟪x, H.toEuclideanLin y⟫_ℝ +
        s ^ 2 * ⟪y, H.toEuclideanLin y⟫_ℝ) * ⟪y, H.toEuclideanLin y⟫_ℝ =
        ⟪x, H.toEuclideanLin x⟫_ℝ * ⟪y, H.toEuclideanLin y⟫_ℝ -
          ⟪x, H.toEuclideanLin y⟫_ℝ ^ 2 := by
      dsimp [s]
      have hne : ⟪y, H.toEuclideanLin y⟫_ℝ ≠ 0 := hy_pos.ne'
      field_simp
      ring
    linarith

/-- **Operator-norm moment bound for positive semidefinite matrices.** For `H.PosSemidef`,
$\|H r\|^2 \le \|H\| \phi_1(r)$. -/
theorem norm_toEuclideanLin_sq_le_opNorm_mul_ctaMoment_one {H : Matrix m m ℝ} (hH : H.PosSemidef)
    (r : EuclideanSpace ℝ m) :
    ‖H.toEuclideanLin r‖ ^ 2 ≤
      ‖H.toEuclideanLin.toContinuousLinearMap‖ * ctaMoment H r 1 := by
  rcases eq_or_ne (H.toEuclideanLin r) 0 with hr0 | hr_ne
  · rw [hr0, norm_zero, sq, zero_mul]
    exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ctaMoment_posSemidef_nonneg hH r 1)
  · have hH_herm : Hᴴ = H := by
      rw [conjTranspose_eq_transpose_of_trivial, (isSymm_of_posSemidef_real hH).eq]
    have hcs := inner_toEuclideanLin_sq_le_of_posSemidef hH r (H.toEuclideanLin r)
    have h1 : ⟪r, H.toEuclideanLin (H.toEuclideanLin r)⟫_ℝ = ‖H.toEuclideanLin r‖ ^ 2 := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hH_herm,
        real_inner_self_eq_norm_sq]
    have h2 : ⟪H.toEuclideanLin r, H.toEuclideanLin (H.toEuclideanLin r)⟫_ℝ ≤
        ‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖H.toEuclideanLin r‖ ^ 2 := by
      calc ⟪H.toEuclideanLin r, H.toEuclideanLin (H.toEuclideanLin r)⟫_ℝ
          ≤ ‖H.toEuclideanLin r‖ * ‖H.toEuclideanLin.toContinuousLinearMap (H.toEuclideanLin r)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖H.toEuclideanLin r‖ *
              (‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖H.toEuclideanLin r‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖H.toEuclideanLin r‖ ^ 2 := by ring
    rw [h1, ← ctaMoment_one_eq_inner] at hcs
    have hle : (‖H.toEuclideanLin r‖ ^ 2) ^ 2 ≤
        (‖H.toEuclideanLin.toContinuousLinearMap‖ * ctaMoment H r 1) *
          ‖H.toEuclideanLin r‖ ^ 2 := by
      calc (‖H.toEuclideanLin r‖ ^ 2) ^ 2
          ≤ ctaMoment H r 1 * ⟪H.toEuclideanLin r, H.toEuclideanLin (H.toEuclideanLin r)⟫_ℝ := hcs
        _ ≤ ctaMoment H r 1 *
              (‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖H.toEuclideanLin r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (ctaMoment_posSemidef_nonneg hH r 1)
        _ = (‖H.toEuclideanLin.toContinuousLinearMap‖ * ctaMoment H r 1) *
              ‖H.toEuclideanLin r‖ ^ 2 := by ring
    have hpos : 0 < ‖H.toEuclideanLin r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
    exact le_of_mul_le_mul_right (by simpa only [sq (‖H.toEuclideanLin r‖ ^ 2)] using hle) hpos

/-- The $m \times t$ CTA Krylov direction matrix $B_t(H, r) = [H r, H^2 r, \dots, H^t r]$ whose
`j`-th column is $H^{j+1} r$. -/
noncomputable def ctaKrylovMatrix (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    Matrix m (Fin t) ℝ :=
  Matrix.of fun i (j : Fin t) ↦ ((H ^ ((j : ℕ) + 1)) *ᵥ r.ofLp) i
/-- Definitional unfolding of `ctaKrylovMatrix`. -/
theorem ctaKrylovMatrix_def (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    ctaKrylovMatrix H r t =
      Matrix.of fun i (j : Fin t) ↦ ((H ^ ((j : ℕ) + 1)) *ᵥ r.ofLp) i := rfl
@[simp, grind =] theorem ctaKrylovMatrix_apply (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ)
    (i : m) (j : Fin t) :
    ctaKrylovMatrix H r t i j = ((H ^ ((j : ℕ) + 1)) *ᵥ r.ofLp) i := rfl
/-- Applying `ctaKrylovMatrix H r t` on Euclidean space forms the linear combination
$\sum_{j=0}^{t-1} \alpha_j H^{j+1} r$. -/
theorem toEuclideanLin_ctaKrylovMatrix (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ)
    (α : EuclideanSpace ℝ (Fin t)) :
    (ctaKrylovMatrix H r t).toEuclideanLin α =
      ∑ j : Fin t, α j • (H ^ ((j : ℕ) + 1)).toEuclideanLin r := by
  apply WithLp.ofLp_injective 2; ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ j : Fin t, ((H ^ ((j : ℕ) + 1)) *ᵥ r.ofLp) i * α j = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_smul]; exact mul_comm _ _
@[simp, grind =] theorem ctaKrylovMatrix_zero_right (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaKrylovMatrix H r 0 = 0 := by ext _ j; exact Fin.elim0 j
@[simp, grind =] theorem ctaKrylovMatrix_zero_vec (H : Matrix m m ℝ) (t : ℕ) :
    ctaKrylovMatrix H 0 t = 0 := by ext; simp [ctaKrylovMatrix_apply]
@[simp, grind =] theorem ctaKrylovMatrix_smul (H : Matrix m m ℝ) (c : ℝ) (r : EuclideanSpace ℝ m)
    (t : ℕ) : ctaKrylovMatrix H (c • r) t = c • ctaKrylovMatrix H r t := by
  ext; simp [ctaKrylovMatrix_apply, mulVec_smul]

/-- The $t \times t$ auxiliary Hankel moment matrix
$[\phi_{i+j+2}(r)]_{i,j \in \mathrm{Fin}\,t}$. -/
noncomputable def ctaHankelMatrix (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j : Fin t ↦ ctaMoment H r ((i : ℕ) + (j : ℕ) + 2)
/-- Definitional unfolding of `ctaHankelMatrix`. -/
theorem ctaHankelMatrix_def (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    ctaHankelMatrix H r t =
      Matrix.of fun i j : Fin t ↦ ctaMoment H r ((i : ℕ) + (j : ℕ) + 2) := rfl
@[simp, grind =] theorem ctaHankelMatrix_apply (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ)
    (i j : Fin t) :
    ctaHankelMatrix H r t i j = ctaMoment H r ((i : ℕ) + (j : ℕ) + 2) := rfl
@[simp, grind =] theorem ctaHankelMatrix_zero_right (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaHankelMatrix H r 0 = 0 := by ext i; exact Fin.elim0 i
@[simp, grind =] theorem ctaHankelMatrix_zero_vec (H : Matrix m m ℝ) (t : ℕ) :
    ctaHankelMatrix H 0 t = 0 := by ext; simp
/-- The auxiliary Hankel matrix `ctaHankelMatrix H r t` is symmetric for any matrix `H`. -/
theorem isSymm_ctaHankelMatrix (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    (ctaHankelMatrix H r t).IsSymm := by ext i j; simp [Nat.add_comm (j : ℕ) (i : ℕ)]

/-- The right-hand moment vector $(\phi_1(r), \dots, \phi_t(r))^T \in \mathbb{R}^t$ of the CTA
auxiliary Hankel system. -/
noncomputable def ctaMomentVec (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    EuclideanSpace ℝ (Fin t) :=
  WithLp.toLp 2 fun i : Fin t ↦ ctaMoment H r ((i : ℕ) + 1)
/-- Definitional unfolding of `ctaMomentVec`. -/
theorem ctaMomentVec_def (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    ctaMomentVec H r t = WithLp.toLp 2 fun i : Fin t ↦ ctaMoment H r ((i : ℕ) + 1) := rfl
@[simp, grind =] theorem ctaMomentVec_apply (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ)
    (i : Fin t) : ctaMomentVec H r t i = ctaMoment H r ((i : ℕ) + 1) := rfl
@[simp, grind =] theorem ctaMomentVec_zero_right (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaMomentVec H r 0 = 0 := by ext i; exact Fin.elim0 i
@[simp, grind =] theorem ctaMomentVec_zero_vec (H : Matrix m m ℝ) (t : ℕ) :
    ctaMomentVec H 0 t = 0 := by ext; simp

private lemma dotProduct_mulVec_left {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix k l ℝ) (u : l → ℝ) (v : k → ℝ) :
    dotProduct (M *ᵥ u) v = dotProduct u (Mᵀ *ᵥ v) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Gram factorization of the CTA Hankel matrix.** When `H` is symmetric, the Gram matrix
$B_t(H, r)^T B_t(H, r)$ of the Krylov direction matrix equals `ctaHankelMatrix H r t`. -/
theorem transpose_mul_ctaKrylovMatrix {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) :
    (ctaKrylovMatrix H r t)ᵀ * ctaKrylovMatrix H r t = ctaHankelMatrix H r t := by
  ext i j
  have hi : (H ^ ((i : ℕ) + 1))ᵀ = H ^ ((i : ℕ) + 1) := (isSymm_pow_real hH _).eq
  have hexp : (i : ℕ) + 1 + ((j : ℕ) + 1) = (i : ℕ) + (j : ℕ) + 2 := by omega
  calc ((ctaKrylovMatrix H r t)ᵀ * ctaKrylovMatrix H r t) i j
      = dotProduct ((H ^ ((i : ℕ) + 1)) *ᵥ r.ofLp) ((H ^ ((j : ℕ) + 1)) *ᵥ r.ofLp) := by
          simp [Matrix.mul_apply, dotProduct]
    _ = ctaMoment H r ((i : ℕ) + (j : ℕ) + 2) := by
          rw [dotProduct_mulVec_left, hi, mulVec_mulVec, ← pow_add, hexp, ← ctaMoment_eq_dotProduct]
    _ = ctaHankelMatrix H r t i j := rfl
/-- When `H` is symmetric, `ctaHankelMatrix H r t` is symmetric positive semidefinite. -/
theorem posSemidef_ctaHankelMatrix {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) : (ctaHankelMatrix H r t).PosSemidef := by
  rw [← transpose_mul_ctaKrylovMatrix hH r t]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (ctaKrylovMatrix H r t)
/-- Applying the transpose of `ctaKrylovMatrix H r t` to `r` produces `ctaMomentVec H r t`. -/
theorem transpose_ctaKrylovMatrix_toEuclideanLin (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m)
    (t : ℕ) : (ctaKrylovMatrix H r t)ᵀ.toEuclideanLin r = ctaMomentVec H r t := by
  ext i
  change ((ctaKrylovMatrix H r t)ᵀ *ᵥ r.ofLp) i = ctaMoment H r ((i : ℕ) + 1)
  rw [ctaMoment_eq_dotProduct, mulVec, dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Least-squares equivalence for the CTA auxiliary Hankel system.** When `H` is symmetric,
`α : EuclideanSpace ℝ (Fin t)` is a least-squares minimizer of $\|B_t(H, r)\alpha - r\|$ if and
only if `α` solves `(ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t`. -/
theorem isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) (α : EuclideanSpace ℝ (Fin t)) :
    (ctaKrylovMatrix H r t).IsLeastSquaresSol r α ↔
      (ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t := by
  rw [isLeastSquaresSol_iff_normal_eq]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul_ctaKrylovMatrix hH r t,
    transpose_ctaKrylovMatrix_toEuclideanLin]
/-- **Explicit residual-sum minimization equivalence for the auxiliary equation.** When `H` is
symmetric, $\alpha \in \mathbb{R}^t$ minimizes $\|r - \sum_{i=0}^{t-1} \alpha_i H^{i+1} r\|$ over
all $\beta \in \mathbb{R}^t$ if and only if `α` solves the auxiliary Hankel system. -/
theorem forall_norm_sub_sum_le_iff_aux_eq {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) (α : EuclideanSpace ℝ (Fin t)) :
    (∀ β : EuclideanSpace ℝ (Fin t),
        ‖r - ∑ i : Fin t, α i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r‖ ≤
          ‖r - ∑ i : Fin t, β i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r‖) ↔
      (ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t := by
  rw [← isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq hH r t α, isLeastSquaresSol_iff]
  refine forall_congr' fun β ↦ ?_
  rw [toEuclideanLin_ctaKrylovMatrix, toEuclideanLin_ctaKrylovMatrix, norm_sub_rev r,
    norm_sub_rev r]

/-- The canonical minimum-norm CTA coefficient vector $\alpha_t(r) = B_t(H, r)^+ r \in \mathbb{R}^t$
solving the Krylov least-squares problem and, for symmetric `H`, the auxiliary Hankel system. -/
noncomputable def ctaAlpha (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    EuclideanSpace ℝ (Fin t) :=
  (ctaKrylovMatrix H r t).pinv.toEuclideanLin r
/-- Definitional unfolding of `ctaAlpha`. -/
theorem ctaAlpha_def (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    ctaAlpha H r t = (ctaKrylovMatrix H r t).pinv.toEuclideanLin r := rfl
@[simp, grind =] theorem ctaAlpha_zero_right (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaAlpha H r 0 = 0 := by ext i; exact Fin.elim0 i
@[simp, grind =] theorem ctaAlpha_zero_vec (H : Matrix m m ℝ) (t : ℕ) :
    ctaAlpha H 0 t = 0 := by simp [ctaAlpha_def]

private lemma pinv_smul_real {k l : Type*} [Fintype k] [Fintype l] (c : ℝ) (B : Matrix k l ℝ) :
    (c • B).pinv = c⁻¹ • B.pinv := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hMP := isMoorePenroseInverse_pinv B
    rw [isMoorePenroseInverse_iff] at hMP ⊢
    rcases hMP with ⟨h1, h2, h3, h4⟩
    have hmul1 : (c • B) * (c⁻¹ • B.pinv) = B * B.pinv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hmul2 : (c⁻¹ • B.pinv) * (c • B) = B.pinv * B := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ⟨by rw [hmul1, Matrix.mul_smul, h1], by rw [hmul2, Matrix.mul_smul, h2],
      hmul1 ▸ h3, hmul2 ▸ h4⟩

/-- Scaling `r` by a nonzero scalar `c` leaves `ctaAlpha H r t` invariant. -/
theorem ctaAlpha_smul_of_ne_zero (H : Matrix m m ℝ) {c : ℝ} (hc : c ≠ 0)
    (r : EuclideanSpace ℝ m) (t : ℕ) : ctaAlpha H (c • r) t = ctaAlpha H r t := by
  apply WithLp.ofLp_injective 2
  change (ctaKrylovMatrix H (c • r) t).pinv *ᵥ (c • r).ofLp =
    (ctaKrylovMatrix H r t).pinv *ᵥ r.ofLp
  rw [ctaKrylovMatrix_smul, pinv_smul_real, smul_mulVec, WithLp.ofLp_smul, mulVec_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `ctaAlpha H r t` is a Euclidean least-squares minimizer of `(ctaKrylovMatrix H r t, r)` for
any square matrix `H`. -/
theorem isLeastSquaresSol_ctaAlpha (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) (t : ℕ) :
    (ctaKrylovMatrix H r t).IsLeastSquaresSol r (ctaAlpha H r t) :=
  isLeastSquaresSol_pinv (ctaKrylovMatrix H r t) r

/-- When `H` is symmetric, `ctaAlpha H r t` solves the auxiliary Hankel system. -/
theorem ctaHankelMatrix_toEuclideanLin_ctaAlpha {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) :
    (ctaHankelMatrix H r t).toEuclideanLin (ctaAlpha H r t) = ctaMomentVec H r t :=
  (isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq hH r t _).mp (isLeastSquaresSol_ctaAlpha H r t)

/-- **Universal solvability of the CTA auxiliary Hankel system.** For every symmetric matrix `H`,
vector `r`, and order `t`, the auxiliary Hankel system possesses a solution. -/
theorem exists_aux_eq_ctaHankelMatrix {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) :
    ∃ α : EuclideanSpace ℝ (Fin t),
      (ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t :=
  ⟨ctaAlpha H r t, ctaHankelMatrix_toEuclideanLin_ctaAlpha hH r t⟩

/-- When `H` is symmetric, `ctaAlpha H r t` has minimal Euclidean norm among all solutions of the
auxiliary Hankel system. -/
theorem norm_ctaAlpha_le_of_aux_eq {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r : EuclideanSpace ℝ m} {t : ℕ} {α : EuclideanSpace ℝ (Fin t)}
    (hα : (ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t) :
    ‖ctaAlpha H r t‖ ≤ ‖α‖ :=
  norm_pinv_toEuclideanLin_le ((isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq hH r t α).mpr hα)

/-- **Characterization of `ctaAlpha` as the minimum-norm solution of the auxiliary equation.**
When `H` is symmetric, `α` solves the auxiliary Hankel system with minimal Euclidean norm among all
solutions if and only if `α = ctaAlpha H r t`. -/
theorem aux_eq_and_forall_norm_le_iff_eq_ctaAlpha {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) (α : EuclideanSpace ℝ (Fin t)) :
    ((ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t ∧
        ∀ β : EuclideanSpace ℝ (Fin t),
          (ctaHankelMatrix H r t).toEuclideanLin β = ctaMomentVec H r t → ‖α‖ ≤ ‖β‖) ↔
      α = ctaAlpha H r t := by
  refine ⟨fun ⟨hα, hmin⟩ ↦ ?_, ?_⟩
  · have hls : (ctaKrylovMatrix H r t).IsLeastSquaresSol r α :=
      (isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq hH r t α).mpr hα
    exact (norm_eq_norm_pinv_iff_eq hls).mp
      (le_antisymm (hmin _ (ctaHankelMatrix_toEuclideanLin_ctaAlpha hH r t))
        (norm_ctaAlpha_le_of_aux_eq hH hα))
  · rintro rfl
    exact ⟨ctaHankelMatrix_toEuclideanLin_ctaAlpha hH r t,
      fun _ hβ ↦ norm_ctaAlpha_le_of_aux_eq hH hβ⟩

/-- **Unique minimum-norm solution of the CTA auxiliary Hankel system.** When `H` is symmetric,
there exists a unique solution of minimum Euclidean norm to the auxiliary Hankel system, namely
`ctaAlpha H r t`. -/
theorem existsUnique_aux_eq_norm_eq_ctaAlpha {H : Matrix m m ℝ} (hH : H.IsSymm)
    (r : EuclideanSpace ℝ m) (t : ℕ) :
    ∃! α : EuclideanSpace ℝ (Fin t),
      (ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t ∧
        ∀ β : EuclideanSpace ℝ (Fin t),
          (ctaHankelMatrix H r t).toEuclideanLin β = ctaMomentVec H r t → ‖α‖ ≤ ‖β‖ :=
  ⟨ctaAlpha H r t,
    (aux_eq_and_forall_norm_le_iff_eq_ctaAlpha hH r t (ctaAlpha H r t)).mpr rfl,
    fun α hα ↦ (aux_eq_and_forall_norm_le_iff_eq_ctaAlpha hH r t α).mp hα⟩

end MomentsAndHankel

/-! ### CTA Residual Operator `F_t`, Residual Polynomials, and Kernel-Range Splitting -/

section ResidualOperator

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The order-`t` CTA residual operator
$F_t(r) = r - B_t(H, r) \alpha_t(r) = r - \sum_{i=1}^t \alpha_{t,i}(r) H^i r$. -/
noncomputable def ctaResidualStep (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  r - (ctaKrylovMatrix H r t).toEuclideanLin (ctaAlpha H r t)
/-- Definitional unfolding of `ctaResidualStep`. -/
theorem ctaResidualStep_def (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H t r = r - (ctaKrylovMatrix H r t).toEuclideanLin (ctaAlpha H r t) := rfl
/-- Explicit Krylov sum formula
$F_t(r) = r - \sum_{i=0}^{t-1} \alpha_{t,i}(r) H^{i+1} r$ for `ctaResidualStep`. -/
theorem ctaResidualStep_eq_sub_sum (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H t r =
      r - ∑ i : Fin t, ctaAlpha H r t i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r := by
  rw [ctaResidualStep_def, toEuclideanLin_ctaKrylovMatrix]
/-- Orthogonal projector representation
$F_t(r) = r - (B_t(H, r) B_t(H, r)^+) r$ for `ctaResidualStep`. -/
theorem ctaResidualStep_eq_sub_mul_pinv (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H t r =
      r - (ctaKrylovMatrix H r t * (ctaKrylovMatrix H r t).pinv).toEuclideanLin r := by
  rw [ctaResidualStep_def, ctaAlpha_def, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
/-- Every least-squares minimizer `α` of `(ctaKrylovMatrix H r t, r)` produces the same CTA
residual `ctaResidualStep H t r`. -/
theorem ctaResidualStep_eq_sub_sum_of_isLeastSquaresSol {H : Matrix m m ℝ} {t : ℕ}
    {r : EuclideanSpace ℝ m} {α : EuclideanSpace ℝ (Fin t)}
    (hα : (ctaKrylovMatrix H r t).IsLeastSquaresSol r α) :
    ctaResidualStep H t r =
      r - ∑ i : Fin t, α i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r := by
  rw [ctaResidualStep_eq_sub_mul_pinv, ← isLeastSquaresSol_iff_toEuclideanLin_eq.mp hα,
    toEuclideanLin_ctaKrylovMatrix]
/-- When `H` is symmetric, every solution `α` of the auxiliary Hankel system produces the same CTA
residual `ctaResidualStep H t r`. -/
theorem ctaResidualStep_eq_sub_sum_of_aux_eq {H : Matrix m m ℝ} (hH : H.IsSymm) {t : ℕ}
    {r : EuclideanSpace ℝ m} {α : EuclideanSpace ℝ (Fin t)}
    (hα : (ctaHankelMatrix H r t).toEuclideanLin α = ctaMomentVec H r t) :
    ctaResidualStep H t r =
      r - ∑ i : Fin t, α i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r :=
  ctaResidualStep_eq_sub_sum_of_isLeastSquaresSol
    ((isLeastSquaresSol_ctaKrylovMatrix_iff_aux_eq hH r t α).mpr hα)
@[simp, grind =] theorem ctaResidualStep_zero_order (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m) :
    ctaResidualStep H 0 r = r := by simp [ctaResidualStep_def]
@[simp, grind =] theorem ctaResidualStep_zero_vec (H : Matrix m m ℝ) (t : ℕ) :
    ctaResidualStep H t 0 = 0 := by simp [ctaResidualStep_def]
/-- **1-homogeneity of the CTA residual operator `F_t`.** For every order `t` and scalar `c : ℝ`,
$F_t(c r) = c F_t(r)$. -/
@[simp, grind =] theorem ctaResidualStep_smul (H : Matrix m m ℝ) (t : ℕ) (c : ℝ)
    (r : EuclideanSpace ℝ m) : ctaResidualStep H t (c • r) = c • ctaResidualStep H t r := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ctaResidualStep_eq_sub_mul_pinv, ctaResidualStep_eq_sub_mul_pinv, ctaKrylovMatrix_smul,
      pinv_smul_real, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      map_smul, smul_sub]
/-- **Variational optimality of `F_t` over `EuclideanSpace ℝ (Fin t)`.** -/
theorem norm_ctaResidualStep_le (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m)
    (α : EuclideanSpace ℝ (Fin t)) :
    ‖ctaResidualStep H t r‖ ≤ ‖r - (ctaKrylovMatrix H r t).toEuclideanLin α‖ := by
  rw [ctaResidualStep_def, norm_sub_rev r, norm_sub_rev r]
  exact isLeastSquaresSol_ctaAlpha H r t α
/-- **Variational optimality of `F_t` over all coefficient tuples `α : Fin t → ℝ`.** -/
theorem norm_ctaResidualStep_le_sum (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m)
    (α : Fin t → ℝ) :
    ‖ctaResidualStep H t r‖ ≤
      ‖r - ∑ i : Fin t, α i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r‖ := by
  have h := norm_ctaResidualStep_le H t r (WithLp.toLp 2 α)
  rwa [toEuclideanLin_ctaKrylovMatrix] at h
/-- **Non-expansiveness of `F_t`.** For all `H`, `t`, and `r`, $\|F_t(r)\| \le \|r\|$. -/
theorem norm_ctaResidualStep_le_norm (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ‖ctaResidualStep H t r‖ ≤ ‖r‖ := by simpa using norm_ctaResidualStep_le_sum H t r 0

/-- **Order monotonicity of `F_t`.** Whenever `t₁ ≤ t₂`, $\|F_{t₂}(r)\| \le \|F_{t₁}(r)\|$. -/
theorem norm_ctaResidualStep_anti (H : Matrix m m ℝ) (r : EuclideanSpace ℝ m)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) : ‖ctaResidualStep H t₂ r‖ ≤ ‖ctaResidualStep H t₁ r‖ := by
  let c : ℕ → ℝ := fun k ↦ if hk : k < t₁ then (ctaAlpha H) r t₁ ⟨k, hk⟩ else 0
  let β : Fin t₂ → ℝ := fun j ↦ c (j : ℕ)
  have hsum : (∑ j : Fin t₂, β j • (H ^ ((j : ℕ) + 1)).toEuclideanLin r) =
      ∑ i : Fin t₁, ctaAlpha H r t₁ i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ c k • (H ^ (k + 1)).toEuclideanLin r) t₂]
    have hsub : (∑ k ∈ Finset.range t₂, c k • (H ^ (k + 1)).toEuclideanLin r) =
        ∑ k ∈ Finset.range t₁, c k • (H ^ (k + 1)).toEuclideanLin r := by
      refine (Finset.sum_subset (Finset.range_mono ht) fun k _ hk ↦ ?_).symm
      have hk_not : ¬ k < t₁ := by simpa [Finset.mem_range] using hk
      simp [c, hk_not]
    rw [hsub, ← Fin.sum_univ_eq_sum_range (fun k ↦ c k • (H ^ (k + 1)).toEuclideanLin r) t₁]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c, i.isLt]
  calc ‖ctaResidualStep H t₂ r‖
      ≤ ‖r - ∑ j : Fin t₂, β j • (H ^ ((j : ℕ) + 1)).toEuclideanLin r‖ :=
          norm_ctaResidualStep_le_sum H t₂ r β
    _ = ‖ctaResidualStep H t₁ r‖ := by rw [hsum, ← ctaResidualStep_eq_sub_sum]

/-- `ctaResidualStep H t r` is orthogonal to the column space of `ctaKrylovMatrix H r t`. -/
theorem inner_ctaResidualStep_toEuclideanLin_ctaKrylovMatrix_eq_zero (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) (α : EuclideanSpace ℝ (Fin t)) :
    ⟪ctaResidualStep H t r, (ctaKrylovMatrix H r t).toEuclideanLin α⟫_ℝ = 0 := by
  set B := ctaKrylovMatrix H r t
  have hB : Bᵀ * (1 - B * B.pinv) = 0 := by
    have hHerm : (B * B.pinv)ᵀ = B * B.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
    calc Bᵀ * (1 - B * B.pinv)
        = Bᵀ - Bᵀ * (B * B.pinv)ᵀ := by rw [Matrix.mul_sub, Matrix.mul_one, hHerm]
      _ = Bᵀ - (B * B.pinv * B)ᵀ := by rw [← transpose_mul]
      _ = 0 := by rw [mul_pinv_mul_self, sub_self]
  have hres : ctaResidualStep H t r = (1 - B * B.pinv).toEuclideanLin r := by
    apply WithLp.ofLp_injective 2
    rw [ctaResidualStep_eq_sub_mul_pinv, WithLp.ofLp_sub]
    change r.ofLp - (B * B.pinv) *ᵥ r.ofLp = (1 - B * B.pinv) *ᵥ r.ofLp
    rw [sub_mulVec, one_mulVec]
  rw [real_inner_comm, hres, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hB, map_zero, LinearMap.zero_apply,
    inner_zero_right]

/-- **Krylov orthogonality of `F_t(r)`.** For every `i : Fin t`,
$\langle F_t(r), H^{i+1} r \rangle = 0$. -/
theorem inner_ctaResidualStep_pow_eq_zero (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m)
    (i : Fin t) : ⟪ctaResidualStep H t r, (H ^ ((i : ℕ) + 1)).toEuclideanLin r⟫_ℝ = 0 := by
  have hcol : (ctaKrylovMatrix H r t).toEuclideanLin (EuclideanSpace.single i 1) =
      (H ^ ((i : ℕ) + 1)).toEuclideanLin r := by
    rw [toEuclideanLin_ctaKrylovMatrix, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [← hcol]
  exact inner_ctaResidualStep_toEuclideanLin_ctaKrylovMatrix_eq_zero H t r _

/-- **Pythagorean identity for `F_t(r)`.** For all `H`, `t`, and `r`,
$\|r\|^2 = \|F_t(r)\|^2 + \|B_t(H, r)\alpha_t(r)\|^2$. -/
theorem norm_sq_eq_norm_ctaResidualStep_sq_add (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) :
    ‖r‖ ^ 2 =
      ‖ctaResidualStep H t r‖ ^ 2 +
        ‖(ctaKrylovMatrix H r t).toEuclideanLin (ctaAlpha H r t)‖ ^ 2 := by
  have hadd : r =
      ctaResidualStep H t r + (ctaKrylovMatrix H r t).toEuclideanLin (ctaAlpha H r t) := by
    rw [ctaResidualStep_def, sub_add_cancel]
  have horth := inner_ctaResidualStep_toEuclideanLin_ctaKrylovMatrix_eq_zero H t r (ctaAlpha H r t)
  conv_lhs => rw [hadd]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq]

private lemma aeval_one_sub_X_mul_sum_toEuclideanLin (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) (c : Fin t → ℝ) :
    (Polynomial.aeval H (1 - X * ∑ i : Fin t, C (c i) * X ^ (i : ℕ))).toEuclideanLin r =
      r - ∑ i : Fin t, c i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r := by
  apply WithLp.ofLp_injective 2
  rw [Finset.mul_sum, map_sub, map_one, map_sum, WithLp.ofLp_sub, WithLp.ofLp_sum]
  change (1 - ∑ i : Fin t, Polynomial.aeval H (X * (C (c i) * X ^ (i : ℕ)))) *ᵥ r.ofLp =
    r.ofLp - (∑ i : Fin t, (c i • (H ^ ((i : ℕ) + 1)).toEuclideanLin r).ofLp)
  rw [sub_mulVec, one_mulVec, sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show X * (C (c i) * X ^ (i : ℕ)) = C (c i) * X ^ ((i : ℕ) + 1) by rw [pow_succ']; ring,
    map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_mulVec, WithLp.ofLp_smul]
  rfl

/-- The residual polynomial $p_{t,r}(X) = 1 - \sum_{i=0}^{t-1} \alpha_{t,i}(r) X^{i+1} \in
\mathcal{P}_t^{(1)}(\mathbb{R})$ realizing $F_t(r) = p_{t,r}(H) r$. -/
noncomputable def ctaResidualPoly (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) : ℝ[X] :=
  1 - X * ∑ i : Fin t, C (ctaAlpha H r t i) * X ^ (i : ℕ)
/-- Definitional unfolding of `ctaResidualPoly`. -/
theorem ctaResidualPoly_def (H : Matrix m m ℝ) (t : ℕ) (r : EuclideanSpace ℝ m) :
    ctaResidualPoly H t r = 1 - X * ∑ i : Fin t, C (ctaAlpha H r t i) * X ^ (i : ℕ) := rfl
/-- `ctaResidualPoly H t r` belongs to `Polynomial.residualPolySet ℝ t`. -/
theorem ctaResidualPoly_mem_residualPolySet (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) : ctaResidualPoly H t r ∈ Polynomial.residualPolySet ℝ t := by
  rw [Polynomial.mem_residualPolySet_iff_exists_degreeLT]
  refine ⟨∑ i : Fin t, C (ctaAlpha H r t i) * X ^ (i : ℕ), ?_, rfl⟩
  refine Submodule.sum_mem (Polynomial.degreeLT ℝ t) fun i _ ↦ ?_
  rw [Polynomial.mem_degreeLT]
  calc (C (ctaAlpha H r t i) * X ^ (i : ℕ)).degree
      ≤ (C (ctaAlpha H r t i)).degree + (X ^ (i : ℕ) : ℝ[X]).degree := degree_mul_le _ _
    _ ≤ 0 + (i : ℕ) := add_le_add degree_C_le (degree_X_pow_le (i : ℕ))
    _ = (i : ℕ) := zero_add _
    _ < t := WithBot.coe_lt_coe.mpr i.isLt
/-- Evaluating `ctaResidualPoly H t r` at `H` and applying to `r` yields `ctaResidualStep H t r`.
-/
theorem aeval_ctaResidualPoly_toEuclideanLin (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) :
    (Polynomial.aeval H (ctaResidualPoly H t r)).toEuclideanLin r = ctaResidualStep H t r := by
  rw [ctaResidualPoly_def, ctaResidualStep_eq_sub_sum]
  exact aeval_one_sub_X_mul_sum_toEuclideanLin H t r (fun i ↦ ctaAlpha H r t i)
/-- **Residual-polynomial realization of `F_t(r)`.** For every `H`, `t`, and `r`, there exists a
polynomial `p ∈ Polynomial.residualPolySet ℝ t` such that $F_t(r) = p(H) r$. -/
theorem exists_mem_residualPolySet_ctaResidualStep (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) :
    ∃ p ∈ Polynomial.residualPolySet ℝ t,
      ctaResidualStep H t r = (Polynomial.aeval H p).toEuclideanLin r :=
  ⟨ctaResidualPoly H t r, ctaResidualPoly_mem_residualPolySet H t r,
    (aeval_ctaResidualPoly_toEuclideanLin H t r).symm⟩
/-- **Residual-polynomial optimality of `F_t(r)`.** For every polynomial
`p ∈ Polynomial.residualPolySet ℝ t`, $\|F_t(r)\| \le \|p(H) r\|$. -/
theorem norm_ctaResidualStep_le_of_mem_residualPolySet (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) {p : ℝ[X]} (hp : p ∈ Polynomial.residualPolySet ℝ t) :
    ‖ctaResidualStep H t r‖ ≤ ‖(Polynomial.aeval H p).toEuclideanLin r‖ := by
  obtain ⟨q, hq, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp
  have hq_eq : q = ∑ i : Fin t, C (q.coeff (i : ℕ)) * X ^ (i : ℕ) := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (q.coeff k) * X ^ k) t]
      have hdeg := Polynomial.mem_degreeLT.mp hq
      rw [q.degree_eq_natDegree hq0] at hdeg
      exact (q.as_sum_range' t (WithBot.coe_lt_coe.mp hdeg)).trans
        (Finset.sum_congr rfl fun k _ ↦ C_mul_X_pow_eq_monomial.symm)
  conv_rhs => rw [hq_eq, aeval_one_sub_X_mul_sum_toEuclideanLin]
  exact norm_ctaResidualStep_le_sum H t r (fun i ↦ q.coeff (i : ℕ))

/-- Adding a vector `r₀` in `ker H` leaves `ctaKrylovMatrix H` unchanged. -/
theorem ctaKrylovMatrix_add_left_of_toEuclideanLin_eq_zero {H : Matrix m m ℝ}
    {r₀ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0)
    (r₁ : EuclideanSpace ℝ m) (t : ℕ) :
    ctaKrylovMatrix H (r₀ + r₁) t = ctaKrylovMatrix H r₁ t := by
  have hr₀_mul : H *ᵥ r₀.ofLp = 0 := congrArg (WithLp.ofLp (p := 2)) hr₀
  ext i j
  rw [ctaKrylovMatrix_apply, ctaKrylovMatrix_apply, WithLp.ofLp_add, mulVec_add,
    pow_succ, ← mulVec_mulVec, hr₀_mul, mulVec_zero, zero_add]

/-- **Kernel-shift invariance of `ctaAlpha` for symmetric `H`.** If `H` is symmetric and
`H.toEuclideanLin r₀ = 0`, then `ctaAlpha H (r₀ + r₁) t = ctaAlpha H r₁ t`. -/
theorem ctaAlpha_add_left_of_toEuclideanLin_eq_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0)
    (r₁ : EuclideanSpace ℝ m) (t : ℕ) :
    ctaAlpha H (r₀ + r₁) t = ctaAlpha H r₁ t := by
  rw [ctaAlpha_def, ctaAlpha_def, ctaKrylovMatrix_add_left_of_toEuclideanLin_eq_zero hr₀, map_add]
  set B₁ := ctaKrylovMatrix H r₁ t
  have hB₁_r₀ : B₁ᵀ.toEuclideanLin r₀ = 0 := by
    ext j
    change (B₁ᵀ *ᵥ r₀.ofLp) j = 0
    have hj_symm : (H ^ ((j : ℕ) + 1))ᵀ = H ^ ((j : ℕ) + 1) := (isSymm_pow_real hH _).eq
    have hr₀_mul : H *ᵥ r₀.ofLp = 0 := congrArg (WithLp.ofLp (p := 2)) hr₀
    calc (B₁ᵀ *ᵥ r₀.ofLp) j
        = dotProduct ((H ^ ((j : ℕ) + 1)) *ᵥ r₁.ofLp) r₀.ofLp := rfl
      _ = dotProduct r₁.ofLp ((H ^ ((j : ℕ) + 1)) *ᵥ r₀.ofLp) := by
            rw [dotProduct_mulVec_left, hj_symm]
      _ = 0 := by rw [pow_succ, ← mulVec_mulVec, hr₀_mul, mulVec_zero, dotProduct_zero]
  have hpinv_fac : B₁.pinv = (B₁.pinv * B₁.pinvᵀ) * B₁ᵀ := by
    have hHerm : (B₁ * B₁.pinv)ᵀ = B₁ * B₁.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B₁).eq
    calc B₁.pinv
        = B₁.pinv * (B₁ * B₁.pinv) := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
      _ = B₁.pinv * (B₁ * B₁.pinv)ᵀ := by rw [hHerm]
      _ = (B₁.pinv * B₁.pinvᵀ) * B₁ᵀ := by rw [transpose_mul, Matrix.mul_assoc]
  have hpinv_r₀ : B₁.pinv.toEuclideanLin r₀ = 0 := by
    rw [hpinv_fac, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
      show toLpLin 2 2 B₁ᵀ r₀ = B₁ᵀ.toEuclideanLin r₀ from rfl, hB₁_r₀, map_zero]
  rw [hpinv_r₀, zero_add]

/-- **Kernel-shift equivariance of `F_t` for symmetric `H`.** If `H` is symmetric and
`H.toEuclideanLin r₀ = 0`, then $F_t(r_0 + r_1) = r_0 + F_t(r_1)$ for every `r₁`. -/
theorem ctaResidualStep_add_left_of_toEuclideanLin_eq_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0)
    (r₁ : EuclideanSpace ℝ m) (t : ℕ) :
    ctaResidualStep H t (r₀ + r₁) = r₀ + ctaResidualStep H t r₁ := by
  rw [ctaResidualStep_def, ctaResidualStep_def,
    ctaKrylovMatrix_add_left_of_toEuclideanLin_eq_zero hr₀,
    ctaAlpha_add_left_of_toEuclideanLin_eq_zero hH hr₀, add_sub_assoc]

/-- If `H` is symmetric and `H.toEuclideanLin r₀ = 0`, then `r₀` is orthogonal to every vector in
`LinearMap.range H.toEuclideanLin`. -/
theorem inner_eq_zero_of_toEuclideanLin_eq_zero_of_mem_range {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ r₁ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0)
    (hr₁ : r₁ ∈ LinearMap.range H.toEuclideanLin) : ⟪r₀, r₁⟫_ℝ = 0 := by
  rcases hr₁ with ⟨z, rfl⟩
  have hH_herm : Hᴴ = H := by rw [conjTranspose_eq_transpose_of_trivial, hH.eq]
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hH_herm, hr₀,
    inner_zero_left]

/-- **Orthogonal kernel-range Pythagorean splitting for `F_t`.** If `H` is symmetric,
`H.toEuclideanLin r₀ = 0`, and `⟪r₀, r₁⟫_ℝ = 0`, then
$\|F_t(r_0 + r_1)\|^2 = \|r_0\|^2 + \|F_t(r_1)\|^2$. -/
theorem norm_ctaResidualStep_add_sq_of_toEuclideanLin_eq_zero {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ r₁ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0) (horth : ⟪r₀, r₁⟫_ℝ = 0)
    (t : ℕ) :
    ‖ctaResidualStep H t (r₀ + r₁)‖ ^ 2 = ‖r₀‖ ^ 2 + ‖ctaResidualStep H t r₁‖ ^ 2 := by
  have horth_step : ⟪r₀, ctaResidualStep H t r₁⟫_ℝ = 0 := by
    rw [ctaResidualStep_eq_sub_sum, inner_sub_right, horth, zero_sub, neg_eq_zero, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right]
    have hmem : (H ^ ((i : ℕ) + 1)).toEuclideanLin r₁ ∈ LinearMap.range H.toEuclideanLin :=
      ⟨(H ^ (i : ℕ)).toEuclideanLin r₁, by
        rw [pow_succ', toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]⟩
    rw [inner_eq_zero_of_toEuclideanLin_eq_zero_of_mem_range hH hr₀ hmem, mul_zero]
  rw [ctaResidualStep_add_left_of_toEuclideanLin_eq_zero hH hr₀, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_real horth_step, ← sq, ← sq]

/-- Specialization of `norm_ctaResidualStep_add_sq_of_toEuclideanLin_eq_zero` when
`r₁ ∈ LinearMap.range H.toEuclideanLin`. -/
theorem norm_ctaResidualStep_add_sq_of_mem_range {H : Matrix m m ℝ} (hH : H.IsSymm)
    {r₀ r₁ : EuclideanSpace ℝ m} (hr₀ : H.toEuclideanLin r₀ = 0)
    (hr₁ : r₁ ∈ LinearMap.range H.toEuclideanLin) (t : ℕ) :
    ‖ctaResidualStep H t (r₀ + r₁)‖ ^ 2 = ‖r₀‖ ^ 2 + ‖ctaResidualStep H t r₁‖ ^ 2 :=
  norm_ctaResidualStep_add_sq_of_toEuclideanLin_eq_zero hH hr₀
    (inner_eq_zero_of_toEuclideanLin_eq_zero_of_mem_range hH hr₀ hr₁) t

/-- Canonical orthogonal decomposition $r = r_0 + r_1$ for symmetric `H` via `(1 - H * H.pinv)` and
`H * H.pinv`, where $H r_0 = 0$ and $r_1 \in \mathrm{range}(H)$. -/
theorem ker_range_decomp_of_isSymm {H : Matrix m m ℝ} (hH : H.IsSymm) (r : EuclideanSpace ℝ m) :
    let r₀ := (1 - H * H.pinv).toEuclideanLin r
    let r₁ := (H * H.pinv).toEuclideanLin r
    r = r₀ + r₁ ∧ H.toEuclideanLin r₀ = 0 ∧ r₁ ∈ LinearMap.range H.toEuclideanLin ∧
      ⟪r₀, r₁⟫_ℝ = 0 := by
  dsimp only
  have hH_herm : Hᴴ = H := by rw [conjTranspose_eq_transpose_of_trivial, hH.eq]
  have hpinv_symm : H.pinvᵀ = H.pinv := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← pinv_conjTranspose, hH_herm]
  have hcomm : H * H.pinv = H.pinv * H := by
    have hHerm : (H * H.pinv)ᵀ = H * H.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv H).eq
    calc H * H.pinv = (H * H.pinv)ᵀ := hHerm.symm
      _ = H.pinvᵀ * Hᵀ := transpose_mul H H.pinv
      _ = H.pinv * H := by rw [hpinv_symm, hH.eq]
  have hker : H * (1 - H * H.pinv) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hcomm, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
  have hr₀ : H.toEuclideanLin ((1 - H * H.pinv).toEuclideanLin r) = 0 := by
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hker, map_zero,
      LinearMap.zero_apply]
  have hr₁ : (H * H.pinv).toEuclideanLin r ∈ LinearMap.range H.toEuclideanLin :=
    ⟨H.pinv.toEuclideanLin r, by rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]⟩
  refine ⟨?_, hr₀, hr₁, inner_eq_zero_of_toEuclideanLin_eq_zero_of_mem_range hH hr₀ hr₁⟩
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_add]
  change r.ofLp = (1 - H * H.pinv) *ᵥ r.ofLp + (H * H.pinv) *ᵥ r.ofLp
  rw [sub_mulVec, one_mulVec, sub_add_cancel]

end ResidualOperator

end Papers.arxiv_2304_12168
