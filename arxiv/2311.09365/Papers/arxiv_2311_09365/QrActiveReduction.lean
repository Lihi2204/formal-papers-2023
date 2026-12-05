module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Papers.arxiv_2311_09365.CoreProjection

import Mathlib.Algebra.Order.Star.Real

/-!
# QR Active-Column Block Reduction for Semidefinite Ray Projection

This module formalizes the Gram–Schmidt QR active-column reduction of `[K_nc  D]` from
Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes* (`arXiv:2311.09365v1`,
Section 3, `\eqref{decompx}`, `\eqref{decompd}`, `\eqref{decompd2}`, and `\eqref{eq9}`),
strictly inside `namespace Papers.arxiv_2311_09365`:
- Constructing `[K  D] = Q * R` via Gram–Schmidt orthonormalization with null rows of `R`
  marking dependent columns of `D`.
- Extracting the orthonormal active columns `N : Matrix (Fin n) (QrActiveIdx K D) ℝ` satisfying
  `Nᵀ * N = 1` and `Kᵀ * N = 0`, and proving `IsEmpty (QrActiveIdx K D) ↔ range D ≤ range K`.
- Reducing `D = [K  Q_res] * C` (`\eqref{eq9}`) to `D = [K  N] * CBar` and solving
  `D_{c+m} * [K  N]ᵀ = CBar` with symmetric `D_{c+m} = projBlockD F G E`.
- Connecting the QR active-column reduction directly to the canonical core-`LDLT` factorization
  `X = L diag(p) Lᵀ`.

## Main declarations

* `Papers.arxiv_2311_09365.qrInputCols`, `Papers.arxiv_2311_09365.qrQMat`,
  `Papers.arxiv_2311_09365.qrRMat`, `Papers.arxiv_2311_09365.QrActiveIdx`,
  `Papers.arxiv_2311_09365.qrActiveMatrix`, `Papers.arxiv_2311_09365.qrCMat`,
  `Papers.arxiv_2311_09365.qrCBar`, `Papers.arxiv_2311_09365.qrMidMatrix`,
  `Papers.arxiv_2311_09365.qrBlockF`, `Papers.arxiv_2311_09365.qrBlockG`,
  `Papers.arxiv_2311_09365.qrBlockE`: QR factors, active-column matrix `N`, reduced factors
  `C` and `CBar`, and reduced block matrix `D_{c+m}` with blocks `F, G, E`.
* `Papers.arxiv_2311_09365.colConcat_eq_qrQMat_mul_qrRMat`,
  `Papers.arxiv_2311_09365.qrActiveMatrix_transpose_mul_self`,
  `Papers.arxiv_2311_09365.transpose_mul_qrActiveMatrix_eq_zero`,
  `Papers.arxiv_2311_09365.isEmpty_qrActiveIdx_iff_range_le`,
  `Papers.arxiv_2311_09365.eq_colConcat_mul_projBlockD_mul_transpose`: QR factorization,
  orthogonality, Case B detection (`m = 0`), and exact block congruence decomposition.
* `Papers.arxiv_2311_09365.ldltCoreFactorFin`, `Papers.arxiv_2311_09365.LdltCoreQrActiveIdx`,
  `Papers.arxiv_2311_09365.ldltCoreQrActive`, `Papers.arxiv_2311_09365.ldltCoreQrBlockF`,
  `Papers.arxiv_2311_09365.ldltCoreQrBlockG`, `Papers.arxiv_2311_09365.ldltCoreQrBlockE`,
  `Papers.arxiv_2311_09365.isEmpty_ldltCoreQrActiveIdx_iff_inColumnImage`,
  `Papers.arxiv_2311_09365.ldltCoreQr_decomp`: canonical core-`LDLT` QR block decomposition.

## Source correspondence

* Section 3, QR active-column reduction (`\eqref{decompx}`–`\eqref{eq9}`):
  `qrInputCols`, `qrQMat`, `qrRMat`, `colConcat_eq_qrQMat_mul_qrRMat`, `qrQCore`, `qrRCore`,
  `QrActiveIdx`, `mem_qrActiveIdx_iff_row_ne_zero`, `qrActiveMatrix`,
  `qrActiveMatrix_transpose_mul_self`, `transpose_mul_qrActiveMatrix_eq_zero`,
  `qrCMat`, `qrCBar`, `eq_colConcat_mul_qrCBar`, `isEmpty_qrActiveIdx_iff_range_le`,
  `qrMidMatrix`, `qrMidMatrix_mul_transpose`, `eq_colConcat_mul_projBlockD_mul_transpose`,
  `isEmpty_ldltCoreQrActiveIdx_iff_inColumnImage`, `ldltCoreQr_decomp`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### 1. Gram–Schmidt QR factorization and active-column extraction for `[K  D]` -/

section GeneralQr

variable {n c p : ℕ}

/-- Column vectors of `[K  D]` in `EuclideanSpace ℝ (Fin n)` ordered by `Fin (c + p)`. -/
noncomputable def qrInputCols (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Fin (c + p) → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ colConcat K D i (finSumFinEquiv.symm j))

theorem qrInputCols_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrInputCols K D = fun j ↦ WithLp.toLp 2 (fun i ↦ colConcat K D i (finSumFinEquiv.symm j)) :=
  rfl

@[simp, grind =] theorem qrInputCols_castAdd (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin c) (i : Fin n) :
    (qrInputCols K D (Fin.castAdd p j)).ofLp i = K i j := by
  simp [qrInputCols]

@[simp, grind =] theorem qrInputCols_natAdd (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (i : Fin n) :
    (qrInputCols K D (Fin.natAdd c j)).ofLp i = D i j := by
  simp [qrInputCols]

/-- Orthonormalized Gram–Schmidt factor `Q : Matrix (Fin n) (Fin (c + p)) ℝ` with zero columns at
dependent Gram–Schmidt positions. -/
noncomputable def qrQMat (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (c + p)) ℝ :=
  Matrix.of fun i r ↦ (InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r).ofLp i

theorem qrQMat_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrQMat K D = Matrix.of fun i r ↦
      (InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r).ofLp i := rfl

@[simp, grind =] theorem qrQMat_apply (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (r : Fin (c + p)) :
    qrQMat K D i r = (InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r).ofLp i := rfl

/-- Upper-triangular Gram–Schmidt factor `R : Matrix (Fin (c + p)) (Fin (c + p)) ℝ` with null rows
for dependent Gram–Schmidt steps. -/
noncomputable def qrRMat (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (c + p)) (Fin (c + p)) ℝ :=
  Matrix.of fun r j ↦
    if InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) r = 0 then 0
    else if r ≤ j then ⟪InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r,
      qrInputCols K D j⟫_ℝ else 0

theorem qrRMat_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrRMat K D = Matrix.of fun r j ↦
      if InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) r = 0 then 0
      else if r ≤ j then ⟪InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r,
        qrInputCols K D j⟫_ℝ else 0 := rfl

/-- `qrRMat K D` is upper triangular (`qrRMat K D r j = 0` whenever `j < r`). -/
theorem isUpperTriangular_qrRMat (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    (qrRMat K D).IsUpperTriangular := by
  intro r j hj
  have hnot : ¬ r ≤ j := not_le.mpr hj
  rw [qrRMat_def, Matrix.of_apply]
  simp [hnot]

private lemma gramSchmidt_mul_normed_eq_smul (f : Fin (c + p) → EuclideanSpace ℝ (Fin n))
    (r j : Fin (c + p)) (hr : InnerProductSpace.gramSchmidt ℝ f r ≠ 0) :
    ⟪InnerProductSpace.gramSchmidtNormed ℝ f r, f j⟫_ℝ •
        InnerProductSpace.gramSchmidtNormed ℝ f r =
      (⟪InnerProductSpace.gramSchmidt ℝ f r, f j⟫_ℝ /
          ‖InnerProductSpace.gramSchmidt ℝ f r‖ ^ 2) •
        InnerProductSpace.gramSchmidt ℝ f r := by
  have hn : ‖InnerProductSpace.gramSchmidt ℝ f r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  simp only [InnerProductSpace.gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real,
    RCLike.ofReal_real_eq_id, id_eq, smul_smul]
  congr 1
  field_simp [hn]

private lemma inner_gramSchmidtNormed_self (f : Fin (c + p) → EuclideanSpace ℝ (Fin n))
    (j : Fin (c + p)) (hj : InnerProductSpace.gramSchmidt ℝ f j ≠ 0) :
    ⟪InnerProductSpace.gramSchmidtNormed ℝ f j, f j⟫_ℝ =
      ‖InnerProductSpace.gramSchmidt ℝ f j‖ := by
  let g := InnerProductSpace.gramSchmidt ℝ f
  have hdef : f j = g j + ∑ i ∈ Finset.Iio j, (ℝ ∙ g i).starProjection (f j) :=
    InnerProductSpace.gramSchmidt_def' ℝ f j
  have horth : ⟪g j, ∑ i ∈ Finset.Iio j, (ℝ ∙ g i).starProjection (f j)⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Submodule.starProjection_singleton, inner_smul_right]
    have hgi : ⟪g j, g i⟫_ℝ = 0 :=
      InnerProductSpace.gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hi).ne'
    simp [hgi]
  have hinner : ⟪g j, f j⟫_ℝ = ‖g j‖ ^ 2 := by
    conv_lhs => rw [hdef]
    rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
  have hn : ‖g j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
  simp only [InnerProductSpace.gramSchmidtNormed, g, inner_smul_left, RCLike.conj_to_real,
    RCLike.ofReal_real_eq_id, id_eq, hinner]
  field_simp [hn]

/-- Exact column-space identity `[K  D] = Q * R` (reindexed by `finSumFinEquiv`). -/
theorem colConcat_eq_qrQMat_mul_qrRMat_submatrix (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) :
    (colConcat K D).submatrix id finSumFinEquiv.symm = qrQMat K D * qrRMat K D := by
  let f := qrInputCols K D
  let g := InnerProductSpace.gramSchmidt ℝ f
  let q := InnerProductSpace.gramSchmidtNormed ℝ f
  ext i j
  have hvec : f j = ∑ r : Fin (c + p), qrRMat K D r j • q r := by
    have hsplit : ∑ r : Fin (c + p), qrRMat K D r j • q r =
        qrRMat K D j j • q j + ∑ r ∈ Finset.Iio j, qrRMat K D r j • q r := by
      have hsub : Finset.Iic j = insert j (Finset.Iio j) := by
        ext r; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; omega
      have hzero : ∀ r ∈ Finset.univ, r ∉ Finset.Iic j → qrRMat K D r j • q r = 0 := by
        intro r _ hr
        have hlt : j < r := not_le.mp (by simpa using hr)
        simp [qrRMat, not_le.mpr hlt]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic j)) hzero, hsub,
        Finset.sum_insert (by simp)]
    have hdiag : qrRMat K D j j • q j = g j := by
      by_cases hj : g j = 0
      · simp [qrRMat, f, g, hj]
      · have hnorm := inner_gramSchmidtNormed_self f j hj
        have hn : ‖g j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
        simp only [qrRMat, f, g, hj, ↓reduceIte, le_rfl, Matrix.of_apply]
        rw [hnorm]
        simp only [q, InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq,
          smul_smul]
        rw [mul_inv_cancel₀ hn, one_smul]
    have hlt : ∑ r ∈ Finset.Iio j, qrRMat K D r j • q r =
        ∑ r ∈ Finset.Iio j, (⟪g r, f j⟫_ℝ / ‖g r‖ ^ 2) • g r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ j := (Finset.mem_Iio.mp hr).le
      by_cases hgr : g r = 0
      · simp [qrRMat, f, g, hgr]
      · simp only [qrRMat, f, g, q, hgr, ↓reduceIte, hrle, Matrix.of_apply]
        exact gramSchmidt_mul_normed_eq_smul f r j hgr
    rw [hsplit, hdiag, hlt]
    simpa [f, g] using InnerProductSpace.gramSchmidt_def'' ℝ f j
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hvec
  simpa [qrInputCols, f, q, qrQMat, Matrix.mul_apply, mul_comm] using hi

/-- Exact horizontal block QR decomposition `[K  D] = (qrQMat K D) * (qrRMat K D).submatrix id
finSumFinEquiv`. -/
theorem colConcat_eq_qrQMat_mul_qrRMat (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) :
    colConcat K D = qrQMat K D * (qrRMat K D).submatrix id finSumFinEquiv := by
  ext i s
  have h := congrFun (congrFun (colConcat_eq_qrQMat_mul_qrRMat_submatrix K D) i)
    (finSumFinEquiv s)
  simpa [submatrix_apply, Matrix.mul_apply] using h

private lemma gramSchmidt_ne_zero_castAdd_of_injective {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin p) ℝ) (j : Fin c) :
    InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) (Fin.castAdd p j) ≠ 0 := by
  refine InnerProductSpace.gramSchmidt_ne_zero_coe (Fin.castAdd p j) ?_
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hsum : (∑ r : Set.Iic (Fin.castAdd p j),
      a r • (qrInputCols K D r.1).ofLp) = 0 := by
    simpa using congrArg WithLp.ofLp ha
  let w : Fin c → ℝ := fun u ↦
    if hu : Fin.castAdd p u ≤ Fin.castAdd p j then a ⟨Fin.castAdd p u, hu⟩ else 0
  have hKw : K *ᵥ w = 0 := by
    ext row
    have hrow := congrFun hsum row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow ⊢
    rw [← hrow]
    let e : {u : Fin c // Fin.castAdd p u ≤ Fin.castAdd p j} ≃
        Set.Iic (Fin.castAdd p j) :=
      { toFun := fun u ↦ ⟨Fin.castAdd p u.1, u.2⟩
        invFun := fun r ↦
          ⟨⟨r.1.1, Nat.lt_of_le_of_lt (Fin.le_def.mp (Set.mem_Iic.mp r.2)) (Fin.isLt j)⟩,
            by simpa [Fin.le_def] using Set.mem_Iic.mp r.2⟩
        left_inv := fun u ↦ by ext; rfl
        right_inv := fun r ↦ by ext; rfl }
    calc (K *ᵥ w) row
        = ∑ u : Fin c, w u * K row u := by simp [mulVec, dotProduct, mul_comm]
      _ = ∑ u : {u : Fin c // Fin.castAdd p u ≤ Fin.castAdd p j},
            a ⟨Fin.castAdd p u.1, u.2⟩ * K row u.1 := by
          symm
          refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
            (fun u hu ↦ ?_) (fun u ↦ ?_)
          · have hnot : ¬ Fin.castAdd p u ≤ Fin.castAdd p j :=
              fun hle ↦ hu ⟨⟨u, hle⟩, rfl⟩
            simp [w, hnot]
          · simp [w, u.2]
      _ = ∑ r : Set.Iic (Fin.castAdd p j), a r * (qrInputCols K D r.1).ofLp row := by
          refine Fintype.sum_equiv e _ _ fun u ↦ ?_
          simp [e]
  have hw0 : w = 0 := hK (by simpa using hKw)
  have hi_le : i.1 ≤ Fin.castAdd p j := Set.mem_Iic.mp i.2
  have hi_lt : i.1.1 < c := Nat.lt_of_le_of_lt (Fin.le_def.mp hi_le) (Fin.isLt j)
  have hlt : Fin.castAdd p ⟨i.1.1, hi_lt⟩ ≤ Fin.castAdd p j := hi_le
  have hwi := congrFun hw0 ⟨i.1.1, hi_lt⟩
  simp only [w, hlt, ↓reduceDIte, Pi.zero_apply] at hwi
  convert hwi using 2
  ext; rfl

/-- First `c` orthonormal columns `Q_nc : Matrix (Fin n) (Fin c) ℝ` spanning the columns of `K`. -/
noncomputable def qrQCore (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  (qrQMat K D).submatrix id (Fin.castAdd p)

theorem qrQCore_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrQCore K D = (qrQMat K D).submatrix id (Fin.castAdd p) := rfl

/-- Top-left `c × c` upper-triangular block `R_cc` satisfying `K = Q_nc * R_cc`. -/
noncomputable def qrRCore (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (qrRMat K D).submatrix (Fin.castAdd p) (Fin.castAdd p)

theorem qrRCore_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrRCore K D = (qrRMat K D).submatrix (Fin.castAdd p) (Fin.castAdd p) := rfl

/-- `qrRCore K D` is upper triangular. -/
theorem isUpperTriangular_qrRCore (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    (qrRCore K D).IsUpperTriangular := by
  intro i j hij
  exact isUpperTriangular_qrRMat K D (Fin.lt_def.mpr (Fin.lt_def.mp hij))

/-- When `K.mulVec` is injective, every diagonal entry of `qrRCore K D` is strictly positive. -/
theorem qrRCore_diag_pos {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    (D : Matrix (Fin n) (Fin p) ℝ) (i : Fin c) : 0 < qrRCore K D i i := by
  have hne := gramSchmidt_ne_zero_castAdd_of_injective hK D i
  have hnorm := inner_gramSchmidtNormed_self (qrInputCols K D) (Fin.castAdd p i) hne
  rw [qrRCore_def, submatrix_apply, qrRMat_def, Matrix.of_apply]
  simp only [hne, ↓reduceIte, le_rfl]
  rw [hnorm]
  exact norm_pos_iff.mpr hne

/-- When `K.mulVec` is injective, `qrRCore K D` has a unit determinant. -/
theorem isUnit_det_qrRCore {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    (D : Matrix (Fin n) (Fin p) ℝ) : IsUnit (qrRCore K D).det := by
  rw [isUnit_iff_ne_zero, ← det_transpose,
    det_of_isLowerTriangular _ (isUpperTriangular_qrRCore K D).transpose]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (qrRCore_diag_pos hK D i).ne'

/-- Subtype of active columns `i : Fin p` of `D` whose Gram–Schmidt projection orthogonal to the
first `c + i` columns of `[K  D]` is nonzero. -/
abbrev QrActiveIdx (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) : Type :=
  {i : Fin p // InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) (Fin.natAdd c i) ≠ 0}

theorem qrActiveIdx_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    QrActiveIdx K D =
      {i : Fin p // InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) (Fin.natAdd c i) ≠ 0} :=
  rfl

/-- An index `i : Fin p` belongs to `QrActiveIdx K D` iff row `c + i` of `qrRMat K D` is nonzero. -/
theorem mem_qrActiveIdx_iff_row_ne_zero (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) :
    InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) (Fin.natAdd c i) ≠ 0 ↔
      ∃ j : Fin (c + p), qrRMat K D (Fin.natAdd c i) j ≠ 0 := by
  refine ⟨fun hne ↦ ⟨Fin.natAdd c i, ?_⟩, fun ⟨j, hj⟩ heq ↦ ?_⟩
  · have hnorm := inner_gramSchmidtNormed_self (qrInputCols K D) (Fin.natAdd c i) hne
    rw [qrRMat_def, Matrix.of_apply]
    simp only [hne, ↓reduceIte, le_rfl]
    rw [hnorm]
    exact norm_ne_zero_iff.mpr hne
  · simp [qrRMat, heq] at hj

/-- Matrix `N : Matrix (Fin n) (QrActiveIdx K D) ℝ` of orthonormal active QR columns. -/
noncomputable def qrActiveMatrix (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (QrActiveIdx K D) ℝ :=
  Matrix.of fun i j ↦ qrQMat K D i (Fin.natAdd c j.1)

theorem qrActiveMatrix_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrActiveMatrix K D = Matrix.of fun i j ↦ qrQMat K D i (Fin.natAdd c j.1) := rfl

@[simp, grind =] theorem qrActiveMatrix_apply (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : QrActiveIdx K D) :
    qrActiveMatrix K D i j =
      (InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) (Fin.natAdd c j.1)).ofLp i :=
  rfl

private lemma qrQMat_col_dotProduct (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ)
    {r s : Fin (c + p)} (hr : InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) r ≠ 0)
    (hs : InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) s ≠ 0) :
    (fun i ↦ qrQMat K D i r) ⬝ᵥ (fun i ↦ qrQMat K D i s) = if r = s then 1 else 0 := by
  have hinner : (fun i ↦ qrQMat K D i r) ⬝ᵥ (fun i ↦ qrQMat K D i s) =
      ⟪InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r,
        InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) s⟫_ℝ := by
    simp [qrQMat, dotProduct, PiLp.inner_apply, mul_comm]
  rw [hinner]
  have hnr : InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) r ≠ 0 := by
    simpa [InnerProductSpace.gramSchmidtNormed, norm_eq_zero] using hr
  have hns : InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) s ≠ 0 := by
    simpa [InnerProductSpace.gramSchmidtNormed, norm_eq_zero] using hs
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) (qrInputCols K D)
  by_cases hrs : r = s
  · have h1 : ‖InnerProductSpace.gramSchmidtNormed ℝ (qrInputCols K D) s‖ = 1 := horth.1 ⟨s, hns⟩
    simp only [hrs, ↓reduceIte]
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  · simp only [hrs, ↓reduceIte]
    exact horth.2 (i := ⟨r, hnr⟩) (j := ⟨s, hns⟩) (fun h ↦ hrs (congrArg Subtype.val h))

/-- Columns of `qrQCore K D` are orthonormal when `K.mulVec` is injective. -/
theorem qrQCore_transpose_mul_self {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    (D : Matrix (Fin n) (Fin p) ℝ) : (qrQCore K D)ᵀ * qrQCore K D = 1 := by
  ext i j
  have hi := gramSchmidt_ne_zero_castAdd_of_injective hK D i
  have hj := gramSchmidt_ne_zero_castAdd_of_injective hK D j
  have hdot := qrQMat_col_dotProduct K D hi hj
  rw [Matrix.mul_apply]
  change (fun k ↦ qrQMat K D k (Fin.castAdd p i)) ⬝ᵥ
    (fun k ↦ qrQMat K D k (Fin.castAdd p j)) = (1 : Matrix (Fin c) (Fin c) ℝ) i j
  rw [hdot]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Columns of `qrActiveMatrix K D` are orthonormal: `Nᵀ * N = 1`. -/
theorem qrActiveMatrix_transpose_mul_self (K : Matrix (Fin n) (Fin c) ℝ)
    (D : Matrix (Fin n) (Fin p) ℝ) : (qrActiveMatrix K D)ᵀ * qrActiveMatrix K D = 1 := by
  ext i j
  have hdot := qrQMat_col_dotProduct K D i.2 j.2
  have hiff : Fin.natAdd c i.1 = Fin.natAdd c j.1 ↔ i = j := by
    refine ⟨fun h ↦ Subtype.ext (Fin.ext ?_), fun h ↦ h ▸ rfl⟩
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    omega
  rw [Matrix.mul_apply]
  change (fun k ↦ qrQMat K D k (Fin.natAdd c i.1)) ⬝ᵥ
    (fun k ↦ qrQMat K D k (Fin.natAdd c j.1)) =
      (1 : Matrix (QrActiveIdx K D) (QrActiveIdx K D) ℝ) i j
  rw [hdot]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Fin.natAdd c i.1 ≠ Fin.natAdd c j.1 := fun h ↦ hij (hiff.mp h)
    simp [hij, hne]

/-- `qrQCore K D` and `qrActiveMatrix K D` have orthogonal columns: `Q_ncᵀ * N = 0`. -/
theorem qrQCore_transpose_mul_qrActiveMatrix {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin p) ℝ) :
    (qrQCore K D)ᵀ * qrActiveMatrix K D = 0 := by
  ext i j
  have hi := gramSchmidt_ne_zero_castAdd_of_injective hK D i
  have hdot := qrQMat_col_dotProduct K D hi j.2
  have hne : Fin.castAdd p i ≠ Fin.natAdd c j.1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Matrix.mul_apply]
  change (fun k ↦ qrQMat K D k (Fin.castAdd p i)) ⬝ᵥ
    (fun k ↦ qrQMat K D k (Fin.natAdd c j.1)) = 0
  rw [hdot]
  simp [hne]

/-- Exact factorization `K = qrQCore K D * qrRCore K D`. -/
theorem eq_qrQCore_mul_qrRCore (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    K = qrQCore K D * qrRCore K D := by
  ext i j
  have h : K i j = ∑ r : Fin (c + p), qrQMat K D i r * qrRMat K D r (Fin.castAdd p j) := by
    simpa [colConcat_apply_inl, Matrix.mul_apply, submatrix_apply, finSumFinEquiv_apply_left]
      using congrFun (congrFun (colConcat_eq_qrQMat_mul_qrRMat K D) i) (Sum.inl j)
  have hsum : ∑ r : Fin (c + p), qrQMat K D i r * qrRMat K D r (Fin.castAdd p j) =
      (∑ x : Fin c, qrQMat K D i (Fin.castAdd p x) *
        qrRMat K D (Fin.castAdd p x) (Fin.castAdd p j)) +
      (∑ x : Fin p, qrQMat K D i (Fin.natAdd c x) *
        qrRMat K D (Fin.natAdd c x) (Fin.castAdd p j)) := by
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun x : Fin c ⊕ Fin p ↦ qrQMat K D i (finSumFinEquiv x) *
        qrRMat K D (finSumFinEquiv x) (Fin.castAdd p j))
      (fun r : Fin (c + p) ↦ qrQMat K D i r * qrRMat K D r (Fin.castAdd p j))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have htail : ∑ x : Fin p,
      qrQMat K D i (Fin.natAdd c x) * qrRMat K D (Fin.natAdd c x) (Fin.castAdd p j) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hlt : Fin.castAdd p j < Fin.natAdd c x := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    have hzero : qrRMat K D (Fin.natAdd c x) (Fin.castAdd p j) = 0 :=
      isUpperTriangular_qrRMat K D hlt
    rw [hzero, mul_zero]
  rw [h, hsum, htail, add_zero, Matrix.mul_apply]
  rfl

/-- Columns of `K` and active columns `N` are orthogonal: `Kᵀ * N = 0`. -/
theorem transpose_mul_qrActiveMatrix_eq_zero {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin p) ℝ) :
    Kᵀ * qrActiveMatrix K D = 0 := by
  calc Kᵀ * qrActiveMatrix K D
      = (qrQCore K D * qrRCore K D)ᵀ * qrActiveMatrix K D := by
        rw [← eq_qrQCore_mul_qrRCore]
    _ = (qrRCore K D)ᵀ * ((qrQCore K D)ᵀ * qrActiveMatrix K D) := by
        rw [transpose_mul, Matrix.mul_assoc]
    _ = 0 := by
        rw [qrQCore_transpose_mul_qrActiveMatrix hK D, Matrix.mul_zero]

/-- Combined matrix `[K  N]` has injective `mulVec` when `K.mulVec` is injective. -/
theorem mulVec_injective_colConcat_qrActive {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin p) ℝ) :
    Function.Injective (colConcat K (qrActiveMatrix K D)).mulVec :=
  mulVec_injective_colConcat hK (qrActiveMatrix_transpose_mul_self K D)
    (transpose_mul_qrActiveMatrix_eq_zero hK D)

/-- Intermediate factor `C` from `\eqref{eq9}`: top `c` rows `(R_cc)⁻¹ * R₁₂` and bottom `p`
rows `R₂₂`. -/
noncomputable def qrCMat (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin c ⊕ Fin p) (Fin p) ℝ :=
  Matrix.of fun r j ↦ Sum.elim
    (fun r₀ ↦ ((qrRCore K D)⁻¹ *
      (qrRMat K D).submatrix (Fin.castAdd p) (Fin.natAdd c)) r₀ j)
    (fun r₁ ↦ qrRMat K D (Fin.natAdd c r₁) (Fin.natAdd c j)) r

theorem qrCMat_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrCMat K D = Matrix.of fun r j ↦ Sum.elim
      (fun r₀ ↦ ((qrRCore K D)⁻¹ *
        (qrRMat K D).submatrix (Fin.castAdd p) (Fin.natAdd c)) r₀ j)
      (fun r₁ ↦ qrRMat K D (Fin.natAdd c r₁) (Fin.natAdd c j)) r := rfl

/-- Reduced factor `CBar` obtained by dropping the null rows of `qrCMat K D` corresponding to
non-active columns of `D`. -/
noncomputable def qrCBar (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin c ⊕ QrActiveIdx K D) (Fin p) ℝ :=
  (qrCMat K D).submatrix (Sum.map id Subtype.val) id

theorem qrCBar_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin p) ℝ) :
    qrCBar K D = (qrCMat K D).submatrix (Sum.map id Subtype.val) id := rfl

/-- Right-factor identity `\eqref{eq9}`: `D = [K  Q_res] * C`. -/
theorem eq_colConcat_qrQRes_mul_qrCMat {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin p) ℝ) :
    D = colConcat K ((qrQMat K D).submatrix id (Fin.natAdd c)) * qrCMat K D := by
  have hQnc : qrQCore K D = K * (qrRCore K D)⁻¹ := by
    calc qrQCore K D = qrQCore K D * (qrRCore K D * (qrRCore K D)⁻¹) := by
          rw [mul_nonsing_inv _ (isUnit_det_qrRCore hK D), Matrix.mul_one]
      _ = K * (qrRCore K D)⁻¹ := by rw [← Matrix.mul_assoc, ← eq_qrQCore_mul_qrRCore]
  ext i j
  have h : D i j = ∑ r : Fin (c + p), qrQMat K D i r * qrRMat K D r (Fin.natAdd c j) := by
    simpa [colConcat_apply_inr, Matrix.mul_apply, submatrix_apply, finSumFinEquiv_apply_right]
      using congrFun (congrFun (colConcat_eq_qrQMat_mul_qrRMat K D) i) (Sum.inr j)
  have hsum : ∑ r : Fin (c + p), qrQMat K D i r * qrRMat K D r (Fin.natAdd c j) =
      (∑ u : Fin c, qrQMat K D i (Fin.castAdd p u) *
        qrRMat K D (Fin.castAdd p u) (Fin.natAdd c j)) +
      (∑ r₁ : Fin p, qrQMat K D i (Fin.natAdd c r₁) *
        qrRMat K D (Fin.natAdd c r₁) (Fin.natAdd c j)) := by
    rw [← Fintype.sum_equiv finSumFinEquiv
      (fun x : Fin c ⊕ Fin p ↦ qrQMat K D i (finSumFinEquiv x) *
        qrRMat K D (finSumFinEquiv x) (Fin.natAdd c j))
      (fun r : Fin (c + p) ↦ qrQMat K D i r * qrRMat K D r (Fin.natAdd c j))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [h, hsum, Matrix.mul_apply, Fintype.sum_sum_type]
  congr 1
  · calc ∑ u : Fin c, qrQMat K D i (Fin.castAdd p u) *
          qrRMat K D (Fin.castAdd p u) (Fin.natAdd c j)
        = ∑ u : Fin c, (K * (qrRCore K D)⁻¹) i u *
            (qrRMat K D).submatrix (Fin.castAdd p) (Fin.natAdd c) u j := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hq : (K * (qrRCore K D)⁻¹) i u = qrQMat K D i (Fin.castAdd p u) :=
            congrFun (congrFun hQnc.symm i) u
          simp [hq]
      _ = ∑ u : Fin c, ∑ r₀ : Fin c, K i r₀ * (qrRCore K D)⁻¹ r₀ u *
            (qrRMat K D).submatrix (Fin.castAdd p) (Fin.natAdd c) u j := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ r₀ : Fin c, K i r₀ * qrCMat K D (Sum.inl r₀) j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
          simp only [qrCMat, Matrix.of_apply, Sum.elim_inl, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Active-column reduction `D = [K  N] * CBar`. -/
theorem eq_colConcat_mul_qrCBar {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    (D : Matrix (Fin n) (Fin p) ℝ) :
    D = colConcat K (qrActiveMatrix K D) * qrCBar K D := by
  conv_lhs => rw [eq_colConcat_qrQRes_mul_qrCMat hK D]
  ext i j
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  symm
  refine Fintype.sum_of_injective (Subtype.val : QrActiveIdx K D → Fin p) Subtype.val_injective
    (fun x : QrActiveIdx K D ↦ qrActiveMatrix K D i x * qrCBar K D (Sum.inr x) j)
    (fun x : Fin p ↦ qrQMat K D i (Fin.natAdd c x) * qrCMat K D (Sum.inr x) j)
    (fun x hx ↦ ?_) (fun x ↦ ?_)
  · have hgs : InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) (Fin.natAdd c x) = 0 := by
      by_contra hne
      exact hx ⟨⟨x, hne⟩, rfl⟩
    simp [qrCMat, qrRMat, hgs]
  · simp [qrCBar, qrActiveMatrix]

/-- `[K  N]` and `[K  D]` have identical column spaces. -/
theorem range_colConcat_qrActive_eq {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin p) ℝ) :
    LinearMap.range (colConcat K (qrActiveMatrix K D)).mulVecLin =
      LinearMap.range (colConcat K D).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [mulVecLin_apply, colConcat_mulVec]
    have hK_mem : K *ᵥ (w ∘ Sum.inl) ∈ LinearMap.range (colConcat K D).mulVecLin :=
      ⟨Sum.elim (w ∘ Sum.inl) (0 : Fin p → ℝ), by simp [colConcat_mulVec]⟩
    have hN_sum : qrActiveMatrix K D *ᵥ (w ∘ Sum.inr) =
        ∑ j : QrActiveIdx K D, w (Sum.inr j) • fun i ↦ qrActiveMatrix K D i j := by
      ext i
      simp [mulVec, dotProduct, mul_comm]
    have hN_mem : qrActiveMatrix K D *ᵥ (w ∘ Sum.inr) ∈
        LinearMap.range (colConcat K D).mulVecLin := by
      rw [hN_sum]
      refine Submodule.sum_mem (LinearMap.range (colConcat K D).mulVecLin) fun j _ ↦
        Submodule.smul_mem (LinearMap.range (colConcat K D).mulVecLin) _ ?_
      let gj := InnerProductSpace.gramSchmidt ℝ (qrInputCols K D) (Fin.natAdd c j.1)
      have hmem_span : gj ∈ Submodule.span ℝ
          (Set.range (fun r : Fin (c + p) ↦ qrInputCols K D r)) := by
        have h1 : gj ∈ Submodule.span ℝ
            ((qrInputCols K D) '' Set.Iic (Fin.natAdd c j.1)) :=
          InnerProductSpace.gramSchmidt_mem_span ℝ (qrInputCols K D) (le_rfl : Fin.natAdd c j.1 ≤ _)
        exact Submodule.span_mono (Set.image_subset_range _ _) h1
      have hspan_eq : Submodule.span ℝ (Set.range (fun r : Fin (c + p) ↦ qrInputCols K D r)) =
          Submodule.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
            (LinearMap.range (colConcat K D).mulVecLin) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) ?_
        · rintro _ ⟨r, rfl⟩
          let er : Fin c ⊕ Fin p → ℝ :=
            @Pi.single (Fin c ⊕ Fin p) (fun _ ↦ ℝ) _ _ (finSumFinEquiv.symm r) 1
          refine ⟨colConcat K D *ᵥ er,
            LinearMap.mem_range_self (colConcat K D).mulVecLin er, ?_⟩
          ext i
          simp [qrInputCols, er, mulVec_single]
        · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
          have hu : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ((colConcat K D).mulVecLin u) =
              ∑ r : Fin (c + p), u (finSumFinEquiv.symm r) • qrInputCols K D r := by
            ext i
            simp only [WithLp.linearEquiv_symm_apply, mulVecLin_apply,
              WithLp.ofLp_sum, Finset.sum_apply]
            exact (Fintype.sum_equiv finSumFinEquiv.symm
              (fun r : Fin (c + p) ↦ u (finSumFinEquiv.symm r) *
                (qrInputCols K D r).ofLp i)
              (fun x : Fin c ⊕ Fin p ↦ colConcat K D i x * u x)
              (fun r ↦ mul_comm _ _)).symm
          change ↑((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ((colConcat K D).mulVecLin u)) ∈
            Submodule.span ℝ (Set.range (fun r : Fin (c + p) ↦ qrInputCols K D r))
          rw [hu]
          exact Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
      rw [hspan_eq] at hmem_span
      obtain ⟨v, hv_mem, hv_eq⟩ := hmem_span
      have hnorm : (fun i ↦ qrActiveMatrix K D i j) =
          ‖gj‖⁻¹ • ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) gj) := by
        ext i
        simp [qrActiveMatrix, InnerProductSpace.gramSchmidtNormed, gj]
      rw [hnorm, ← hv_eq]
      exact Submodule.smul_mem (LinearMap.range (colConcat K D).mulVecLin) _
        (by simpa using hv_mem)
    exact Submodule.add_mem (LinearMap.range (colConcat K D).mulVecLin) hK_mem hN_mem
  · rintro _ ⟨w, rfl⟩
    rw [mulVecLin_apply, colConcat_mulVec]
    have hD_eq : D *ᵥ (w ∘ Sum.inr) =
        colConcat K (qrActiveMatrix K D) *ᵥ (qrCBar K D *ᵥ (w ∘ Sum.inr)) := by
      rw [mulVec_mulVec, ← eq_colConcat_mul_qrCBar hK D]
    rw [hD_eq]
    refine ⟨Sum.elim (w ∘ Sum.inl) (0 : QrActiveIdx K D → ℝ) + qrCBar K D *ᵥ (w ∘ Sum.inr), ?_⟩
    rw [mulVecLin_apply, mulVec_add, colConcat_mulVec]
    simp

end GeneralQr

/-! ### 2. Square direction reduction `D = [K  N] * projBlockD F G E * [K  N]ᵀ` -/

section SquareD

variable {n c : ℕ}

/-- `QrActiveIdx K D` is empty iff every column of `D` lies in the column image of `K`. -/
theorem isEmpty_qrActiveIdx_iff_range_le {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) (D : Matrix (Fin n) (Fin n) ℝ) :
    IsEmpty (QrActiveIdx K D) ↔ LinearMap.range D.mulVecLin ≤ LinearMap.range K.mulVecLin := by
  refine ⟨fun hEmpty ↦ ?_, fun hle ↦ ?_⟩
  · rw [eq_colConcat_mul_qrCBar hK D]
    rintro _ ⟨v, rfl⟩
    let u := qrCBar K D *ᵥ v
    refine ⟨u ∘ Sum.inl, ?_⟩
    have hu : (colConcat K (qrActiveMatrix K D)) *ᵥ u = K *ᵥ (u ∘ Sum.inl) := by
      rw [colConcat_mulVec]
      have hzero : qrActiveMatrix K D *ᵥ (u ∘ Sum.inr) = 0 := by
        ext i; simp [mulVec, dotProduct]
      rw [hzero, add_zero]
    calc K.mulVecLin (u ∘ Sum.inl) = K *ᵥ (u ∘ Sum.inl) := rfl
      _ = colConcat K (qrActiveMatrix K D) *ᵥ (qrCBar K D *ᵥ v) := hu.symm
      _ = (colConcat K (qrActiveMatrix K D) * qrCBar K D).mulVecLin v := by
          rw [mulVecLin_apply, mulVec_mulVec]
  · rw [isEmpty_iff]
    intro j
    have hrange_eq := range_colConcat_qrActive_eq hK D
    have hD_sub : LinearMap.range (colConcat K D).mulVecLin ≤ LinearMap.range K.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      rw [mulVecLin_apply, colConcat_mulVec]
      exact Submodule.add_mem _
        (LinearMap.mem_range_self K.mulVecLin _)
        (hle (LinearMap.mem_range_self D.mulVecLin _))
    have hN_sub : LinearMap.range (colConcat K (qrActiveMatrix K D)).mulVecLin ≤
        LinearMap.range K.mulVecLin := hrange_eq.symm ▸ hD_sub
    let ej : QrActiveIdx K D → ℝ := @Pi.single (QrActiveIdx K D) (fun _ ↦ ℝ) _ _ j 1
    let e_j : Fin c ⊕ QrActiveIdx K D → ℝ := Sum.elim (0 : Fin c → ℝ) ej
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp
      (hN_sub (LinearMap.mem_range_self (colConcat K (qrActiveMatrix K D)).mulVecLin e_j))
    have hu_eq : K *ᵥ u = qrActiveMatrix K D *ᵥ ej := by
      ext r
      simpa [e_j, mulVecLin_apply, colConcat_mulVec] using congrFun hu r
    have hmul : (qrActiveMatrix K D)ᵀ *ᵥ (K *ᵥ u) = 0 := by
      rw [mulVec_mulVec]
      have hNtK : (qrActiveMatrix K D)ᵀ * K = 0 := by
        have ht := congrArg Matrix.transpose (transpose_mul_qrActiveMatrix_eq_zero hK D)
        simpa [Matrix.transpose_mul] using ht
      rw [hNtK, zero_mulVec]
    have hsingle : ej = 0 := by
      calc ej
          = (1 : Matrix (QrActiveIdx K D) (QrActiveIdx K D) ℝ) *ᵥ ej := (one_mulVec _).symm
        _ = ((qrActiveMatrix K D)ᵀ * qrActiveMatrix K D) *ᵥ ej := by
            rw [qrActiveMatrix_transpose_mul_self]
        _ = (qrActiveMatrix K D)ᵀ *ᵥ (qrActiveMatrix K D *ᵥ ej) := (mulVec_mulVec _ _ _).symm
        _ = (qrActiveMatrix K D)ᵀ *ᵥ (K *ᵥ u) := by rw [← hu_eq]
        _ = 0 := hmul
    have h10 : (1 : ℝ) = 0 := by
      simpa [ej] using congrFun hsingle j
    exact one_ne_zero h10

/-- Symmetric `(c + m) × (c + m)` matrix `D_{c+m}` solving `D_{c+m} * [K  N]ᵀ = CBar`. -/
noncomputable def qrMidMatrix (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin c ⊕ QrActiveIdx K D) (Fin c ⊕ QrActiveIdx K D) ℝ :=
  let M := colConcat K (qrActiveMatrix K D)
  qrCBar K D * (M * (Mᵀ * M)⁻¹)

theorem qrMidMatrix_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    qrMidMatrix K D = qrCBar K D *
      (colConcat K (qrActiveMatrix K D) *
        ((colConcat K (qrActiveMatrix K D))ᵀ * colConcat K (qrActiveMatrix K D))⁻¹) := rfl

private lemma isUnit_det_transpose_mul_self {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {M : Matrix p q ℝ} (hM : Function.Injective M.mulVec) :
    IsUnit (Mᵀ * M).det := by
  have hpd : (Mᵀ * M).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by simp [IsHermitian]) fun x hx ↦ ?_
    have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx (hM (by simpa using h0))
    have hpos : 0 < (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
      rcases lt_or_eq_of_le (dotProduct_self_star_nonneg (M *ᵥ x)) with hlt | heq
      · simpa using hlt
      · exact absurd (dotProduct_self_eq_zero.mp (by simpa using heq.symm)) hMx
    simpa [star_trivial, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec] using hpos
  exact isUnit_iff_ne_zero.mpr hpd.det_pos.ne'

/-- When `K.mulVec` is injective and `D` is symmetric, `qrMidMatrix K D * [K  N]ᵀ = CBar`. -/
theorem qrMidMatrix_mul_transpose {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    qrMidMatrix K D * (colConcat K (qrActiveMatrix K D))ᵀ = qrCBar K D := by
  let M := colConcat K (qrActiveMatrix K D)
  have hM : Function.Injective M.mulVec := mulVec_injective_colConcat_qrActive hK D
  have hMtM : IsUnit (Mᵀ * M).det := isUnit_det_transpose_mul_self hM
  have hDC : M * qrCBar K D = D := (eq_colConcat_mul_qrCBar hK D).symm
  refine ext_of_mulVec_eq fun x ↦ ?_
  let z : Fin n → ℝ := x - M *ᵥ ((Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ x))
  have hker : Mᵀ *ᵥ z = 0 := by
    calc Mᵀ *ᵥ z
        = Mᵀ *ᵥ x - ((Mᵀ * M) * (Mᵀ * M)⁻¹) *ᵥ (Mᵀ *ᵥ x) := by
          simp only [z, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [mul_nonsing_inv _ hMtM, one_mulVec, sub_self]
  have hDker : D *ᵥ z = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    have hDz2 : D *ᵥ (D *ᵥ z) = M *ᵥ (qrCBar K D *ᵥ (D *ᵥ z)) := by
      have hmul := mulVec_mulVec (D *ᵥ z) M (qrCBar K D)
      rw [hDC] at hmul
      exact hmul.symm
    calc (D *ᵥ z) ⬝ᵥ (D *ᵥ z)
        = (Dᵀ *ᵥ (D *ᵥ z)) ⬝ᵥ z := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (D *ᵥ (D *ᵥ z)) ⬝ᵥ z := by rw [hD.eq]
      _ = (M *ᵥ (qrCBar K D *ᵥ (D *ᵥ z))) ⬝ᵥ z := by rw [hDz2]
      _ = (Mᵀ *ᵥ z) ⬝ᵥ (qrCBar K D *ᵥ (D *ᵥ z)) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
      _ = 0 := by rw [hker, zero_dotProduct]
  have hCker : qrCBar K D *ᵥ z = 0 := hM (by rw [mulVec_mulVec, hDC, hDker, mulVec_zero])
  have hsub : qrCBar K D *ᵥ x =
      (qrCBar K D * (M * (Mᵀ * M)⁻¹) * Mᵀ) *ᵥ x := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec] at hCker
    simpa only [Matrix.mul_assoc, mulVec_mulVec] using sub_eq_zero.mp hCker
  simpa [qrMidMatrix_def, M, Matrix.mul_assoc] using hsub.symm

/-- Uniqueness of `D_{c+m}` solving `W * [K  N]ᵀ = CBar`. -/
theorem eq_qrMidMatrix_of_mul_transpose_eq {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    {W : Matrix (Fin c ⊕ QrActiveIdx K D) (Fin c ⊕ QrActiveIdx K D) ℝ}
    (hW : W * (colConcat K (qrActiveMatrix K D))ᵀ = qrCBar K D) : W = qrMidMatrix K D := by
  let M := colConcat K (qrActiveMatrix K D)
  have hM : Function.Injective M.mulVec := mulVec_injective_colConcat_qrActive hK D
  refine ext_of_mulVec_eq fun u ↦ ?_
  obtain ⟨v, rfl⟩ := surjective_transpose_mulVec_of_injective_mulVec hM u
  rw [mulVec_mulVec, hW, ← qrMidMatrix_mul_transpose hK hD, mulVec_mulVec]

/-- Congruence reconstruction `D = [K  N] * qrMidMatrix K D * [K  N]ᵀ`. -/
theorem eq_colConcat_mul_qrMidMatrix_mul_transpose {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    D = colConcat K (qrActiveMatrix K D) * qrMidMatrix K D *
      (colConcat K (qrActiveMatrix K D))ᵀ := by
  rw [Matrix.mul_assoc, qrMidMatrix_mul_transpose hK hD, ← eq_colConcat_mul_qrCBar hK D]

/-- Symmetry of `qrMidMatrix K D` when `D` is symmetric and `K.mulVec` is injective. -/
theorem isSymm_qrMidMatrix {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) : (qrMidMatrix K D).IsSymm := by
  rw [← isSymm_mul_mul_transpose_iff (mulVec_injective_colConcat_qrActive hK D),
    ← eq_colConcat_mul_qrMidMatrix_mul_transpose hK hD]
  exact hD

/-- Top-left `c × c` core block `F` of `qrMidMatrix K D`. -/
noncomputable def qrBlockF (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (qrMidMatrix K D).toBlocks₁₁

theorem qrBlockF_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    qrBlockF K D = (qrMidMatrix K D).toBlocks₁₁ := rfl

/-- Off-diagonal coupling block `G` of `qrMidMatrix K D`. -/
noncomputable def qrBlockG (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (QrActiveIdx K D) (Fin c) ℝ :=
  (qrMidMatrix K D).toBlocks₂₁

theorem qrBlockG_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    qrBlockG K D = (qrMidMatrix K D).toBlocks₂₁ := rfl

/-- Bottom-right active block `E` of `qrMidMatrix K D`. -/
noncomputable def qrBlockE (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (QrActiveIdx K D) (QrActiveIdx K D) ℝ :=
  (qrMidMatrix K D).toBlocks₂₂

theorem qrBlockE_def (K : Matrix (Fin n) (Fin c) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    qrBlockE K D = (qrMidMatrix K D).toBlocks₂₂ := rfl

/-- Symmetry of `qrBlockF K D` when `D` is symmetric. -/
theorem isSymm_qrBlockF {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) : (qrBlockF K D).IsSymm := by
  have hblk : (Matrix.fromBlocks (qrMidMatrix K D).toBlocks₁₁ (qrMidMatrix K D).toBlocks₁₂
      (qrMidMatrix K D).toBlocks₂₁ (qrMidMatrix K D).toBlocks₂₂).IsSymm := by
    rw [fromBlocks_toBlocks]
    exact isSymm_qrMidMatrix hK hD
  exact (isSymm_fromBlocks_iff.mp hblk).1

/-- Symmetry of `qrBlockE K D` when `D` is symmetric. -/
theorem isSymm_qrBlockE {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) : (qrBlockE K D).IsSymm := by
  have hblk : (Matrix.fromBlocks (qrMidMatrix K D).toBlocks₁₁ (qrMidMatrix K D).toBlocks₁₂
      (qrMidMatrix K D).toBlocks₂₁ (qrMidMatrix K D).toBlocks₂₂).IsSymm := by
    rw [fromBlocks_toBlocks]
    exact isSymm_qrMidMatrix hK hD
  exact (isSymm_fromBlocks_iff.mp hblk).2.2.2

/-- Exact block equality `qrMidMatrix K D = projBlockD (qrBlockF K D) (qrBlockG K D)
(qrBlockE K D)`. -/
theorem qrMidMatrix_eq_projBlockD {K : Matrix (Fin n) (Fin c) ℝ} (hK : Function.Injective K.mulVec)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    qrMidMatrix K D = projBlockD (qrBlockF K D) (qrBlockG K D) (qrBlockE K D) := by
  have hblk : (Matrix.fromBlocks (qrMidMatrix K D).toBlocks₁₁ (qrMidMatrix K D).toBlocks₁₂
      (qrMidMatrix K D).toBlocks₂₁ (qrMidMatrix K D).toBlocks₂₂).IsSymm := by
    rw [fromBlocks_toBlocks]
    exact isSymm_qrMidMatrix hK hD
  have h12 : (qrMidMatrix K D).toBlocks₁₂ = (qrMidMatrix K D).toBlocks₂₁ᵀ :=
    congrArg Matrix.transpose (isSymm_fromBlocks_iff.mp hblk).2.1
  rw [projBlockD_def, qrBlockF_def, qrBlockG_def, qrBlockE_def, ← h12]
  exact (fromBlocks_toBlocks (qrMidMatrix K D)).symm

/-- Exact `\eqref{decompd}` and `\eqref{decompd2}` decomposition from the QR active-column
reduction. -/
theorem eq_colConcat_mul_projBlockD_mul_transpose {K : Matrix (Fin n) (Fin c) ℝ}
    (hK : Function.Injective K.mulVec) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    D = colConcat K (qrActiveMatrix K D) *
        projBlockD (qrBlockF K D) (qrBlockG K D) (qrBlockE K D) *
        (colConcat K (qrActiveMatrix K D))ᵀ ∧
      D = K * qrBlockF K D * Kᵀ +
          qrActiveMatrix K D * qrBlockE K D * (qrActiveMatrix K D)ᵀ +
          K * (qrBlockG K D)ᵀ * (qrActiveMatrix K D)ᵀ +
          qrActiveMatrix K D * qrBlockG K D * Kᵀ := by
  have hD' : D = colConcat K (qrActiveMatrix K D) *
      projBlockD (qrBlockF K D) (qrBlockG K D) (qrBlockE K D) *
      (colConcat K (qrActiveMatrix K D))ᵀ := by
    rw [← qrMidMatrix_eq_projBlockD hK hD]
    exact eq_colConcat_mul_qrMidMatrix_mul_transpose hK hD
  refine ⟨hD', hD'.trans (colConcat_mul_projBlockD_mul_transpose K (qrActiveMatrix K D)
    (qrBlockF K D) (qrBlockG K D) (qrBlockE K D))⟩

end SquareD

/-! ### 3. Canonical core-`LDLT` QR block bridge (`\eqref{decompx}`–`\eqref{decompd2}`) -/

section LdltQrBridge

variable {n : ℕ}

/-- Reindexed `n × X.rank` core factor `K_nc` associated with an `LDLT` factorization of `X`. -/
noncomputable def ldltCoreFactorFin {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) : Matrix (Fin n) (Fin X.rank) ℝ :=
  (ldltCoreFactor L p).submatrix id (Fintype.equivFinOfCardEq (card_ldltCoreIdx_eq_rank hLDL)).symm

theorem ldltCoreFactorFin_def {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) :
    ldltCoreFactorFin hLDL = (ldltCoreFactor L p).submatrix id
      (Fintype.equivFinOfCardEq (card_ldltCoreIdx_eq_rank hLDL)).symm := rfl

/-- `ldltCoreFactorFin hLDL * (ldltCoreFactorFin hLDL)ᵀ = X`. -/
theorem ldltCoreFactorFin_mul_transpose {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) : ldltCoreFactorFin hLDL * (ldltCoreFactorFin hLDL)ᵀ = X := by
  let e : LdltCoreIdx p ≃ Fin X.rank := Fintype.equivFinOfCardEq (card_ldltCoreIdx_eq_rank hLDL)
  rw [ldltCoreFactorFin_def]
  calc ((ldltCoreFactor L p).submatrix id e.symm) *
        ((ldltCoreFactor L p).submatrix id e.symm)ᵀ
      = ((ldltCoreFactor L p).submatrix id e.symm) *
          ((ldltCoreFactor L p)ᵀ.submatrix e.symm id) := by
        rw [transpose_submatrix]
    _ = ldltCoreFactor L p * (ldltCoreFactor L p)ᵀ := by
        simp [Matrix.submatrix_id_id]
    _ = X := (eq_ldltCoreFactor_mul_transpose hLDL).symm

/-- `ldltCoreFactorFin hLDL` has injective `mulVec`. -/
theorem mulVec_injective_ldltCoreFactorFin {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) : Function.Injective (ldltCoreFactorFin hLDL).mulVec := by
  let e : LdltCoreIdx p ≃ Fin X.rank := Fintype.equivFinOfCardEq (card_ldltCoreIdx_eq_rank hLDL)
  intro u v huv
  have hsub : ldltCoreFactor L p *ᵥ (u ∘ e) = ldltCoreFactor L p *ᵥ (v ∘ e) := by
    ext i
    have hi := congrFun huv i
    have hsum_u : ∑ j : LdltCoreIdx p, ldltCoreFactor L p i j * u (e j) =
        ∑ r : Fin X.rank, ldltCoreFactorFin hLDL i r * u r :=
      Fintype.sum_equiv e _ _ fun j ↦ by simp [ldltCoreFactorFin, e]
    have hsum_v : ∑ j : LdltCoreIdx p, ldltCoreFactor L p i j * v (e j) =
        ∑ r : Fin X.rank, ldltCoreFactorFin hLDL i r * v r :=
      Fintype.sum_equiv e _ _ fun j ↦ by simp [ldltCoreFactorFin, e]
    simpa only [mulVec, dotProduct, Function.comp_apply, hsum_u, hsum_v] using hi
  have hcomp := mulVec_injective_ldltCoreFactor hLDL hsub
  ext k
  simpa [e] using congrFun hcomp (e.symm k)

/-- Active QR column index subtype for `[K_nc  D]` from a semidefinite `LDLT` factorization. -/
abbrev LdltCoreQrActiveIdx {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) (D : Matrix (Fin n) (Fin n) ℝ) : Type :=
  QrActiveIdx (ldltCoreFactorFin hLDL) D

/-- Active QR matrix `N` for `[K_nc  D]` from a semidefinite `LDLT` factorization. -/
noncomputable def ldltCoreQrActive {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (LdltCoreQrActiveIdx hLDL D) ℝ :=
  qrActiveMatrix (ldltCoreFactorFin hLDL) D

/-- Reduced QR block `F` for `(X, D)` from `LDLT`. -/
noncomputable def ldltCoreQrBlockF {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin X.rank) (Fin X.rank) ℝ :=
  qrBlockF (ldltCoreFactorFin hLDL) D

/-- Reduced QR block `G` for `(X, D)` from `LDLT`. -/
noncomputable def ldltCoreQrBlockG {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (LdltCoreQrActiveIdx hLDL D) (Fin X.rank) ℝ :=
  qrBlockG (ldltCoreFactorFin hLDL) D

/-- Reduced QR block `E` for `(X, D)` from `LDLT`. -/
noncomputable def ldltCoreQrBlockE {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (LdltCoreQrActiveIdx hLDL D) (LdltCoreQrActiveIdx hLDL D) ℝ :=
  qrBlockE (ldltCoreFactorFin hLDL) D

/-- Equivalence between `IsEmpty (LdltCoreQrActiveIdx hLDL D)` (`m = 0`) and `InColumnImage X D`. -/
theorem isEmpty_ldltCoreQrActiveIdx_iff_inColumnImage {X L : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → ℝ} (hLDL : X.IsSemidefLDLT L p) (D : Matrix (Fin n) (Fin n) ℝ) :
    IsEmpty (LdltCoreQrActiveIdx hLDL D) ↔ InColumnImage X D := by
  let e : LdltCoreIdx p ≃ Fin X.rank := Fintype.equivFinOfCardEq (card_ldltCoreIdx_eq_rank hLDL)
  have hrange : LinearMap.range (ldltCoreFactorFin hLDL).mulVecLin =
      LinearMap.range X.mulVecLin := by
    rw [← range_ldltCoreFactor_eq hLDL]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      refine ⟨u ∘ e, ?_⟩
      ext i
      have hsum : ∑ j : LdltCoreIdx p, ldltCoreFactor L p i j * u (e j) =
          ∑ r : Fin X.rank, ldltCoreFactorFin hLDL i r * u r :=
        Fintype.sum_equiv e _ _ fun j ↦ by simp [ldltCoreFactorFin, e]
      simpa only [mulVecLin_apply, mulVec, dotProduct, Function.comp_apply] using hsum
    · rintro _ ⟨u, rfl⟩
      refine ⟨u ∘ e.symm, ?_⟩
      ext i
      have hsum : ∑ j : LdltCoreIdx p, ldltCoreFactor L p i j * u j =
          ∑ r : Fin X.rank, ldltCoreFactorFin hLDL i r * u (e.symm r) :=
        Fintype.sum_equiv e _ _ fun j ↦ by simp [ldltCoreFactorFin, e]
      simpa only [mulVecLin_apply, mulVec, dotProduct, Function.comp_apply] using hsum.symm
  rw [LdltCoreQrActiveIdx,
    isEmpty_qrActiveIdx_iff_range_le (mulVec_injective_ldltCoreFactorFin hLDL),
    hrange, inColumnImage_def]

/-- Exact `\eqref{decompx}` and `\eqref{decompd}` factorization of `(X, D)` via `[K_nc  N]`. -/
theorem ldltCoreQr_decomp {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    let K := ldltCoreFactorFin hLDL
    let N := ldltCoreQrActive hLDL D
    Function.Injective (colConcat K N).mulVec ∧
      Nᵀ * N = 1 ∧ Kᵀ * N = 0 ∧
      X = colConcat K N * projBlockX (Fin X.rank) (LdltCoreQrActiveIdx hLDL D) *
        (colConcat K N)ᵀ ∧
      D = colConcat K N *
        projBlockD (ldltCoreQrBlockF hLDL D) (ldltCoreQrBlockG hLDL D) (ldltCoreQrBlockE hLDL D) *
        (colConcat K N)ᵀ := by
  refine ⟨mulVec_injective_colConcat_qrActive (mulVec_injective_ldltCoreFactorFin hLDL) D,
    qrActiveMatrix_transpose_mul_self _ D,
    transpose_mul_qrActiveMatrix_eq_zero (mulVec_injective_ldltCoreFactorFin hLDL) D, ?_,
    (eq_colConcat_mul_projBlockD_mul_transpose
      (mulVec_injective_ldltCoreFactorFin hLDL) hD).1⟩
  rw [colConcat_mul_projBlockX_mul_transpose, ldltCoreFactorFin_mul_transpose]

end LdltQrBridge

end Papers.arxiv_2311_09365
