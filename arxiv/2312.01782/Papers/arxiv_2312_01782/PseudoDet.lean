module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pseudo-Determinants, Trace-Vanishing Products, and Structured Matrix Inverses

Pseudo-determinants (`\det'`), congruence reduction for left-diagonal-inverse matrix products,
trace-vanishing criteria, and closed-form inverses of constant-diagonal / constant-off-diagonal
matrices for Paul Hafemann and Boris Vertman, *Extremals of determinants for Laplacians on discrete
surfaces* (`arXiv:2312.01782`).

## Main declarations

* `Papers.arxiv_2312_01782.pseudoDet`, `Papers.arxiv_2312_01782.pseudoDet_def`,
  `Papers.arxiv_2312_01782.pseudoDet_reindex`,
  `Papers.arxiv_2312_01782.pseudoDet_conj_of_isUnit`,
  `Papers.arxiv_2312_01782.pseudoDet_units_conj`,
  `Papers.arxiv_2312_01782.pseudoDet_eq_prod_real_roots`,
  `Papers.arxiv_2312_01782.pseudoDet_eq_prod_eigenvalues_of_isSymm`,
  `Papers.arxiv_2312_01782.pseudoDet_eq_principalMinorSum`,
  `Papers.arxiv_2312_01782.pseudoDet_pos_of_posSemidef`,
  `Papers.arxiv_2312_01782.pseudoDet_pos_of_posDef`,
  `Papers.arxiv_2312_01782.posSemidef_diagHalfInv_mul`,
  `Papers.arxiv_2312_01782.rank_diagHalfInv_mul`,
  `Papers.arxiv_2312_01782.pseudoDet_diagMul_eq`,
  `Papers.arxiv_2312_01782.pseudoDet_diagMul_pos`
* `Papers.arxiv_2312_01782.trace_mul_eq_zero_of_symm_right`
* `Papers.arxiv_2312_01782.isSymm_of_const_offDiag`,
  `Papers.arxiv_2312_01782.isUnit_det_of_const_diag_offDiag`,
  `Papers.arxiv_2312_01782.inv_eq_of_const_diag_offDiag`

## Source correspondence (`HafVer-final.tex`)

* Section 2, Definition 2.4 (`\det'`, lines 567–573): `pseudoDet`, `pseudoDet_reindex`,
  `pseudoDet_units_conj`, `pseudoDet_eq_prod_eigenvalues_of_isSymm`.
* Section 3, Lemma `\ref{matlemma}` (lines 635–649): `trace_mul_eq_zero_of_symm_right`.
* Section 3, Lemma `\ref{matlemma1}` (lines 660–684): `isUnit_det_of_const_diag_offDiag`,
  `inv_eq_of_const_diag_offDiag`.

## Formalization Notes

None for the statements in this module. (Proof-level notes: Lemma `\ref{matlemma}` holds without
symmetry of `A` when `B` is symmetric, which is needed for the area-normalized Laplacian; in the
proof of Lemma `\ref{matlemma1}` at line 676, the intermediate display prints `(x - y)(x + (n-2)y)`
instead of `(x - y)(x + (n-1)y)`, while the lemma statement and inverse formula are exact.)
-/

public section

namespace Papers.arxiv_2312_01782

open scoped Matrix

/-! ### Pseudo-determinants and similarity / congruence properties -/

section PseudoDet

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The pseudo-determinant of a real square matrix, defined as the product of the nonzero roots of
its characteristic polynomial over `ℂ` (taken as a real number). -/
noncomputable def pseudoDet (M : Matrix V V ℝ) : ℝ :=
  Complex.re (((M.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0)).prod)

/-- Definitional expansion of `pseudoDet`. -/
theorem pseudoDet_def (M : Matrix V V ℝ) :
    pseudoDet M = Complex.re (((M.map (algebraMap ℝ ℂ)).charpoly.roots.filter (· ≠ 0)).prod) := by
  rfl

/-- `pseudoDet` is invariant under simultaneous row and column reindexing. -/
theorem pseudoDet_reindex (e : V ≃ W) (M : Matrix V V ℝ) :
    pseudoDet (Matrix.reindex e e M) = pseudoDet M := by
  have hmap : (Matrix.reindex e e M).map (algebraMap ℝ ℂ) =
      Matrix.reindex e e (M.map (algebraMap ℝ ℂ)) := by
    ext i j
    rfl
  rw [pseudoDet_def, pseudoDet_def, hmap, Matrix.charpoly_reindex]

/-- `pseudoDet` is invariant under conjugation by an invertible matrix. -/
theorem pseudoDet_conj_of_isUnit {P : Matrix V V ℝ} (hP : IsUnit P.det) (M : Matrix V V ℝ) :
    pseudoDet (P * M * P⁻¹) = pseudoDet M := by
  simp only [pseudoDet_def]
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hmap : ((P * M * P⁻¹).map φ).charpoly = (M.map φ).charpoly := by
    simp only [← RingHom.mapMatrix_apply, map_mul]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← map_mul,
      Matrix.nonsing_inv_mul P hP, map_one, Matrix.one_mul]
  rw [hmap]

/-- `pseudoDet` is invariant under conjugation by matrix units. -/
theorem pseudoDet_units_conj (P : (Matrix V V ℝ)ˣ) (M : Matrix V V ℝ) :
    pseudoDet ((P : Matrix V V ℝ) * M * (P⁻¹ : Matrix V V ℝ)) = pseudoDet M := by
  have hunit : IsUnit (P : Matrix V V ℝ).det := by
    refine isUnit_iff_exists_inv.mpr ⟨((P⁻¹ : (Matrix V V ℝ)ˣ) : Matrix V V ℝ).det, ?_⟩
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  exact pseudoDet_conj_of_isUnit hunit M

/-- When the real characteristic polynomial of `M` splits over `ℝ`, `pseudoDet M` equals the
product of its nonzero real roots. -/
theorem pseudoDet_eq_prod_real_roots {M : Matrix V V ℝ} (hsplit : M.charpoly.Splits) :
    pseudoDet M = (M.charpoly.roots.filter (· ≠ 0)).prod := by
  classical
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hcp : (M.map φ).charpoly =
      (M.charpoly.roots.map (fun a : ℝ ↦ Polynomial.X - Polynomial.C (φ a))).prod := by
    rw [Matrix.charpoly_map]
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic M)]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ ?_)
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hroots : (M.map φ).charpoly.roots = M.charpoly.roots.map φ := by
    rw [hcp, Polynomial.roots_multiset_prod, Multiset.bind_map]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · intro h0
      obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h0
      exact Polynomial.X_sub_C_ne_zero (φ a) ha
  have hfilt : (M.map φ).charpoly.roots.filter (· ≠ 0) =
      (M.charpoly.roots.filter (· ≠ 0)).map φ := by
    rw [hroots, Multiset.filter_map]
    refine congrArg (Multiset.map φ) (Multiset.filter_congr fun a _ ↦ ?_)
    exact map_ne_zero φ
  have hprod : (Multiset.map φ (M.charpoly.roots.filter (· ≠ 0))).prod =
      φ (M.charpoly.roots.filter (· ≠ 0)).prod :=
    (map_multiset_prod φ (M.charpoly.roots.filter (· ≠ 0))).symm
  rw [pseudoDet_def, hfilt, hprod]
  exact Complex.ofReal_re _

/-- For a real symmetric matrix `M`, `pseudoDet M` equals the product of its nonzero eigenvalues. -/
theorem pseudoDet_eq_prod_eigenvalues_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm) :
    pseudoDet M =
      ∏ i with (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i ≠ 0,
        (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues i := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [pseudoDet_eq_prod_real_roots hH.splits_charpoly, hH.roots_charpoly_eq_eigenvalues]
  have hcoe : (RCLike.ofReal ∘ hH.eigenvalues : V → ℝ) = hH.eigenvalues := rfl
  rw [hcoe, Multiset.filter_map]
  change (Multiset.map hH.eigenvalues
      (Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0)).val).prod =
    ∏ i ∈ Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0), hH.eigenvalues i
  exact (Finset.prod_eq_multiset_prod _ _).symm

/-- For a real symmetric matrix `M`, `pseudoDet M` equals `M.principalMinorSum M.rank`. -/
theorem pseudoDet_eq_principalMinorSum {M : Matrix V V ℝ} (hM : M.IsSymm) :
    pseudoDet M = M.principalMinorSum M.rank := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let n : ℕ := Fintype.card V
  let r : ℕ := M.rank
  let S : Finset V := Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0)
  let S₀ : Finset V := Finset.univ.filter (fun i ↦ ¬ (hH.eigenvalues i ≠ 0))
  have hS_card : S.card = r := by
    dsimp only [S, r]
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsum_card : S.card + S₀.card = n :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun i ↦ hH.eigenvalues i ≠ 0)
  have hr_le : r ≤ n := by omega
  have hS₀_card : S₀.card = n - r := by omega
  have hzero : (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) =
      Polynomial.X ^ (n - r) := by
    calc (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i)))
        = ∏ _i ∈ S₀, Polynomial.X := Finset.prod_congr rfl fun i hi ↦ by
            have h0 : hH.eigenvalues i = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
            simp [h0]
      _ = Polynomial.X ^ S₀.card := Finset.prod_const Polynomial.X
      _ = Polynomial.X ^ (n - r) := by rw [hS₀_card]
  have hcp : M.charpoly =
      Polynomial.X ^ (n - r) * ∏ i ∈ S, (Polynomial.X - Polynomial.C (hH.eigenvalues i)) := by
    rw [hH.charpoly_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i ↦ hH.eigenvalues i ≠ 0)]
    change (∏ i ∈ S, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) *
        (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) = _
    rw [hzero, mul_comm]
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (n - r)) hcp
  rw [Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M hr_le,
    Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hcoeff
  have heval0 : (∏ i ∈ S, (Polynomial.X - Polynomial.C (hH.eigenvalues i))).coeff 0 =
      (-1 : ℝ) ^ r * pseudoDet M := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hneg : (∏ i ∈ S, -hH.eigenvalues i) =
        ∏ i ∈ S, (-1 : ℝ) * hH.eigenvalues i :=
      Finset.prod_congr rfl fun i _ ↦ neg_eq_neg_one_mul _
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hS_card,
      pseudoDet_eq_prod_eigenvalues_of_isSymm hM]
  rw [heval0] at hcoeff
  exact (mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0)) hcoeff).symm

/-- Every real positive semidefinite matrix has strictly positive pseudo-determinant. -/
theorem pseudoDet_pos_of_posSemidef {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    0 < pseudoDet M := by
  classical
  rw [pseudoDet_eq_prod_eigenvalues_of_isSymm hM.isHermitian.isSymm]
  refine Finset.prod_pos fun i hi ↦ ?_
  exact lt_of_le_of_ne' (hM.eigenvalues_nonneg i) (Finset.mem_filter.mp hi).2

/-- Every real positive definite matrix has strictly positive pseudo-determinant. -/
theorem pseudoDet_pos_of_posDef {M : Matrix V V ℝ} (hM : M.PosDef) :
    0 < pseudoDet M :=
  pseudoDet_pos_of_posSemidef hM.posSemidef

/-- Conjugating a positive semidefinite matrix `M` by
`Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)` preserves positive semidefiniteness. -/
theorem posSemidef_diagHalfInv_mul {d : V → ℝ} {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M *
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)).PosSemidef := by
  let D := Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D]
    · simp only [D, Matrix.conjTranspose_apply, star_trivial]
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]
  simpa only [D, hD] using hM.conjTranspose_mul_mul_same D

private noncomputable def diagHalfInvUnit {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix V V ℝ)ˣ where
  val := Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  inv := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))]
    · simp [hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))]
    · simp [hij]

/-- Conjugating `M` by `Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)` preserves `Matrix.rank` when
`∀ i, 0 < d i`. -/
theorem rank_diagHalfInv_mul {d : V → ℝ} (hd : ∀ i, 0 < d i) (M : Matrix V V ℝ) :
    (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M *
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)).rank = M.rank := by
  let u := diagHalfInvUnit hd
  have huL : IsUnit (u : Matrix V V ℝ).det := by
    refine isUnit_iff_exists_inv.mpr ⟨((u⁻¹ : (Matrix V V ℝ)ˣ) : Matrix V V ℝ).det, ?_⟩
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  change ((u : Matrix V V ℝ) * M * (u : Matrix V V ℝ)).rank = M.rank
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ huL,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ huL]

/-- For positive weights `d : V → ℝ`, `Matrix.diagonal (fun i ↦ (d i)⁻¹) * M` is similar to
`Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)`
and therefore has the same pseudo-determinant. -/
theorem pseudoDet_diagMul_eq {d : V → ℝ} (hd : ∀ i, 0 < d i) (M : Matrix V V ℝ) :
    pseudoDet (Matrix.diagonal (fun i ↦ (d i)⁻¹) * M) =
      pseudoDet (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) := by
  let u := diagHalfInvUnit hd
  have hu : IsUnit (u : Matrix V V ℝ).det := by
    refine isUnit_iff_exists_inv.mpr ⟨((u⁻¹ : (Matrix V V ℝ)ˣ) : Matrix V V ℝ).det, ?_⟩
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  let S := Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * M *
    Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  have hconj : (u : Matrix V V ℝ) * S * (u : Matrix V V ℝ)⁻¹ =
      Matrix.diagonal (fun i ↦ (d i)⁻¹) * M := by
    have hval : (u : Matrix V V ℝ) = Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := rfl
    have hsq : Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) =
        Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, ← mul_inv, Real.mul_self_sqrt (le_of_lt (hd i))]
      · simp [hij]
    have hmul_inv : Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
        (u : Matrix V V ℝ)⁻¹ = 1 := by
      rw [← hval]
      exact Matrix.mul_nonsing_inv (u : Matrix V V ℝ) hu
    calc (u : Matrix V V ℝ) * S * (u : Matrix V V ℝ)⁻¹
        = (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) * M *
            (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * (u : Matrix V V ℝ)⁻¹) := by
            rw [hval]
            simp only [S, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (d i)⁻¹) * M * 1 := by rw [hsq, hmul_inv]
      _ = Matrix.diagonal (fun i ↦ (d i)⁻¹) * M := Matrix.mul_one _
  rw [← hconj, pseudoDet_conj_of_isUnit hu S]

/-- For positive weights `d : V → ℝ` and a positive semidefinite matrix `M`, the product
`Matrix.diagonal (fun i ↦ (d i)⁻¹) * M` has strictly positive pseudo-determinant. -/
theorem pseudoDet_diagMul_pos {d : V → ℝ} (hd : ∀ i, 0 < d i) {M : Matrix V V ℝ}
    (hM : M.PosSemidef) :
    0 < pseudoDet (Matrix.diagonal (fun i ↦ (d i)⁻¹) * M) := by
  rw [pseudoDet_diagMul_eq hd M]
  exact pseudoDet_pos_of_posSemidef (posSemidef_diagHalfInv_mul hM)

end PseudoDet

/-! ### Trace-free product criterion -/

section TraceMulZero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `A, B : Matrix V V ℝ` with `B` symmetric satisfy `A.trace = 0`,
`∑ i, ∑ j ∈ Finset.univ.erase i, A i j = 0`, constant diagonal `B i i = x`, and constant
off-diagonal `B i j = y` whenever `i ≠ j` and `A i j ≠ 0`, then `(A * B).trace = 0`. -/
theorem trace_mul_eq_zero_of_symm_right (A B : Matrix V V ℝ) (hB_symm : B.IsSymm)
    (hA_tr : A.trace = 0)
    (hA_off : (∑ i : V, ∑ j ∈ Finset.univ.erase i, A i j) = 0)
    (x y : ℝ) (hB_diag : ∀ i, B i i = x)
    (hB_off : ∀ i j, i ≠ j → A i j ≠ 0 → B i j = y) :
    (A * B).trace = 0 := by
  classical
  rw [Matrix.trace]
  have hrow (i : V) : (A * B) i i = A i i * x + (∑ j ∈ Finset.univ.erase i, A i j) * y := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * B j i)
      (Finset.mem_univ i), hB_diag i, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases hAij : A i j = 0
    · simp [hAij]
    · have hBji : B j i = y := (hB_symm.apply i j).trans (hB_off i j hij hAij)
      rw [hBji]
  have hsum : (∑ i : V, (A * B) i i) =
      (∑ i : V, A i i) * x + (∑ i : V, ∑ j ∈ Finset.univ.erase i, A i j) * y := by
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul]
  change (∑ i : V, (A * B) i i) = 0
  rw [hsum]
  change A.trace * x + (∑ i : V, ∑ j ∈ Finset.univ.erase i, A i j) * y = 0
  rw [hA_tr, hA_off, zero_mul, zero_mul, add_zero]

end TraceMulZero

/-! ### Inverses of constant-diagonal / constant-off-diagonal matrices -/

section ConstDiagOffDiagInverse

/-- Any square matrix with constant off-diagonal entries `y` is symmetric. -/
theorem isSymm_of_const_offDiag {V 𝕜 : Type*} (B : Matrix V V 𝕜) (y : 𝕜)
    (hB_off : ∀ i j, i ≠ j → B i j = y) :
    B.IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.transpose_apply, hB_off j i (Ne.symm hij), hB_off i j hij]

variable {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [Field 𝕜]

private def constDiagOffDiagAdj (x y : 𝕜) : Matrix V V 𝕜 :=
  Matrix.of fun i j ↦ if i = j then x + ((Fintype.card V : 𝕜) - 2) * y else -y

private lemma mul_constDiagOffDiagAdj (B : Matrix V V 𝕜) (x y : 𝕜)
    (hB_diag : ∀ i, B i i = x) (hB_off : ∀ i j, i ≠ j → B i j = y) :
    B * constDiagOffDiagAdj (V := V) x y =
      ((x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y)) • (1 : Matrix V V 𝕜) := by
  classical
  let n : ℕ := Fintype.card V
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ B i k * constDiagOffDiagAdj (V := V) x y k i)
        (Finset.mem_univ i)]
    have hcard_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨i⟩
    have hcard_erase : ((Finset.univ.erase i).card : 𝕜) = (n : 𝕜) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hcard_pos,
        Nat.cast_one]
    have hoff : (∑ k ∈ Finset.univ.erase i, B i k * constDiagOffDiagAdj (V := V) x y k i) =
        ((n : 𝕜) - 1) * (y * (-y)) := by
      calc (∑ k ∈ Finset.univ.erase i, B i k * constDiagOffDiagAdj (V := V) x y k i)
          = ∑ _k ∈ Finset.univ.erase i, y * (-y) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              simp [constDiagOffDiagAdj, hB_off i k hki.symm, hki]
        _ = ((Finset.univ.erase i).card : 𝕜) * (y * (-y)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n : 𝕜) - 1) * (y * (-y)) := by rw [hcard_erase]
    have hdiag : B i i * constDiagOffDiagAdj (V := V) x y i i =
        x * (x + ((n : 𝕜) - 2) * y) := by
      simp [constDiagOffDiagAdj, hB_diag i, n]
    rw [hdiag, hoff]
    ring
  · rw [Matrix.one_apply_ne hij, mul_zero,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ B i k * constDiagOffDiagAdj (V := V) x y k j)
        (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i)
      (fun k ↦ B i k * constDiagOffDiagAdj (V := V) x y k j) hj_mem]
    have hcard_two : 2 ≤ n := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    have hcard_erase2 : (((Finset.univ.erase i).erase j).card : 𝕜) = (n : 𝕜) - 2 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Nat.sub_sub, Nat.cast_sub hcard_two, Nat.cast_ofNat]
    have hoff : (∑ k ∈ (Finset.univ.erase i).erase j,
        B i k * constDiagOffDiagAdj (V := V) x y k j) = ((n : 𝕜) - 2) * (y * (-y)) := by
      calc (∑ k ∈ (Finset.univ.erase i).erase j, B i k * constDiagOffDiagAdj (V := V) x y k j)
          = ∑ _k ∈ (Finset.univ.erase i).erase j, y * (-y) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [constDiagOffDiagAdj, hB_off i k hki.symm, hkj]
        _ = (((Finset.univ.erase i).erase j).card : 𝕜) * (y * (-y)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n : 𝕜) - 2) * (y * (-y)) := by rw [hcard_erase2]
    have h1 : B i i * constDiagOffDiagAdj (V := V) x y i j = x * (-y) := by
      simp [constDiagOffDiagAdj, hB_diag i, hij]
    have h2 : B i j * constDiagOffDiagAdj (V := V) x y j j = y * (x + ((n : 𝕜) - 2) * y) := by
      simp [constDiagOffDiagAdj, hB_off i j hij, n]
    rw [h1, h2, hoff]
    ring

/-- A matrix `B` over a field `𝕜` with constant diagonal `x` and constant off-diagonal entries `y`
has invertible determinant whenever `(x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y) ≠ 0`. -/
theorem isUnit_det_of_const_diag_offDiag (B : Matrix V V 𝕜) (x y : 𝕜)
    (hB_diag : ∀ i, B i i = x) (hB_off : ∀ i j, i ≠ j → B i j = y)
    (hd : (x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y) ≠ 0) :
    IsUnit B.det := by
  let d := (x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y)
  have hmul : B * (d⁻¹ • constDiagOffDiagAdj (V := V) x y) = 1 := by
    rw [Matrix.mul_smul, mul_constDiagOffDiagAdj B x y hB_diag hB_off, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  have hdet : B.det * (d⁻¹ • constDiagOffDiagAdj (V := V) x y).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-- Closed-form entrywise inverse of a matrix `B` over a field `𝕜` with constant diagonal `x` and
constant off-diagonal entries `y` when `(x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y) ≠ 0`. -/
theorem inv_eq_of_const_diag_offDiag (B : Matrix V V 𝕜) (x y : 𝕜)
    (hB_diag : ∀ i, B i i = x) (hB_off : ∀ i j, i ≠ j → B i j = y)
    (hd : (x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y) ≠ 0) :
    (∀ i, B⁻¹ i i = (x + ((Fintype.card V : 𝕜) - 2) * y) /
      ((x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y))) ∧
    (∀ i j, i ≠ j → B⁻¹ i j = -y /
      ((x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y))) := by
  let d := (x - y) * (x + ((Fintype.card V : 𝕜) - 1) * y)
  have hmul : B * (d⁻¹ • constDiagOffDiagAdj (V := V) x y) = 1 := by
    rw [Matrix.mul_smul, mul_constDiagOffDiagAdj B x y hB_diag hB_off, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  have hinv : B⁻¹ = d⁻¹ • constDiagOffDiagAdj (V := V) x y :=
    Matrix.inv_eq_right_inv hmul
  rw [hinv]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [constDiagOffDiagAdj, div_eq_inv_mul, d]
  · simp [constDiagOffDiagAdj, hij, div_eq_inv_mul, d]

end ConstDiagOffDiagInverse

end Papers.arxiv_2312_01782
