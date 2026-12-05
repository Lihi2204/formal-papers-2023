module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Guo, Shanhui Fan, "Winding number
   criterion for the origin to belong to the numerical range of a matrix on a loop of matrices",
   arXiv:2311.00849, https://arxiv.org/abs/2311.00849. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.UnitaryPropagator
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Spectral.AnalyticPerturbation.KatoRoots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Schur Unitary Triangulation and Skew-Hermitian Matrix Logarithm

This module provides the matrix-decomposition ingredients used in Section 3, Part 1 ("Construction
of $A'$", Eqs. (503)–(546)) of Cheng Guo and Shanhui Fan,
*Winding number criterion for the origin to belong to the numerical range of a matrix on a loop
of matrices* (`arXiv:2311.00849v1`):

1. `exists_unitary_upperTriangular_of_charpoly_eq_prod`: Schur unitary triangularization with a
   prescribed ordering of diagonal eigenvalues `M = U * T * Uᴴ` whenever
   `M.charpoly = ∏ j, (X - C (d j))`.
2. `diagonal_of_isUpperTriangular_of_mem_unitaryGroup`: any upper-triangular unitary matrix is
   diagonal with unit-modulus diagonal entries.
3. `exists_skewAdjoint_exp_eq_of_mem_unitaryGroup`: every unitary matrix `U` admits a
   skew-Hermitian logarithm `Kᴴ = -K` with `NormedSpace.exp K = U` and
   `NormedSpace.exp (r • K) ∈ Matrix.unitaryGroup` for all `r : ℝ`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2311_00849

section SchurTriangulation

private theorem charpoly_submatrix_equiv_aux {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α α ℂ) (e : β ≃ α) :
    (M.submatrix e e).charpoly = M.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly]
  have hmat : (M.submatrix e e).charmatrix = M.charmatrix.reindex e.symm e.symm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix, Matrix.reindex_apply]
    · have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
      simp [Matrix.charmatrix, hij, heij, Matrix.reindex_apply]
  rw [hmat, Matrix.det_reindex_self]

private theorem exists_unit_eigenvector_of_isRoot_charpoly {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {μ : ℂ} (hroot : M.charpoly.IsRoot μ) :
    ∃ u₀ : EuclideanSpace ℂ (Fin (n + 1)),
      ‖u₀‖ = 1 ∧ M *ᵥ u₀.ofLp = μ • u₀.ofLp := by
  have heval0 : M.charpoly.eval μ = 0 := hroot
  have hdet_eq : M.charpoly.eval μ = (-1 : ℂ) ^ (n + 1) * (M - μ • (1 : Matrix _ _ ℂ)).det := by
    change (Polynomial.evalRingHom μ) M.charpoly = _
    rw [Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
    have hmat : (Polynomial.evalRingHom μ).mapMatrix
        ((Matrix.scalar (Fin (n + 1))) X - C.mapMatrix M) =
          -(M - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
  rw [hdet_eq] at heval0
  have hsign_ne : ((-1 : ℂ) ^ (n + 1)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hdet0 : (M - μ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 0 :=
    mul_left_cancel₀ hsign_ne (heval0.trans (mul_zero _).symm)
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hMv_eig : M *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
    exact hMv
  let w : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let u₀ : EuclideanSpace ℂ (Fin (n + 1)) := (‖w‖⁻¹ : ℂ) • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ hnorm_ne]
  refine ⟨u₀, hu₀_norm, ?_⟩
  have hu₀_ofLp : u₀.ofLp = (‖w‖⁻¹ : ℂ) • v := rfl
  rw [hu₀_ofLp, Matrix.mulVec_smul, hMv_eig, smul_comm]

private theorem exists_unitary_col0_eq {n : ℕ} (u₀ : EuclideanSpace ℂ (Fin (n + 1)))
    (hu₀ : ‖u₀‖ = 1) :
    ∃ V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      V ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ ∧
      ∀ i : Fin (n + 1), V i 0 = u₀.ofLp i := by
  let v₀ : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) := fun i ↦ if i = 0 then u₀ else 0
  let s : Set (Fin (n + 1)) := {0}
  have horth : Orthonormal ℂ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    subst hi0 hj0
    simp [v₀, inner_self_eq_norm_sq_to_K, hu₀]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
    simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u₀ := by
    have h0 := hb 0 (Set.mem_singleton (0 : Fin (n + 1)))
    simpa [v₀] using h0
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.toMatrix b.toBasis
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨V, hV_unit, fun i ↦ ?_⟩
  dsimp [V]
  rw [Module.Basis.toMatrix_apply, hb0]
  exact EuclideanSpace.basisFun_repr (Fin (n + 1)) ℂ u₀ i

/-- Schur unitary upper-triangularization on `Fin n` with diagonal `d : Fin n → ℂ`:
whenever `M.charpoly = ∏ j : Fin n, (X - C (d j))`, there exist `U ∈ Matrix.unitaryGroup (Fin n) ℂ`
and upper-triangular `T` with diagonal `d` such that `M = U * T * Uᴴ`. -/
theorem exists_unitary_upperTriangular_of_charpoly_eq_prod_fin :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      M.charpoly = ∏ j : Fin n, (X - C (d j)) →
      ∃ U T : Matrix (Fin n) (Fin n) ℂ,
        U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        T.IsUpperTriangular ∧
        (∀ j : Fin n, T j j = d j) ∧
        M = U * T * Uᴴ
  | 0, M, _, _ => by
      refine ⟨1, M, one_mem _, ?_, fun j ↦ Fin.elim0 j, by simp⟩
      intro i
      exact Fin.elim0 i
  | n + 1, M, d, hchar => by
      have hroot0 : M.charpoly.IsRoot (d 0) := by
        rw [Polynomial.IsRoot, hchar, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp)
      obtain ⟨u₀, hu₀_norm, hu₀_eig⟩ := exists_unit_eigenvector_of_isRoot_charpoly M hroot0
      obtain ⟨V, hV_unit, hV_col0⟩ := exists_unitary_col0_eq u₀ hu₀_norm
      have hVVH : V * Vᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV_unit)
      have hVHV : Vᴴ * V = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_unit)
      let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Vᴴ * M * V
      have hM'_col0 : ∀ i : Fin (n + 1), M' i 0 = if i = 0 then d 0 else 0 := by
        have hMV_col0 : ∀ k : Fin (n + 1), (M * V) k 0 = d 0 * V k 0 := by
          intro k
          have hk := congrFun hu₀_eig k
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
          simp only [Matrix.mul_apply, hV_col0] at hk ⊢
          exact hk
        intro i
        calc
          M' i 0 = ∑ k : Fin (n + 1), Vᴴ i k * (M * V) k 0 := by
            simp [M', Matrix.mul_assoc, Matrix.mul_apply]
          _ = ∑ k : Fin (n + 1), Vᴴ i k * (d 0 * V k 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hMV_col0 k]
          _ = (Vᴴ * V) i 0 * d 0 := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 * d 0 := by rw [hVHV]
          _ = if i = 0 then d 0 else 0 := by
            by_cases hi : i = 0
            · subst hi; simp
            · simp [hi]
      let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
      let Mblk : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ := M'.submatrix e e
      let B₁₂ : Matrix (Fin 1) (Fin n) ℂ := fun _ j ↦ M' 0 j.succ
      let M₂₂ : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ M' i.succ j.succ
      have he_inl : e (Sum.inl 0) = 0 := by
        ext
        simp [e, finSumFinEquiv]
      have he_inr : ∀ j : Fin n, e (Sum.inr j) = j.succ := by
        intro j
        ext
        simp [e, finSumFinEquiv]
      have hMblk_eq :
          Mblk = Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ d 0) B₁₂ 0 M₂₂ := by
        ext a b
        rcases a with a1 | a2 <;> rcases b with b1 | b2
        · fin_cases a1; fin_cases b1
          simpa [Mblk, he_inl, Matrix.fromBlocks] using hM'_col0 0
        · fin_cases a1
          simp [Mblk, he_inl, he_inr, B₁₂, Matrix.fromBlocks]
        · fin_cases b1
          have hzero := hM'_col0 a2.succ
          simp only [Fin.succ_ne_zero, ↓reduceIte] at hzero
          simpa [Mblk, he_inl, he_inr, Matrix.fromBlocks] using hzero
        · simp [Mblk, he_inr, M₂₂, Matrix.fromBlocks]
      let uVH : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ := ⟨Vᴴ, V, hVHV, hVVH⟩
      have hM'_char : M'.charpoly = M.charpoly := by
        have hinv : (uVH : Matrix _ _ ℂ)⁻¹ = V := Matrix.inv_eq_right_inv hVHV
        have hconj : (uVH : Matrix _ _ ℂ) * M * ((uVH : Matrix _ _ ℂ)⁻¹) = M' := by
          rw [hinv]
        rw [← hconj]
        exact Matrix.charpoly_units_conj uVH M
      have hMblk_char : Mblk.charpoly = M'.charpoly :=
        charpoly_submatrix_equiv_aux M' e
      have hchar_prod :
          (X - C (d 0)) * M₂₂.charpoly =
            (X - C (d 0)) * ∏ j : Fin n, (X - C (d j.succ)) := by
        have hdiag_tri : (Matrix.diagonal fun _ : Fin 1 ↦ d 0).IsUpperTriangular := by
          intro i j hij
          fin_cases i; fin_cases j
          exact False.elim (lt_irrefl _ hij)
        have h1 : Mblk.charpoly = (X - C (d 0)) * M₂₂.charpoly := by
          rw [hMblk_eq, Matrix.charpoly_fromBlocks_zero₂₁]
          congr 1
          rw [Matrix.charpoly_of_isUpperTriangular _ hdiag_tri]
          simp
        rw [← h1, hMblk_char, hM'_char, hchar, Fin.prod_univ_succ]
      have hlin_ne : (X - C (d 0) : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero (d 0)
      have hM₂₂_char : M₂₂.charpoly = ∏ j : Fin n, (X - C (d j.succ)) :=
        mul_left_cancel₀ hlin_ne hchar_prod
      obtain ⟨U₂, T₂, hU₂_unit, hT₂_tri, hT₂_diag, hM₂₂_eq⟩ :=
        exists_unitary_upperTriangular_of_charpoly_eq_prod_fin M₂₂ (fun j ↦ d j.succ) hM₂₂_char
      have hU₂UH : U₂ * U₂ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU₂_unit)
      let Wblk : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 0 U₂
      let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Wblk.submatrix e.symm e.symm
      have hW_unit : W ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
        have h := (Matrix.reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff e
          (A := (1 : Matrix (Fin 1) (Fin 1) ℂ)) (B := U₂)).mpr ⟨one_mem _, hU₂_unit⟩
        simpa [W, Wblk, Matrix.reindex_apply] using h
      let Tblk : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
        Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 ↦ d 0) (B₁₂ * U₂) 0 T₂
      let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Tblk.submatrix e.symm e.symm
      have hT_tri : T.IsUpperTriangular := by
        intro i j hij
        rcases h1 : e.symm i with i1 | i2 <;> rcases h2 : e.symm j with j1 | j2
        · fin_cases i1; fin_cases j1
          have : i = j := e.symm.injective (h1.trans h2.symm)
          subst this
          exact False.elim (lt_irrefl _ hij)
        · fin_cases i1
          have hi0 : i = 0 := e.symm.injective (h1.trans (e.symm_apply_eq.mpr he_inl.symm).symm)
          subst hi0
          exact False.elim (Nat.not_lt_zero _ hij)
        · simp [T, Tblk, h1, h2, Matrix.fromBlocks]
        · have hi : i = i2.succ :=
            e.symm.injective (h1.trans (e.symm_apply_eq.mpr (he_inr i2).symm).symm)
          have hj : j = j2.succ :=
            e.symm.injective (h2.trans (e.symm_apply_eq.mpr (he_inr j2).symm).symm)
          subst hi hj
          have hij' : j2 < i2 := Nat.lt_of_succ_lt_succ hij
          simpa [T, Tblk, h1, h2, Matrix.fromBlocks] using hT₂_tri hij'
      have hT_diag : ∀ j : Fin (n + 1), T j j = d j := by
        refine Fin.cases ?_ ?_
        · have he0 : e.symm (0 : Fin (n + 1)) = Sum.inl 0 := e.symm_apply_eq.mpr he_inl.symm
          simp [T, Tblk, he0, Matrix.fromBlocks]
        · intro j
          have hej : e.symm j.succ = Sum.inr j := e.symm_apply_eq.mpr (he_inr j).symm
          simpa [T, Tblk, hej, Matrix.fromBlocks] using hT₂_diag j
      have hMblk_factor : Mblk = Wblk * Tblk * Wblkᴴ := by
        have hWblkH : Wblkᴴ = Matrix.fromBlocks 1 0 0 U₂ᴴ := by
          simp [Wblk, Matrix.fromBlocks_conjTranspose]
        rw [hMblk_eq, hWblkH]
        simp only [Wblk, Tblk, Matrix.fromBlocks_multiply]
        ext a b
        rcases a with a1 | a2 <;> rcases b with b1 | b2 <;>
          simp [Matrix.mul_assoc, hU₂UH, hM₂₂_eq]
      have hM'_factor : M' = W * T * Wᴴ := by
        have hWT : (W * T * Wᴴ).submatrix e e = Wblk * Tblk * Wblkᴴ := by
          ext a b
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, W, T,
            Equiv.symm_apply_apply]
          have hsum1 : ∀ x : Fin 1 ⊕ Fin n,
              (∑ k : Fin (n + 1), Wblk a (e.symm k) * Tblk (e.symm k) x) =
                ∑ k : Fin 1 ⊕ Fin n, Wblk a k * Tblk k x := fun x ↦
            Equiv.sum_comp e.symm fun k ↦ Wblk a k * Tblk k x
          simp only [hsum1]
          exact Equiv.sum_comp e.symm fun k ↦
            (∑ k₁ : Fin 1 ⊕ Fin n, Wblk a k₁ * Tblk k₁ k) * star (Wblk b k)
        have hsub : M'.submatrix e e = (W * T * Wᴴ).submatrix e e := by
          rw [hWT, ← hMblk_factor]
        ext i j
        have hij := congrFun (congrFun hsub (e.symm i)) (e.symm j)
        simpa using hij
      refine ⟨V * W, T, mul_mem hV_unit hW_unit, hT_tri, hT_diag, ?_⟩
      calc
        M = 1 * M * 1 := by simp
        _ = (V * Vᴴ) * M * (V * Vᴴ) := by rw [hVVH]
        _ = V * M' * Vᴴ := by simp [M', Matrix.mul_assoc]
        _ = V * (W * T * Wᴴ) * Vᴴ := by rw [hM'_factor]
        _ = (V * W) * T * (V * W)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp [Matrix.mul_assoc]

/-- Schur unitary upper-triangularization for any finite linearly ordered index type `ι`
(Section 3, Eq. (503) of `arXiv:2311.00849v1`). -/
theorem exists_unitary_upperTriangular_of_charpoly_eq_prod
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (M : Matrix ι ι ℂ) (d : ι → ℂ)
    (hchar : M.charpoly = ∏ j : ι, (X - C (d j))) :
    ∃ U T : Matrix ι ι ℂ,
      U ∈ Matrix.unitaryGroup ι ℂ ∧
      T.IsUpperTriangular ∧
      (∀ j : ι, T j j = d j) ∧
      M = U * T * Uᴴ := by
  let o : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let M₀ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := M.submatrix o.symm o.symm
  let d₀ : Fin (Fintype.card ι) → ℂ := fun j ↦ d (o.symm j)
  have hchar₀ : M₀.charpoly = ∏ j : Fin (Fintype.card ι), (X - C (d₀ j)) := by
    have hsub : M₀.charpoly = M.charpoly := charpoly_submatrix_equiv_aux M o.symm.toEquiv
    rw [hsub, hchar]
    exact (Equiv.prod_comp o.symm.toEquiv fun j ↦ (X - C (d j))).symm
  obtain ⟨U₀, T₀, hU₀_unit, hT₀_tri, hT₀_diag, hM₀_eq⟩ :=
    exists_unitary_upperTriangular_of_charpoly_eq_prod_fin M₀ d₀ hchar₀
  let U : Matrix ι ι ℂ := U₀.submatrix o o
  let T : Matrix ι ι ℂ := T₀.submatrix o o
  have hU_unit : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU₀_unit ⊢
    ext i j
    have hij := congrFun (congrFun hU₀_unit (o i)) (o j)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      U, Matrix.submatrix_apply] at hij ⊢
    have h1 : (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) (o i) (o j) =
        (1 : Matrix ι ι ℂ) i j := by
      by_cases h : i = j
      · subst h; simp
      · have ho : o i ≠ o j := fun h' ↦ h (o.injective h')
        simp [h, ho]
    rw [← h1]
    exact (Equiv.sum_comp o.toEquiv fun k ↦ U₀ (o i) k * star (U₀ (o j) k)).trans hij
  have hT_tri : T.IsUpperTriangular := by
    intro i j hij
    exact hT₀_tri (o.lt_iff_lt.mpr hij)
  have hT_diag : ∀ j : ι, T j j = d j := fun j ↦ by
    dsimp [T]
    rw [hT₀_diag (o j)]
    dsimp [d₀]
    exact congrArg d (o.symm_apply_apply j)
  have hM_eq : M = U * T * Uᴴ := by
    ext i j
    have hij := congrFun (congrFun hM₀_eq (o i)) (o j)
    simp only [M₀, U, T, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      at hij ⊢
    simp only [o.symm_apply_apply] at hij
    have hsum1 : ∀ x : ι,
        (∑ k : ι, U₀ (o i) (o k) * T₀ (o k) (o x)) =
          ∑ k : Fin (Fintype.card ι), U₀ (o i) k * T₀ k (o x) := fun x ↦
      Equiv.sum_comp o.toEquiv fun k ↦ U₀ (o i) k * T₀ k (o x)
    simp only [hsum1]
    exact hij.trans
      (Equiv.sum_comp o.toEquiv fun k ↦
        (∑ k₁ : Fin (Fintype.card ι), U₀ (o i) k₁ * T₀ k₁ k) * star (U₀ (o j) k)).symm
  exact ⟨U, T, hU_unit, hT_tri, hT_diag, hM_eq⟩

end SchurTriangulation

section UnitaryLogarithm

/-- Any upper-triangular unitary matrix over `ℂ` is diagonal and has unit-modulus diagonal
entries. -/
theorem diagonal_of_isUpperTriangular_of_mem_unitaryGroup {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT_tri : T.IsUpperTriangular)
    (hT_unit : T ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (∀ i j : Fin n, i ≠ j → T i j = 0) ∧ (∀ j : Fin n, ‖T j j‖ = 1) := by
  have hTHT : Tᴴ * T = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hT_unit)
  have hTTH : T * Tᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hT_unit)
  have hcol_norm : ∀ k : Fin n, ∑ i : Fin n, ‖T i k‖ ^ 2 = 1 := by
    intro k
    have hk := congrArg Complex.re (congrFun (congrFun hTHT k) k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re] at hk
    have hterm : ∀ i : Fin n, ((starRingEnd ℂ) (T i k) * T i k).re = ‖T i k‖ ^ 2 := by
      intro i
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa [hterm] using hk
  have hrow_norm : ∀ k : Fin n, ∑ j : Fin n, ‖T k j‖ ^ 2 = 1 := by
    intro k
    have hk := congrArg Complex.re (congrFun (congrFun hTTH k) k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re] at hk
    have hterm : ∀ j : Fin n, (T k j * (starRingEnd ℂ) (T k j)).re = ‖T k j‖ ^ 2 := by
      intro j
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa [hterm] using hk
  have hmain : ∀ k : Fin n, (∀ j : Fin n, k ≠ j → T k j = 0) ∧ ‖T k k‖ = 1 := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have hcol_zero : ∀ i : Fin n, i ≠ k → T i k = 0 := by
        intro i hik
        rcases lt_or_gt_of_ne hik with hilt | higt
        · exact (ih i hilt).1 k hilt.ne
        · exact hT_tri higt
      have hdiag_sq : ‖T k k‖ ^ 2 = 1 := by
        have hc := hcol_norm k
        rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hcol_zero i hik])
          (fun hk_not ↦ False.elim (hk_not (Finset.mem_univ k)))] at hc
        exact hc
      have hdiag_norm : ‖T k k‖ = 1 := by
        have hpos : 0 ≤ ‖T k k‖ := norm_nonneg _
        nlinarith
      have hrow_zero : ∀ j : Fin n, k ≠ j → T k j = 0 := by
        intro j hkj
        have hr := hrow_norm k
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖T k j‖ ^ 2) (Finset.mem_univ k),
          hdiag_sq] at hr
        have hsum0 : ∑ j ∈ Finset.univ.erase k, ‖T k j‖ ^ 2 = 0 := by linarith
        have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).mp hsum0 j hmem
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
      exact ⟨hrow_zero, hdiag_norm⟩
  exact ⟨fun i j hij ↦ (hmain i).1 j hij, fun j ↦ (hmain j).2⟩

private theorem submatrix_pow_aux {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α α ℂ) (e : β ≃ α) :
    ∀ m : ℕ, (M ^ m).submatrix e e = (M.submatrix e e) ^ m
  | 0 => by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
        simp [hij, heij]
  | m + 1 => by
      rw [pow_succ, pow_succ, ← submatrix_pow_aux M e m]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp e fun k ↦ (M ^ m) (e i) k * M k (e j)).symm

private theorem exp_submatrix_equiv_aux {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α α ℂ) (e : β ≃ α) :
    (NormedSpace.exp M).submatrix e e = NormedSpace.exp (M.submatrix e e) := by
  open scoped Matrix.Norms.Operator in
  let g : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap
  have hs_pow : HasSum (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • M ^ m) (NormedSpace.exp M) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    convert (NormedSpace.expSeries_summable (𝕂 := ℂ) M).hasSum
    · rfl
    · exact (NormedSpace.expSeries_apply_eq M _).symm
    · rfl
    · exact (NormedSpace.expSeries_apply_eq M _).symm
  have hg_exp : g (NormedSpace.exp M) = NormedSpace.exp (M.submatrix e e) := by
    rw [← (hs_pow.map g (LinearMap.continuous_of_finiteDimensional g)).tsum_eq,
      NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    congr 1
    ext m i j
    simp only [Function.comp_apply, g]
    rw [← submatrix_pow_aux]
    rfl
  exact hg_exp

private theorem exp_diagonal_complex_aux {n : ℕ} (v : Fin n → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun j ↦ Complex.exp (v j)) := by
  open scoped Matrix.Norms.Operator in
  let d : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal v
  have hs_pow : HasSum (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • d ^ m) (NormedSpace.exp d) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    convert (NormedSpace.expSeries_summable (𝕂 := ℂ) d).hasSum
    · rfl
    · exact (NormedSpace.expSeries_apply_eq d _).symm
    · rfl
    · exact (NormedSpace.expSeries_apply_eq d _).symm
  ext i j
  let pij : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpij_cont : Continuous pij := (continuous_apply j).comp (continuous_apply i)
  have h_entry : (NormedSpace.exp d) i j =
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ • ((d ^ m) i j) :=
    ((hs_pow.map pij hpij_cont).tsum_eq).symm
  change (NormedSpace.exp d) i j = _
  rw [h_entry]
  have hpow : ∀ m : ℕ, d ^ m = Matrix.diagonal (fun k ↦ v k ^ m) := fun m ↦ Matrix.diagonal_pow v m
  by_cases hij : i = j
  · subst hij
    simp only [hpow, Matrix.diagonal_apply_eq]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  · simp [hpow, hij]

/-- Skew-Hermitian logarithm on `Fin n` (Section 3, Eq. (545) of `arXiv:2311.00849v1`). -/
theorem exists_skewAdjoint_exp_eq_of_mem_unitaryGroup_fin {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ K : Matrix (Fin n) (Fin n) ℂ,
      Kᴴ = -K ∧
      NormedSpace.exp K = U ∧
      ∀ r : ℝ, NormedSpace.exp (r • K) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  obtain ⟨lam, _, hlam_prod⟩ := Matrix.exists_continuous_eigenvalues_Icc
    (A := fun _ : ℝ ↦ U) (a := 0) (b := 1) continuousOn_const
  have hchar : U.charpoly = ∏ j : Fin n, (X - C (lam j 0)) :=
    hlam_prod 0 (Set.left_mem_Icc.mpr zero_le_one)
  obtain ⟨V, T, hV_unit, hT_tri, _, hU_eq⟩ :=
    exists_unitary_upperTriangular_of_charpoly_eq_prod_fin U (fun j ↦ lam j 0) hchar
  have hVVH : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV_unit)
  have hVHV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_unit)
  have hVH_unit : Vᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using hVHV
  have hT_unit : T ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    have hT_eq : T = Vᴴ * U * V := by
      calc
        T = (Vᴴ * V) * T * (Vᴴ * V) := by rw [hVHV]; simp
        _ = Vᴴ * (V * T * Vᴴ) * V := by simp [Matrix.mul_assoc]
        _ = Vᴴ * U * V := by rw [← hU_eq]
    rw [hT_eq]
    exact mul_mem (mul_mem hVH_unit hU) hV_unit
  obtain ⟨hT_offdiag, hT_diag_norm⟩ :=
    diagonal_of_isUpperTriangular_of_mem_unitaryGroup hT_tri hT_unit
  have hT_diag : T = Matrix.diagonal fun j ↦ T j j := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hT_offdiag i j hij]
  let θ : Fin n → ℝ := fun j ↦ Complex.arg (T j j)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ (θ j : ℂ) * Complex.I
  let K : Matrix (Fin n) (Fin n) ℂ := V * D * Vᴴ
  have hD_skew : Dᴴ = -D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Matrix.conjTranspose_apply, mul_comm]
    · simp [D, hij, Ne.symm hij]
  have hK_skew : Kᴴ = -K := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_skew]
    simp [Matrix.mul_assoc]
  let uVH : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨Vᴴ, V, hVHV, hVVH⟩
  have hK_exp : NormedSpace.exp K = U := by
    have hconj : K = (↑uVH⁻¹ : Matrix _ _ ℂ) * D * (uVH : Matrix _ _ ℂ) := rfl
    rw [hconj, Matrix.exp_units_conj']
    dsimp [D]
    rw [exp_diagonal_complex_aux]
    have hexp_diag : (Matrix.diagonal fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) = T := by
      rw [hT_diag]
      congr 1
      ext j
      have hpol := Complex.norm_mul_exp_arg_mul_I (T j j)
      rw [hT_diag_norm j, Complex.ofReal_one, one_mul] at hpol
      exact hpol
    rw [hexp_diag]
    exact hU_eq.symm
  refine ⟨K, hK_skew, hK_exp, fun r ↦ Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hK_skew r⟩

/-- Every unitary matrix `U : Matrix ι ι ℂ` admits a skew-Hermitian logarithm `K : Matrix ι ι ℂ`
(`Kᴴ = -K`) such that `NormedSpace.exp K = U` and
`NormedSpace.exp (r • K) ∈ Matrix.unitaryGroup ι ℂ` for all `r : ℝ`
(Section 3, Eq. (545) of `arXiv:2311.00849v1`). -/
theorem exists_skewAdjoint_exp_eq_of_mem_unitaryGroup
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ K : Matrix ι ι ℂ,
      Kᴴ = -K ∧
      NormedSpace.exp K = U ∧
      ∀ r : ℝ, NormedSpace.exp (r • K) ∈ Matrix.unitaryGroup ι ℂ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let U₀ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := U.submatrix e.symm e.symm
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    ext i j
    have hij := congrFun (congrFun hU (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      U₀, Matrix.submatrix_apply] at hij ⊢
    have h1 : (1 : Matrix ι ι ℂ) (e.symm i) (e.symm j) =
        (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) i j := by
      by_cases h : i = j
      · subst h; simp
      · have he : e.symm i ≠ e.symm j := fun h' ↦ h (e.symm.injective h')
        simp [h, he]
    rw [← h1]
    exact (Equiv.sum_comp e.symm fun k ↦ U (e.symm i) k * star (U (e.symm j) k)).trans hij
  obtain ⟨K₀, hK₀_skew, hK₀_exp, _⟩ := exists_skewAdjoint_exp_eq_of_mem_unitaryGroup_fin hU₀
  let K : Matrix ι ι ℂ := K₀.submatrix e e
  have hK_skew : Kᴴ = -K := by
    ext i j
    have hij := congrFun (congrFun hK₀_skew (e i)) (e j)
    simpa [K] using hij
  have hK_exp : NormedSpace.exp K = U := by
    rw [← exp_submatrix_equiv_aux K₀ e, hK₀_exp]
    ext i j
    dsimp [U₀]
    simp only [e.symm_apply_apply]
  refine ⟨K, hK_skew, hK_exp, fun r ↦ Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hK_skew r⟩

end UnitaryLogarithm

end Papers.arxiv_2311_00849
