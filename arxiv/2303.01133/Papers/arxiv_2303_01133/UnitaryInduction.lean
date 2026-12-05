module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01133.General
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Inductive Descent for Unitary Groups

This module provides block-diagonal centralizer descent and congruence isomorphisms for unitary
groups used in Section 5 (`uni.tex`) of `arXiv:2303.01133`. All proofs use only standard Lean
axioms.

## Main declarations

- `isAcceptable_unitary_identity_of_succ`: inductive descent from `U(n + 1, K)` to `U(n, K)` for
  the identity Hermitian form whenever a nontrivial finite-order norm-one unit exists.
- `isAcceptable_unitary_antiDiag_of_add_two`: step-two inductive descent from `U(n + 2, K)` to
  `U(n, K)` for the anti-diagonal form whenever a `σ`-fixed finite-order unit `u` with `u ^ 2 ≠ 1`
  exists.
- `unitaryAntiDiagEquivIdentity`: explicit congruence isomorphism between the anti-diagonal and
  identity orthogonal/unitary groups over an algebraically closed field of characteristic not two.

## Source correspondence

- `uni.tex:2-27` (`lem:unitary-induction`): `isAcceptable_unitary_identity_of_succ`,
  `isAcceptable_unitary_antiDiag_of_add_two`, and `unitaryAntiDiagEquivIdentity`.
-/

public section

namespace Papers.arxiv_2303_01133

open scoped Matrix

universe u

section UnitaryInduction

private theorem exists_sq_eq_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] (c : K) :
    ∃ r : K, r ^ 2 = c :=
  IsAlgClosed.exists_pow_nat_eq c (by decide)

private theorem submatrix_equiv_mul {α β : Type*} [Fintype α] [Fintype β] {K : Type u} [Field K]
    (e : α ≃ β) (A B : Matrix β β K) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun x ↦ A (e i) x * B x (e j)

private theorem submatrix_equiv_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : Type u} [Field K] (e : α ≃ β) :
    (1 : Matrix β β K).submatrix e e = 1 := by
  ext i j
  simp [Matrix.one_apply]

private theorem submatrix_symm_self {α β : Type*} {K : Type u} (e : α ≃ β) (A : Matrix β β K) :
    (A.submatrix e e).submatrix e.symm e.symm = A := by
  ext i j
  simp

private theorem submatrix_self_symm {α β : Type*} {K : Type u} (e : α ≃ β) (A : Matrix α α K) :
    (A.submatrix e.symm e.symm).submatrix e e = A := by
  ext i j
  simp

private theorem submatrix_equiv_inj {α β : Type*} {K : Type u} (e : α ≃ β)
    {A B : Matrix α α K} (h : A.submatrix e.symm e.symm = B.submatrix e.symm e.symm) :
    A = B := by
  have h' := congrArg (fun M : Matrix β β K ↦ M.submatrix e e) h
  simpa only [submatrix_self_symm] using h'

private theorem fromBlocks_map_diag {α β : Type*} {K : Type u} [Field K] (σ : K →+* K)
    (A : Matrix α α K) (D : Matrix β β K) :
    (Matrix.fromBlocks A 0 0 D).map σ = Matrix.fromBlocks (A.map σ) 0 0 (D.map σ) := by
  ext (i | i) (j | j) <;> simp

private theorem eq_fromBlocks_diag_of_comm {n k : ℕ} {K : Type u} [Field K]
    {D₂ : Matrix (Fin k) (Fin k) K} (hD₂ : IsUnit (D₂ - 1))
    {N : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K}
    (hcomm : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ * N =
      N * Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂) :
    N = Matrix.fromBlocks N.toBlocks₁₁ 0 0 N.toBlocks₂₂ ∧
      D₂ * N.toBlocks₂₂ = N.toBlocks₂₂ * D₂ := by
  obtain ⟨E, hE⟩ := hD₂
  have hblocks :
      Matrix.fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ (D₂ * N.toBlocks₂₁) (D₂ * N.toBlocks₂₂) =
      Matrix.fromBlocks N.toBlocks₁₁ (N.toBlocks₁₂ * D₂) N.toBlocks₂₁ (N.toBlocks₂₂ * D₂) := by
    have h := hcomm
    conv_lhs at h => rw [← Matrix.fromBlocks_toBlocks N]
    conv_rhs at h => rw [← Matrix.fromBlocks_toBlocks N]
    simpa only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add] using h
  rw [Matrix.fromBlocks_inj] at hblocks
  obtain ⟨_, h12, h21, h22⟩ := hblocks
  have h12_zero : N.toBlocks₁₂ = 0 := by
    have hmul0 : N.toBlocks₁₂ * (D₂ - 1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← h12, sub_self]
    calc
      N.toBlocks₁₂ = N.toBlocks₁₂ * 1 := (Matrix.mul_one _).symm
      _ = N.toBlocks₁₂ * (E.val * E.inv) := by rw [E.val_inv]
      _ = (N.toBlocks₁₂ * (D₂ - 1)) * E.inv := by rw [hE, Matrix.mul_assoc]
      _ = 0 := by rw [hmul0, Matrix.zero_mul]
  have h21_zero : N.toBlocks₂₁ = 0 := by
    have hmul0 : (D₂ - 1) * N.toBlocks₂₁ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, h21, sub_self]
    calc
      N.toBlocks₂₁ = 1 * N.toBlocks₂₁ := (Matrix.one_mul _).symm
      _ = (E.inv * E.val) * N.toBlocks₂₁ := by rw [E.inv_val]
      _ = E.inv * ((D₂ - 1) * N.toBlocks₂₁) := by rw [hE, Matrix.mul_assoc]
      _ = 0 := by rw [hmul0, Matrix.mul_zero]
  refine ⟨?_, h22⟩
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
  rw [h12_zero, h21_zero]

private theorem isAcceptable_unitaryGroup_left_of_blockDiag
    {K : Type u} [Field K] (σ : K →+* K) {m n k : ℕ}
    (e : Fin m ≃ Fin n ⊕ Fin k)
    (H : Matrix (Fin m) (Fin m) K)
    (H₁ : Matrix (Fin n) (Fin n) K) (H₂ : Matrix (Fin k) (Fin k) K)
    (hH : H.submatrix e.symm e.symm = Matrix.fromBlocks H₁ 0 0 H₂)
    (d₂ : BruhatTits.unitaryGroup σ H₂) (hd₂_fin : IsOfFinOrder d₂)
    (hd₂_sub : IsUnit (((d₂ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) - 1))
    (hacc : IsAcceptable (BruhatTits.unitaryGroup σ H)) :
    IsAcceptable (BruhatTits.unitaryGroup σ H₁) := by
  let D₂ : Matrix (Fin k) (Fin k) K := ((d₂ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
  let D₂i : Matrix (Fin k) (Fin k) K :=
    (((d₂⁻¹ : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
  have hD₂1 : D₂ * D₂i = 1 := by
    change ((d₂ : GL (Fin k) K) * (d₂ : GL (Fin k) K)⁻¹ : Matrix (Fin k) (Fin k) K) = 1
    simp
  have hD₂2 : D₂i * D₂ = 1 := by
    change ((d₂ : GL (Fin k) K)⁻¹ * (d₂ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = 1
    simp
  let a_gl : GL (Fin m) K :=
    ⟨(Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂).submatrix e e,
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂i).submatrix e e,
      by
        rw [submatrix_equiv_mul, Matrix.fromBlocks_multiply]
        simp [hD₂1, Matrix.fromBlocks_one],
      by
        rw [submatrix_equiv_mul, Matrix.fromBlocks_multiply]
        simp [hD₂2, Matrix.fromBlocks_one]⟩
  have ha_mem : a_gl ∈ BruhatTits.unitaryGroup σ H := by
    rw [BruhatTits.mem_unitaryGroup_iff]
    apply submatrix_equiv_inj e
    have hd₂_U : (D₂.map σ)ᵀ * H₂ * D₂ = H₂ :=
      (BruhatTits.mem_unitaryGroup_iff (σ := σ) (H := H₂) (g := (d₂ : GL (Fin k) K))).mp d₂.2
    rw [← submatrix_equiv_mul e.symm, ← submatrix_equiv_mul e.symm, hH]
    change ((((Matrix.fromBlocks 1 0 0 D₂).submatrix e e).map σ)ᵀ).submatrix e.symm e.symm *
        Matrix.fromBlocks H₁ 0 0 H₂ *
        ((Matrix.fromBlocks 1 0 0 D₂).submatrix e e).submatrix e.symm e.symm =
      Matrix.fromBlocks H₁ 0 0 H₂
    have hmap_sub :
        ((((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂).submatrix e e).map σ)ᵀ
            ).submatrix e.symm e.symm =
          Matrix.fromBlocks 1 0 0 (D₂.map σ)ᵀ := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]
    rw [hmap_sub, submatrix_symm_self, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hd₂_U]
  let a : BruhatTits.unitaryGroup σ H := ⟨a_gl, ha_mem⟩
  have ha_fin : IsOfFinOrder a := by
    obtain ⟨r, hr, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hd₂_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨r, hr, ?_⟩
    have hval : ∀ t : ℕ, (((a ^ t : BruhatTits.unitaryGroup σ H) : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) =
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0
          (((d₂ ^ t : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) :
            Matrix (Fin k) (Fin k) K)).submatrix e e := by
      intro t
      induction t with
      | zero => simp [Matrix.fromBlocks_one]
      | succ t ih =>
        rw [pow_succ, Subgroup.coe_mul, Units.val_mul, ih]
        change (Matrix.fromBlocks 1 0 0 _).submatrix e e *
            (Matrix.fromBlocks 1 0 0 D₂).submatrix e e = _
        rw [submatrix_equiv_mul, Matrix.fromBlocks_multiply]
        simp [pow_succ, D₂]
    apply Subtype.ext
    apply Units.ext
    rw [hval r, hpow]
    simp [Matrix.fromBlocks_one]
  have hcent_acc :
      IsAcceptable (Subgroup.centralizer ({a} : Set (BruhatTits.unitaryGroup σ H))) :=
    isAcceptable_centralizer_of_isOfFinOrder hacc ha_fin
  let toBlock :
      BruhatTits.unitaryGroup σ H₁ ×
          Subgroup.centralizer ({d₂} : Set (BruhatTits.unitaryGroup σ H₂)) →
        Subgroup.centralizer ({a} : Set (BruhatTits.unitaryGroup σ H)) :=
    fun ⟨g₁, g₂⟩ ↦
      let A := ((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      let Ai := (((g₁⁻¹ : BruhatTits.unitaryGroup σ H₁) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      let D := (((g₂.1 : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
      let Di :=
        (((g₂.1⁻¹ : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
      have hA1 : A * Ai = 1 := by
        change ((g₁ : GL (Fin n) K) * (g₁ : GL (Fin n) K)⁻¹ : Matrix (Fin n) (Fin n) K) = 1
        simp
      have hA2 : Ai * A = 1 := by
        change ((g₁ : GL (Fin n) K)⁻¹ * (g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
        simp
      have hD1 : D * Di = 1 := by
        change ((g₂.1 : GL (Fin k) K) * (g₂.1 : GL (Fin k) K)⁻¹ : Matrix (Fin k) (Fin k) K) = 1
        simp
      have hD2 : Di * D = 1 := by
        change ((g₂.1 : GL (Fin k) K)⁻¹ * (g₂.1 : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = 1
        simp
      let M_gl : GL (Fin m) K :=
        ⟨(Matrix.fromBlocks A 0 0 D).submatrix e e,
          (Matrix.fromBlocks Ai 0 0 Di).submatrix e e,
          by
            rw [submatrix_equiv_mul, Matrix.fromBlocks_multiply]
            simp [hA1, hD1, Matrix.fromBlocks_one],
          by
            rw [submatrix_equiv_mul, Matrix.fromBlocks_multiply]
            simp [hA2, hD2, Matrix.fromBlocks_one]⟩
      have hM_mem : M_gl ∈ BruhatTits.unitaryGroup σ H := by
        rw [BruhatTits.mem_unitaryGroup_iff]
        apply submatrix_equiv_inj e
        have hg₁_U : (A.map σ)ᵀ * H₁ * A = H₁ :=
          (BruhatTits.mem_unitaryGroup_iff (σ := σ) (H := H₁) (g := (g₁ : GL (Fin n) K))).mp g₁.2
        have hg₂_U : (D.map σ)ᵀ * H₂ * D = H₂ :=
          (BruhatTits.mem_unitaryGroup_iff (σ := σ) (H := H₂) (g := (g₂.1 : GL (Fin k) K))).mp
            g₂.1.2
        rw [← submatrix_equiv_mul e.symm, ← submatrix_equiv_mul e.symm, hH]
        have hmap_sub :
            ((((Matrix.fromBlocks A 0 0 D).submatrix e e).map σ)ᵀ).submatrix e.symm e.symm =
              Matrix.fromBlocks (A.map σ)ᵀ 0 0 (D.map σ)ᵀ := by
          ext (i | i) (j | j) <;> simp
        change ((((Matrix.fromBlocks A 0 0 D).submatrix e e).map σ)ᵀ).submatrix e.symm e.symm *
            Matrix.fromBlocks H₁ 0 0 H₂ *
            ((Matrix.fromBlocks A 0 0 D).submatrix e e).submatrix e.symm e.symm =
          Matrix.fromBlocks H₁ 0 0 H₂
        rw [hmap_sub, submatrix_symm_self, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp [hg₁_U, hg₂_U]
      have hM_cent :
          (⟨M_gl, hM_mem⟩ : BruhatTits.unitaryGroup σ H) ∈ Subgroup.centralizer ({a} : Set _) := by
        rw [Subgroup.mem_centralizer_iff]
        rintro x rfl
        apply Subtype.ext
        apply Units.ext
        have hDcomm : D₂ * D = D * D₂ := by
          have hc := g₂.2 d₂ rfl
          have hc' := congrArg (fun z : BruhatTits.unitaryGroup σ H₂ ↦
            ((z : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)) hc
          simpa [D₂, D] using hc'
        change (Matrix.fromBlocks 1 0 0 D₂).submatrix e e *
            (Matrix.fromBlocks A 0 0 D).submatrix e e =
          (Matrix.fromBlocks A 0 0 D).submatrix e e *
            (Matrix.fromBlocks 1 0 0 D₂).submatrix e e
        rw [submatrix_equiv_mul, submatrix_equiv_mul, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_multiply]
        simp [hDcomm]
      ⟨⟨M_gl, hM_mem⟩, hM_cent⟩
  let fromBlock :
      Subgroup.centralizer ({a} : Set (BruhatTits.unitaryGroup σ H)) →
        BruhatTits.unitaryGroup σ H₁ ×
          Subgroup.centralizer ({d₂} : Set (BruhatTits.unitaryGroup σ H₂)) :=
    fun x ↦
      let M := (((x.1 : BruhatTits.unitaryGroup σ H) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
      let Mi := (((x.1⁻¹ : BruhatTits.unitaryGroup σ H) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
      let N := M.submatrix e.symm e.symm
      let Ni := Mi.submatrix e.symm e.symm
      have hcomm : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ * N =
          N * Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ := by
        have h := x.2 a rfl
        have h' := congrArg (fun z : BruhatTits.unitaryGroup σ H ↦
          (((z : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm) h
        have ha_sub : ((a_gl : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm =
            Matrix.fromBlocks 1 0 0 D₂ := submatrix_symm_self e _
        simpa only [Subgroup.coe_mul, Units.val_mul, ← submatrix_equiv_mul e.symm, a, ha_sub]
          using h'
      have hcomm_i : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ * Ni =
          Ni * Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ := by
        have h : a * x.1⁻¹ = x.1⁻¹ * a := by
          have hx := x.2 a rfl
          calc
            a * x.1⁻¹ = x.1⁻¹ * (x.1 * a) * x.1⁻¹ := by group
            _ = x.1⁻¹ * (a * x.1) * x.1⁻¹ := by rw [← hx]
            _ = x.1⁻¹ * a := by group
        have h' := congrArg (fun z : BruhatTits.unitaryGroup σ H ↦
          (((z : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm) h
        have ha_sub : ((a_gl : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm =
            Matrix.fromBlocks 1 0 0 D₂ := submatrix_symm_self e _
        simpa only [Subgroup.coe_mul, Units.val_mul, ← submatrix_equiv_mul e.symm, a, ha_sub]
          using h'
      have hN_blk := eq_fromBlocks_diag_of_comm hd₂_sub hcomm
      have hNi_blk := eq_fromBlocks_diag_of_comm hd₂_sub hcomm_i
      have hNN1 : N * Ni = 1 := by
        rw [submatrix_equiv_mul e.symm]
        have hMM : M * Mi = 1 := by
          change ((x.1 : GL (Fin m) K) * (x.1 : GL (Fin m) K)⁻¹ : Matrix (Fin m) (Fin m) K) = 1
          simp
        rw [hMM, submatrix_equiv_one]
      have hNN2 : Ni * N = 1 := by
        rw [submatrix_equiv_mul e.symm]
        have hMM : Mi * M = 1 := by
          change ((x.1 : GL (Fin m) K)⁻¹ * (x.1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1
          simp
        rw [hMM, submatrix_equiv_one]
      have hmul1 : N.toBlocks₁₁ * Ni.toBlocks₁₁ = 1 ∧ N.toBlocks₂₂ * Ni.toBlocks₂₂ = 1 := by
        have h := hNN1
        rw [hN_blk.1, hNi_blk.1, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_inj] at h
        exact ⟨h.1, h.2.2.2⟩
      have hmul2 : Ni.toBlocks₁₁ * N.toBlocks₁₁ = 1 ∧ Ni.toBlocks₂₂ * N.toBlocks₂₂ = 1 := by
        have h := hNN2
        rw [hN_blk.1, hNi_blk.1, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_inj] at h
        exact ⟨h.1, h.2.2.2⟩
      have hU_blocks :
          (N.toBlocks₁₁.map σ)ᵀ * H₁ * N.toBlocks₁₁ = H₁ ∧
          (N.toBlocks₂₂.map σ)ᵀ * H₂ * N.toBlocks₂₂ = H₂ := by
        have hU : (M.map σ)ᵀ * H * M = H :=
          (BruhatTits.mem_unitaryGroup_iff (σ := σ) (H := H) (g := (x.1 : GL (Fin m) K))).mp x.1.2
        have hU_sub : (N.map σ)ᵀ * Matrix.fromBlocks H₁ 0 0 H₂ * N =
            Matrix.fromBlocks H₁ 0 0 H₂ := by
          have h1 := congrArg (fun Z : Matrix (Fin m) (Fin m) K ↦ Z.submatrix e.symm e.symm) hU
          rw [← submatrix_equiv_mul e.symm, ← submatrix_equiv_mul e.symm, hH] at h1
          have htr : ((M.map σ)ᵀ).submatrix e.symm e.symm = (N.map σ)ᵀ := by ext i j; rfl
          rwa [htr] at h1
        rw [hN_blk.1, fromBlocks_map_diag, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hU_sub
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.fromBlocks_inj] at hU_sub
        exact ⟨hU_sub.1, hU_sub.2.2.2⟩
      let A_gl : GL (Fin n) K := ⟨N.toBlocks₁₁, Ni.toBlocks₁₁, hmul1.1, hmul2.1⟩
      have hA_mem : A_gl ∈ BruhatTits.unitaryGroup σ H₁ := by
        rw [BruhatTits.mem_unitaryGroup_iff]; exact hU_blocks.1
      let D_gl : GL (Fin k) K := ⟨N.toBlocks₂₂, Ni.toBlocks₂₂, hmul1.2, hmul2.2⟩
      have hD_mem : D_gl ∈ BruhatTits.unitaryGroup σ H₂ := by
        rw [BruhatTits.mem_unitaryGroup_iff]; exact hU_blocks.2
      have hD_cent : (⟨D_gl, hD_mem⟩ : BruhatTits.unitaryGroup σ H₂) ∈
          Subgroup.centralizer ({d₂} : Set _) := by
        rw [Subgroup.mem_centralizer_iff]
        rintro y rfl
        apply Subtype.ext
        apply Units.ext
        exact hN_blk.2
      (⟨A_gl, hA_mem⟩, ⟨⟨D_gl, hD_mem⟩, hD_cent⟩)
  let equiv :
      BruhatTits.unitaryGroup σ H₁ ×
          Subgroup.centralizer ({d₂} : Set (BruhatTits.unitaryGroup σ H₂)) ≃*
        Subgroup.centralizer ({a} : Set (BruhatTits.unitaryGroup σ H)) :=
    { toFun := toBlock
      invFun := fromBlock
      left_inv := fun ⟨g₁, g₂⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; apply Units.ext
          change (((Matrix.fromBlocks ((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) 0 0
            (((g₂.1 : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) :
              Matrix (Fin k) (Fin k) K)).submatrix e e).submatrix e.symm e.symm).toBlocks₁₁ = _
          rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₁₁]
        · apply Subtype.ext; apply Subtype.ext; apply Units.ext
          change (((Matrix.fromBlocks ((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) 0 0
            (((g₂.1 : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) :
              Matrix (Fin k) (Fin k) K)).submatrix e e).submatrix e.symm e.symm).toBlocks₂₂ = _
          rw [submatrix_symm_self, Matrix.toBlocks_fromBlocks₂₂]
      right_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Units.ext
        let M := (((x.1 : BruhatTits.unitaryGroup σ H) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
        have hcomm : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ *
            M.submatrix e.symm e.symm =
            M.submatrix e.symm e.symm *
            Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 D₂ := by
          have h := x.2 a rfl
          have h' := congrArg (fun z : BruhatTits.unitaryGroup σ H ↦
            (((z : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm) h
          have ha_sub : ((a_gl : Matrix (Fin m) (Fin m) K)).submatrix e.symm e.symm =
              Matrix.fromBlocks 1 0 0 D₂ := submatrix_symm_self e _
          simpa only [Subgroup.coe_mul, Units.val_mul, ← submatrix_equiv_mul e.symm, a, ha_sub]
            using h'
        have hblk := (eq_fromBlocks_diag_of_comm hd₂_sub hcomm).1
        change (Matrix.fromBlocks (M.submatrix e.symm e.symm).toBlocks₁₁ 0 0
          (M.submatrix e.symm e.symm).toBlocks₂₂).submatrix e e = M
        rw [← hblk, submatrix_self_symm]
      map_mul' := fun ⟨g₁, g₂⟩ ⟨g₁', g₂'⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Units.ext
        change (Matrix.fromBlocks
            (((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
              ((g₁' : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) 0 0
            ((((g₂.1 : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *
              (((g₂'.1 : BruhatTits.unitaryGroup σ H₂) : GL (Fin k) K) :
                Matrix (Fin k) (Fin k) K))).submatrix e e =
          (Matrix.fromBlocks _ 0 0 _).submatrix e e * (Matrix.fromBlocks _ 0 0 _).submatrix e e
        rw [submatrix_equiv_mul, Matrix.fromBlocks_multiply]
        simp }
  have hprod_acc :
      IsAcceptable (BruhatTits.unitaryGroup σ H₁ ×
        Subgroup.centralizer ({d₂} : Set (BruhatTits.unitaryGroup σ H₂))) :=
    (isAcceptable_iff_of_mulEquiv equiv).mpr hcent_acc
  exact (isAcceptable_prod_iff.mp hprod_acc).1

/-- Inductive descent for unitary groups defined by the identity form: if `U(n + 1, K)` (with
respect to the identity matrix) is acceptable and there exists a finite-order unit `u : Kˣ` with
`σ u * u = 1` and `u ≠ 1`, then `U(n, K)` is acceptable. -/
theorem isAcceptable_unitary_identity_of_succ
    {K : Type u} [Field K] (σ : K →+* K) {n : ℕ}
    (u : Kˣ) (hu_fin : IsOfFinOrder u) (hu_unit : σ (u : K) * (u : K) = 1)
    (hu_ne : (u : K) ≠ 1)
    (hacc : IsAcceptable (BruhatTits.unitaryGroup σ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K))) :
    IsAcceptable (BruhatTits.unitaryGroup σ (1 : Matrix (Fin n) (Fin n) K)) := by
  let e : Fin (n + 1) ≃ Fin n ⊕ Fin 1 :=
    { toFun := fun i ↦ if hi : i.1 < n then Sum.inl ⟨i.1, hi⟩ else Sum.inr 0
      invFun := fun s ↦ match s with | Sum.inl i => i.castSucc | Sum.inr _ => Fin.last n
      left_inv := fun i ↦ by
        by_cases hi : i.1 < n
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; ext; simp; omega
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · have hj : j = 0 := Fin.ext (by omega)
          subst hj
          simp }
  have hH : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix e.symm e.symm =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) K) 0 0 (1 : Matrix (Fin 1) (Fin 1) K) := by
    rw [submatrix_equiv_one, Matrix.fromBlocks_one]
  let d_gl : GL (Fin 1) K :=
    ⟨Matrix.diagonal ![(u : K)], Matrix.diagonal ![((u⁻¹ : Kˣ) : K)],
      by ext i j; fin_cases i; fin_cases j; simp,
      by ext i j; fin_cases i; fin_cases j; simp⟩
  have hd_mem : d_gl ∈ BruhatTits.unitaryGroup σ (1 : Matrix (Fin 1) (Fin 1) K) := by
    rw [BruhatTits.mem_unitaryGroup_iff]
    ext i j; fin_cases i; fin_cases j
    simpa [d_gl, Matrix.mul_apply] using hu_unit
  let d₂ : BruhatTits.unitaryGroup σ (1 : Matrix (Fin 1) (Fin 1) K) := ⟨d_gl, hd_mem⟩
  have hd_fin : IsOfFinOrder d₂ := by
    obtain ⟨r, hr, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨r, hr, ?_⟩
    have hval : ∀ t : ℕ, (((d₂ ^ t : BruhatTits.unitaryGroup σ _) : GL (Fin 1) K) :
        Matrix (Fin 1) (Fin 1) K) = Matrix.diagonal ![(u : K) ^ t] := by
      intro t
      induction t with
      | zero => ext i j; fin_cases i; fin_cases j; simp
      | succ t ih =>
        rw [pow_succ, Subgroup.coe_mul, Units.val_mul, ih]
        ext i j; fin_cases i; fin_cases j
        simp [d₂, d_gl, Matrix.mul_apply, pow_succ]
    apply Subtype.ext; apply Units.ext
    rw [hval r]
    have hup : (u : K) ^ r = 1 := by simpa using congrArg Units.val hpow
    ext i j; fin_cases i; fin_cases j; simp [hup]
  have hd_sub : IsUnit (((d₂ : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) - 1) := by
    have hne : (u : K) - 1 ≠ 0 := sub_ne_zero.mpr hu_ne
    refine ⟨⟨((d₂ : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) - 1,
      Matrix.diagonal ![((u : K) - 1)⁻¹], ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp [d₂, d_gl, Matrix.mul_apply, mul_inv_cancel₀ hne]
    · ext i j; fin_cases i; fin_cases j; simp [d₂, d_gl, Matrix.mul_apply, inv_mul_cancel₀ hne]
  exact isAcceptable_unitaryGroup_left_of_blockDiag σ e 1 1 1 hH d₂ hd_fin hd_sub hacc

/-- Step-two inductive descent for anti-diagonal unitary groups: if `U(n + 2, K)` is acceptable
and there exists a `σ`-fixed finite-order unit `u : Kˣ` with `u ^ 2 ≠ 1`, then `U(n, K)` is
acceptable. -/
theorem isAcceptable_unitary_antiDiag_of_add_two
    {K : Type u} [Field K] (σ : K →+* K) {n : ℕ}
    (u : Kˣ) (hu_fin : IsOfFinOrder u) (hu_fix : σ (u : K) = (u : K)) (hu2 : u ^ 2 ≠ 1)
    (hacc : IsAcceptable (BruhatTits.unitaryGroup σ (antiDiag K (n + 2)))) :
    IsAcceptable (BruhatTits.unitaryGroup σ (antiDiag K n)) := by
  let e : Fin (n + 2) ≃ Fin n ⊕ Fin 2 :=
    { toFun := fun i ↦
        if h0 : i.1 = 0 then Sum.inr 0
        else if hl : i.1 = n + 1 then Sum.inr 1
        else Sum.inl ⟨i.1 - 1, by omega⟩
      invFun := fun s ↦
        match s with
        | Sum.inl i => ⟨i.1 + 1, by omega⟩
        | Sum.inr j => if j = 0 then 0 else Fin.last (n + 1)
      left_inv := fun i ↦ by
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte, ↓reduceIte]; exact Fin.ext h0.symm
        · by_cases hl : i.1 = n + 1
          · simp only [hl, ↓reduceDIte]
            exact Fin.ext (by simp [hl])
          · simp only [h0, hl, ↓reduceDIte]
            apply Fin.ext
            dsimp
            omega
      right_inv := fun s ↦ by
        rcases s with i | j
        · have hi : i.1 ≠ n := by omega
          simp [hi]
        · fin_cases j
          · simp
          · simp }
  have hH : (antiDiag K (n + 2)).submatrix e.symm e.symm =
      Matrix.fromBlocks (antiDiag K n) 0 0 (antiDiag K 2) := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, antiDiag_apply, e,
        Equiv.coe_fn_symm_mk]
      have hiff : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).rev = ⟨j.1 + 1, by omega⟩ ↔ i.rev = j := by
        constructor
        · intro h; ext; have := congrArg Fin.val h; simp only [Fin.val_rev] at this ⊢; omega
        · intro h; ext; have := congrArg Fin.val h; simp only [Fin.val_rev] at this ⊢; omega
      simp [hiff]
    · fin_cases j
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          antiDiag_apply, e, Equiv.coe_fn_symm_mk]
        have hne : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).rev ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
        simp [hne]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          antiDiag_apply, e, Equiv.coe_fn_symm_mk]
        have hne' : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).rev ≠ Fin.last (n + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
        simp [hne']
    · fin_cases i
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          antiDiag_apply, e, Equiv.coe_fn_symm_mk]
        have hne : Fin.last (n + 1) ≠ (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          antiDiag_apply, e, Equiv.coe_fn_symm_mk]
        have hne' : (0 : Fin (n + 2)) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne']
    · fin_cases i <;> fin_cases j <;>
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, antiDiag_apply, e,
            Equiv.coe_fn_symm_mk]
          have h0_rev : (0 : Fin (n + 2)).rev = Fin.last (n + 1) := by ext; simp
          have hl_rev : (Fin.last (n + 1) : Fin (n + 2)).rev = 0 := by ext; simp
          have h0l : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          simp [h0_rev, hl_rev, h0l, h0l.symm]
  let d_gl : GL (Fin 2) K :=
    ⟨Matrix.diagonal ![(u : K), ((u⁻¹ : Kˣ) : K)],
      Matrix.diagonal ![((u⁻¹ : Kˣ) : K), (u : K)],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hd_mem : d_gl ∈ BruhatTits.unitaryGroup σ (antiDiag K 2) := by
    rw [BruhatTits.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d_gl, Matrix.mul_apply, Fin.sum_univ_two, hu_fix]
  let d₂ : BruhatTits.unitaryGroup σ (antiDiag K 2) := ⟨d_gl, hd_mem⟩
  have hd_fin : IsOfFinOrder d₂ := by
    obtain ⟨r, hr, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨r, hr, ?_⟩
    have hval : ∀ t : ℕ, (((d₂ ^ t : BruhatTits.unitaryGroup σ _) : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) =
        Matrix.diagonal ![(u : K) ^ t, ((u⁻¹ : Kˣ) : K) ^ t] := by
      intro t
      induction t with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ t ih =>
        rw [pow_succ, Subgroup.coe_mul, Units.val_mul, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [d₂, d_gl, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    apply Subtype.ext; apply Units.ext
    rw [hval r]
    have hup : (u : K) ^ r = 1 := by simpa using congrArg Units.val hpow
    ext i j; fin_cases i <;> fin_cases j <;> simp [hup]
  have hu_ne1 : (u : K) ≠ 1 := by
    intro h; apply hu2; ext; simp [sq, h]
  have hui_ne1 : (u : K)⁻¹ ≠ 1 := by
    intro h; apply hu_ne1; exact inv_eq_one.mp h
  have hd_sub : IsUnit (((d₂ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) - 1) := by
    have h1 : (u : K) - 1 ≠ 0 := sub_ne_zero.mpr hu_ne1
    have h2 : (u : K)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hui_ne1
    refine ⟨⟨((d₂ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) - 1,
      Matrix.diagonal ![((u : K) - 1)⁻¹, ((u : K)⁻¹ - 1)⁻¹], ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [d₂, d_gl, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [d₂, d_gl, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]
  exact isAcceptable_unitaryGroup_left_of_blockDiag σ e
    (antiDiag K (n + 2)) (antiDiag K n) (antiDiag K 2) hH d₂ hd_fin hd_sub hacc

/-- Explicit congruence isomorphism between the anti-diagonal and identity unitary groups (for the
identity involution) over an algebraically closed field of characteristic not two. -/
noncomputable def unitaryAntiDiagEquivIdentity {K : Type u} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (m : ℕ) :
    BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K m) ≃*
      BruhatTits.unitaryGroup (RingHom.id K) (1 : Matrix (Fin m) (Fin m) K) := by
  classical
  let r : K := (exists_sq_eq_of_isAlgClosed (2 : K)).choose
  have hr2 : r ^ 2 = 2 := (exists_sq_eq_of_isAlgClosed (2 : K)).choose_spec
  let i₀ : K := (exists_sq_eq_of_isAlgClosed (-1 : K)).choose
  have hi2 : i₀ ^ 2 = -1 := (exists_sq_eq_of_isAlgClosed (-1 : K)).choose_spec
  let C : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun k l ↦
      if k = k.rev then
        if l = k then 1 else 0
      else if k.1 < k.rev.1 then
        if l = k ∨ l = k.rev then r⁻¹ else 0
      else
        if l = k.rev then i₀ * r⁻¹ else if l = k then -(i₀ * r⁻¹) else 0
  have hC_zero : ∀ k a : Fin m, k ≠ a → k ≠ a.rev → C k a = 0 := by
    intro k a hka hkar
    have hak : a ≠ k := hka.symm
    have hakr : a ≠ k.rev := fun h ↦ hkar (by rw [h, Fin.rev_rev])
    simp only [C, Matrix.of_apply, hak, hakr, or_self, ↓reduceIte]
    split_ifs <;> rfl
  have hCtC : Cᵀ * C = antiDiag K m := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, antiDiag_apply]
    by_cases ha : a = a.rev
    · rw [Finset.sum_eq_single a]
      · simp only [C, Matrix.of_apply, ← ha, ↓reduceIte, one_mul]
        simp only [eq_comm]
      · intro k _ hka
        have h0 : C k a = 0 := hC_zero k a hka (by rwa [← ha])
        simp [h0]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    · have hsum2 : ∑ k : Fin m, C k a * C k b = C a a * C a b + C a.rev a * C a.rev b := by
        rw [← Finset.sum_subset (s₁ := {a, a.rev}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair ha]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hC_zero k a hk.1 hk.2, zero_mul]
      rw [hsum2]
      by_cases hlt : a.1 < a.rev.1
      · have hrev_nlt : ¬ a.rev.1 < a.1 := by omega
        have hCaa : C a a = r⁻¹ := by
          simp only [C, Matrix.of_apply, ha, ↓reduceIte, hlt, true_or]
        have hCaba : C a.rev a = i₀ * r⁻¹ := by
          simp only [C, Matrix.of_apply, Fin.rev_rev, Ne.symm ha, ↓reduceIte, hrev_nlt]
        by_cases hba : b = a
        · subst hba
          rw [hCaa, hCaba, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm ha)]
          have : r⁻¹ * r⁻¹ + i₀ * r⁻¹ * (i₀ * r⁻¹) = (1 + i₀ ^ 2) * (r ^ 2)⁻¹ := by ring
          rw [this, hi2, add_neg_cancel, zero_mul]
        · by_cases hbar : b = a.rev
          · subst hbar
            have hCa_ar : C a a.rev = r⁻¹ := by
              simp only [C, Matrix.of_apply, ha, ↓reduceIte, hlt, or_true]
            have hCar_ar : C a.rev a.rev = -(i₀ * r⁻¹) := by
              simp only [C, Matrix.of_apply, Fin.rev_rev, Ne.symm ha, ↓reduceIte, hrev_nlt]
            rw [hCaa, hCa_ar, hCaba, hCar_ar, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            have : r⁻¹ * r⁻¹ + i₀ * r⁻¹ * -(i₀ * r⁻¹) = (1 - i₀ ^ 2) * (r ^ 2)⁻¹ := by ring
            rw [this, hi2, hr2]
            field_simp [h2]
            ring
          · have h1 : C a b = 0 := hC_zero a b (Ne.symm hba) (fun h ↦ hbar (by
              have := congrArg Fin.rev h; simpa [Fin.rev_rev] using this.symm))
            have h2' : C a.rev b = 0 := hC_zero a.rev b (Ne.symm hbar) (by
              simpa [Fin.rev_rev] using Ne.symm hba)
            rw [h1, h2', mul_zero, mul_zero, add_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hbar)]
      · have hgt : a.rev.1 < a.1 := by
          have hne : a.1 ≠ a.rev.1 := fun h ↦ ha (Fin.ext h)
          omega
        have hCaa : C a a = -(i₀ * r⁻¹) := by
          simp only [C, Matrix.of_apply, ha, ↓reduceIte, hlt]
        have hCara : C a.rev a = r⁻¹ := by
          simp only [C, Matrix.of_apply, Fin.rev_rev, Ne.symm ha, ↓reduceIte, hgt, or_true]
        by_cases hba : b = a
        · subst hba
          rw [hCaa, hCara, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm ha)]
          have : -(i₀ * r⁻¹) * -(i₀ * r⁻¹) + r⁻¹ * r⁻¹ = (i₀ ^ 2 + 1) * (r ^ 2)⁻¹ := by ring
          rw [this, hi2, neg_add_cancel, zero_mul]
        · by_cases hbar : b = a.rev
          · subst hbar
            have hCa_ar : C a a.rev = i₀ * r⁻¹ := by
              simp only [C, Matrix.of_apply, ha, ↓reduceIte, hlt]
            have hCar_ar : C a.rev a.rev = r⁻¹ := by
              simp only [C, Matrix.of_apply, Fin.rev_rev, Ne.symm ha, ↓reduceIte, hgt, true_or]
            rw [hCaa, hCa_ar, hCara, hCar_ar, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            have : -(i₀ * r⁻¹) * (i₀ * r⁻¹) + r⁻¹ * r⁻¹ = (1 - i₀ ^ 2) * (r ^ 2)⁻¹ := by ring
            rw [this, hi2, hr2]
            field_simp [h2]
            ring
          · have h1 : C a b = 0 := hC_zero a b (Ne.symm hba) (fun h ↦ hbar (by
              have := congrArg Fin.rev h; simpa [Fin.rev_rev] using this.symm))
            have h2' : C a.rev b = 0 := hC_zero a.rev b (Ne.symm hbar) (by
              simpa [Fin.rev_rev] using Ne.symm hba)
            rw [h1, h2', mul_zero, mul_zero, add_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hbar)]
  have hleft : (antiDiag K m * Cᵀ) * C = 1 := by
    rw [Matrix.mul_assoc, hCtC, antiDiag_mul_antiDiag]
  have hright : C * (antiDiag K m * Cᵀ) = 1 := mul_eq_one_comm.mp hleft
  let C_gl : GL (Fin m) K := ⟨C, antiDiag K m * Cᵀ, hright, hleft⟩
  have hmap_id : ∀ M : Matrix (Fin m) (Fin m) K, M.map (RingHom.id K) = M := fun M ↦ by
    ext i j; rfl
  have hfwd : ∀ g : BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K m),
      C_gl * (g : GL (Fin m) K) * C_gl⁻¹ ∈
        BruhatTits.unitaryGroup (RingHom.id K) (1 : Matrix (Fin m) (Fin m) K) := by
    intro g
    rw [BruhatTits.mem_unitaryGroup_iff, hmap_id, Matrix.mul_one]
    have hg : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * antiDiag K m *
        ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = antiDiag K m := by
      have := (BruhatTits.mem_unitaryGroup_iff (σ := RingHom.id K)
        (H := antiDiag K m) (g := (g : GL (Fin m) K))).mp g.2
      rwa [hmap_id] at this
    set M := ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    set Ci := ((C_gl⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    have hCCi : C * Ci = 1 := hright
    calc
      (C * M * Ci)ᵀ * (C * M * Ci) = Ciᵀ * Mᵀ * (Cᵀ * C) * M * Ci := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Ciᵀ * (Mᵀ * antiDiag K m * M) * Ci := by rw [hCtC]; simp only [Matrix.mul_assoc]
      _ = Ciᵀ * antiDiag K m * Ci := by rw [hg]
      _ = Ciᵀ * (Cᵀ * C) * Ci := by rw [hCtC]
      _ = (C * Ci)ᵀ * (C * Ci) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hCCi, Matrix.transpose_one, Matrix.one_mul]
  have hbwd : ∀ g : BruhatTits.unitaryGroup (RingHom.id K) (1 : Matrix (Fin m) (Fin m) K),
      C_gl⁻¹ * (g : GL (Fin m) K) * C_gl ∈
        BruhatTits.unitaryGroup (RingHom.id K) (antiDiag K m) := by
    intro g
    rw [BruhatTits.mem_unitaryGroup_iff, hmap_id]
    have hg : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *
        ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
      have := (BruhatTits.mem_unitaryGroup_iff (σ := RingHom.id K)
        (H := (1 : Matrix (Fin m) (Fin m) K)) (g := (g : GL (Fin m) K))).mp g.2
      rwa [hmap_id, Matrix.mul_one] at this
    set M := ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    set Ci := ((C_gl⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
    have hCCi : C * Ci = 1 := hright
    calc
      (Ci * M * C)ᵀ * antiDiag K m * (Ci * M * C) =
          Cᵀ * Mᵀ * Ciᵀ * (Cᵀ * C) * (Ci * M * C) := by
        rw [← hCtC]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Cᵀ * Mᵀ * (C * Ci)ᵀ * (C * Ci) * M * C := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Cᵀ * (Mᵀ * M) * C := by
        rw [hCCi, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = antiDiag K m := by rw [hg, Matrix.mul_one, hCtC]
  exact
    { toFun := fun g ↦ ⟨C_gl * (g : GL (Fin m) K) * C_gl⁻¹, hfwd g⟩
      invFun := fun g ↦ ⟨C_gl⁻¹ * (g : GL (Fin m) K) * C_gl, hbwd g⟩
      left_inv := fun g ↦ by apply Subtype.ext; dsimp; group
      right_inv := fun g ↦ by apply Subtype.ext; dsimp; group
      map_mul' := fun g₁ g₂ ↦ by apply Subtype.ext; dsimp; group }

end UnitaryInduction

end Papers.arxiv_2303_01133
