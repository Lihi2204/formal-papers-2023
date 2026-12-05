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

public import Papers.arxiv_2303_01133.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.SymplecticGroup
import Papers.arxiv_2303_01133.General
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Acceptability of Symplectic Groups and `SL(2, K)`

This module formalizes the symplectic group section (`symp.tex:2-72`) of `arXiv:2303.01133`,
establishing that over any algebraically closed field `K` of prime characteristic `p`, the
symplectic groups `Sp(2n, K)` (for `n ≥ 1`) and `SL(2, K)` are not acceptable.

## Main declarations

- `symplecticGroupMulEquivPaper`: isomorphism between Mathlib's `Matrix.symplecticGroup (Fin n) R`
  and `paperSymplecticGroup R n`.
- `isAcceptable_symplecticGroup_of_succ`, `isAcceptable_paperSymplecticGroup_of_succ`: inductive
  step showing acceptability of `Sp(2m + 2, K)` implies acceptability of `Sp(2m, K)`
  (Proposition 6.1, `prop:smaller-symp`).
- `not_isAcceptable_symplecticGroup_one`: `Sp(2, K)` is not acceptable
  (Proposition 6.2, `prop:sp2-not-acc`).
- `slTwoMulEquivSymplecticOne`, `not_isAcceptable_sl_two`: isomorphism `SL(2, R) ≃* Sp(2, R)` and
  non-acceptability of `SL(2, K)` (Corollary 6.3, `cor:sp2-not-acc`).
- `not_isAcceptable_symplecticGroup`, `not_isAcceptable_paperSymplecticGroup`: `Sp(2n, K)` is not
  acceptable for all `n ≥ 1` (Theorem 6.4, `th:symplectic-not-acc`).

## Source correspondence

- `symp.tex:2-32` (`prop:smaller-symp`): `isAcceptable_symplecticGroup_of_succ`,
  `isAcceptable_paperSymplecticGroup_of_succ`.
- `symp.tex:33-60` (`prop:sp2-not-acc`): `not_isAcceptable_symplecticGroup_one`.
- `symp.tex:61-66` (`cor:sp2-not-acc`): `slTwoMulEquivSymplecticOne`, `not_isAcceptable_sl_two`.
- `symp.tex:67-72` (`th:symplectic-not-acc`): `not_isAcceptable_symplecticGroup`,
  `not_isAcceptable_paperSymplecticGroup`.
-/

public section

namespace Papers.arxiv_2303_01133

open scoped Matrix

section PaperEquivalence

private def sympIndexEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨2 * n - 1 - i.1, by omega⟩
    | Sum.inr i => ⟨i.1, by omega⟩
  invFun k :=
    if h : k.1 < n then Sum.inr ⟨k.1, h⟩
    else Sum.inl ⟨2 * n - 1 - k.1, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      have h : ¬ (2 * n - 1 - i.1 < n) := by omega
      simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
    | inr i =>
      simp [i.2]
  right_inv k := by
    by_cases h : k.1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

private theorem paperSymplecticMatrix_submatrix_sympIndexEquiv
    (R : Type*) [CommRing R] (n : ℕ) :
    (paperSymplecticMatrix R n).submatrix (sympIndexEquiv n) (sympIndexEquiv n) =
      Matrix.J (Fin n) R := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hne : (2 * n - 1 - i.1) + (2 * n - 1 - j.1) + 1 ≠ 2 * n := by omega
      simp [Matrix.submatrix_apply, sympIndexEquiv, paperSymplecticMatrix_apply,
        Matrix.J, hne]
    | inr j =>
      have hnotlt : ¬ (2 * n - 1 - i.1 < n) := by omega
      have hiff : (2 * n - 1 - i.1) + j.1 + 1 = 2 * n ↔ i = j := by
        constructor
        · intro h
          ext
          omega
        · intro h
          subst h
          omega
      simp only [Matrix.submatrix_apply, sympIndexEquiv, paperSymplecticMatrix_apply,
        Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply,
        Equiv.coe_fn_mk, hnotlt, ↓reduceIte, hiff]
      split_ifs <;> simp
  | inr i =>
    cases y with
    | inl j =>
      have hiff : i.1 + (2 * n - 1 - j.1) + 1 = 2 * n ↔ i = j := by
        constructor
        · intro h
          ext
          omega
        · intro h
          subst h
          omega
      simp only [Matrix.submatrix_apply, sympIndexEquiv, paperSymplecticMatrix_apply,
        Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Equiv.coe_fn_mk,
        i.2, ↓reduceIte, hiff]
    | inr j =>
      have hne : i.1 + j.1 + 1 ≠ 2 * n := by omega
      simp [Matrix.submatrix_apply, sympIndexEquiv, paperSymplecticMatrix_apply,
        Matrix.J, hne]

private theorem J_submatrix_sympIndexEquiv_symm (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix.J (Fin n) R).submatrix (sympIndexEquiv n).symm (sympIndexEquiv n).symm =
      paperSymplecticMatrix R n := by
  rw [← paperSymplecticMatrix_submatrix_sympIndexEquiv R n, Matrix.submatrix_submatrix]
  simp

private def toPaperSymplecticUnit {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix.symplecticGroup (Fin n) R) : GL (Fin (2 * n)) R where
  val := (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
    (sympIndexEquiv n).symm (sympIndexEquiv n).symm
  inv := ((A⁻¹ : Matrix.symplecticGroup (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
    (sympIndexEquiv n).symm (sympIndexEquiv n).symm
  val_inv := by
    rw [Matrix.submatrix_mul_equiv]
    have hmul : (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *
        ((A⁻¹ : Matrix.symplecticGroup (Fin n) R) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
      change ((A * A⁻¹ : Matrix.symplecticGroup (Fin n) R) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1
      rw [mul_inv_cancel]
      rfl
    rw [hmul, Matrix.submatrix_one_equiv]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv]
    have hmul : ((A⁻¹ : Matrix.symplecticGroup (Fin n) R) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *
        (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1 := by
      change ((A⁻¹ * A : Matrix.symplecticGroup (Fin n) R) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = 1
      rw [inv_mul_cancel]
      rfl
    rw [hmul, Matrix.submatrix_one_equiv]

private theorem toPaperSymplecticUnit_mem {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix.symplecticGroup (Fin n) R) :
    toPaperSymplecticUnit A ∈ paperSymplecticGroup R n := by
  rw [mem_paperSymplecticGroup_iff]
  change ((A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
      (sympIndexEquiv n).symm (sympIndexEquiv n).symm)ᵀ *
      paperSymplecticMatrix R n *
      (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
        (sympIndexEquiv n).symm (sympIndexEquiv n).symm = paperSymplecticMatrix R n
  rw [Matrix.transpose_submatrix, ← J_submatrix_sympIndexEquiv_symm R n,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    SymplecticGroup.mem_iff'.mp A.2]

/-- Group isomorphism between `Matrix.symplecticGroup (Fin n) R` and `paperSymplecticGroup R n`
given by reindexing via the anti-diagonal form equivalence. -/
def symplecticGroupMulEquivPaper (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.symplecticGroup (Fin n) R ≃* paperSymplecticGroup R n where
  toFun A := ⟨toPaperSymplecticUnit A, toPaperSymplecticUnit_mem A⟩
  invFun g :=
    ⟨((g : GL (Fin (2 * n)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R).submatrix
      (sympIndexEquiv n) (sympIndexEquiv n), by
      rw [SymplecticGroup.mem_iff', Matrix.transpose_submatrix,
        ← paperSymplecticMatrix_submatrix_sympIndexEquiv R n,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        mem_paperSymplecticGroup_iff.mp g.2]⟩
  left_inv A := by
    apply Subtype.ext
    change ((A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
      (sympIndexEquiv n).symm (sympIndexEquiv n).symm).submatrix
      (sympIndexEquiv n) (sympIndexEquiv n) = (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    rw [Matrix.submatrix_submatrix]
    simp
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    change (((g : GL (Fin (2 * n)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R).submatrix
      (sympIndexEquiv n) (sympIndexEquiv n)).submatrix
      (sympIndexEquiv n).symm (sympIndexEquiv n).symm =
      ((g : GL (Fin (2 * n)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    rw [Matrix.submatrix_submatrix]
    simp
  map_mul' A B := by
    apply Subtype.ext
    apply Units.ext
    change ((A * B : Matrix.symplecticGroup (Fin n) R) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
      (sympIndexEquiv n).symm (sympIndexEquiv n).symm =
      ((A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
        (sympIndexEquiv n).symm (sympIndexEquiv n).symm) *
      ((B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix
        (sympIndexEquiv n).symm (sympIndexEquiv n).symm)
    rw [Matrix.submatrix_mul_equiv]
    rfl

end PaperEquivalence

section InductiveStep

private def splitSympEquiv (m : ℕ) :
    (Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m) ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun
    | Sum.inl (Sum.inl _) => Sum.inl 0
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr (Sum.inl i) => Sum.inl i.succ
    | Sum.inr (Sum.inr i) => Sum.inr i.succ
  invFun
    | Sum.inl i => Fin.cases (Sum.inl (Sum.inl 0)) (fun j ↦ Sum.inr (Sum.inl j)) i
    | Sum.inr i => Fin.cases (Sum.inl (Sum.inr 0)) (fun j ↦ Sum.inr (Sum.inr j)) i
  left_inv x := by
    rcases x with (i | i) | (i | i)
    · simp [Fin.eq_zero i]
    · simp [Fin.eq_zero i]
    · simp
    · simp
  right_inv x := by
    cases x with
    | inl i =>
      refine Fin.cases ?_ ?_ i <;> simp
    | inr i =>
      refine Fin.cases ?_ ?_ i <;> simp

private theorem J_submatrix_splitSympEquiv (R : Type*) [CommRing R] (m : ℕ) :
    (Matrix.J (Fin (m + 1)) R).submatrix (splitSympEquiv m) (splitSympEquiv m) =
      Matrix.fromBlocks (Matrix.J (Fin 1) R) 0 0 (Matrix.J (Fin m) R) := by
  ext x y
  rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [Matrix.submatrix_apply, splitSympEquiv, Matrix.J, Matrix.one_apply,
      Fin.eq_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]

private theorem J_splitSympEquiv_symm (R : Type*) [CommRing R] (m : ℕ) :
    (Matrix.fromBlocks (Matrix.J (Fin 1) R) 0 0 (Matrix.J (Fin m) R)).submatrix
      (splitSympEquiv m).symm (splitSympEquiv m).symm = Matrix.J (Fin (m + 1)) R := by
  rw [← J_submatrix_splitSympEquiv R m, Matrix.submatrix_submatrix]
  simp

private def diagSymp1 {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
  Matrix.fromBlocks ((u : R) • 1) 0 0 (((u⁻¹ : Rˣ) : R) • 1)

private theorem diagSymp1_one {R : Type*} [CommRing R] :
    diagSymp1 (1 : Rˣ) = 1 := by
  simp [diagSymp1]

private theorem diagSymp1_mul {R : Type*} [CommRing R] (u v : Rˣ) :
    diagSymp1 u * diagSymp1 v = diagSymp1 (u * v) := by
  simp only [diagSymp1, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Units.val_mul, mul_inv_rev, smul_zero]
  rw [mul_comm (v : R) (u : R), mul_comm ((v⁻¹ : Rˣ) : R) ((u⁻¹ : Rˣ) : R)]

private theorem diagSymp1_mem {R : Type*} [CommRing R] (u : Rˣ) :
    diagSymp1 u ∈ Matrix.symplecticGroup (Fin 1) R := by
  rw [diagSymp1, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [Matrix.transpose_smul, Matrix.transpose_one, smul_smul]

private def embedDiagSymp {R : Type*} [CommRing R] {m : ℕ}
    (u : Rˣ) (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
  (Matrix.fromBlocks (diagSymp1 u) 0 0 B).submatrix
    (splitSympEquiv m).symm (splitSympEquiv m).symm

private theorem embedDiagSymp_one {R : Type*} [CommRing R] {m : ℕ} :
    embedDiagSymp (1 : Rˣ) (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) = 1 := by
  rw [embedDiagSymp, diagSymp1_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private theorem embedDiagSymp_mul {R : Type*} [CommRing R] {m : ℕ}
    (u v : Rˣ) (B C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    embedDiagSymp u B * embedDiagSymp v C = embedDiagSymp (u * v) (B * C) := by
  rw [embedDiagSymp, embedDiagSymp, embedDiagSymp, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp [diagSymp1_mul]

private theorem embedDiagSymp_pow {R : Type*} [CommRing R] {m : ℕ}
    (u : Rˣ) (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (k : ℕ) :
    embedDiagSymp u B ^ k = embedDiagSymp (u ^ k) (B ^ k) := by
  induction k with
  | zero => simp [embedDiagSymp_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, embedDiagSymp_mul]

private theorem embedDiagSymp_mem {R : Type*} [CommRing R] {m : ℕ}
    (u : Rˣ) {B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R}
    (hB : B ∈ Matrix.symplecticGroup (Fin m) R) :
    embedDiagSymp u B ∈ Matrix.symplecticGroup (Fin (m + 1)) R := by
  rw [SymplecticGroup.mem_iff', embedDiagSymp, Matrix.transpose_submatrix,
    ← J_splitSympEquiv_symm R m, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [SymplecticGroup.mem_iff'.mp (diagSymp1_mem u), SymplecticGroup.mem_iff'.mp hB]

private theorem diagSymp1_mul_eq_self_imp_zero {K : Type*} [Field K] {α : Type*}
    {u : Kˣ} (hu : u ^ 2 ≠ 1) {M : Matrix (Fin 1 ⊕ Fin 1) α K}
    (hM : diagSymp1 u * M = M) : M = 0 := by
  have hu1 : (u : K) ≠ 1 := by
    intro h
    apply hu
    have hu' : u = 1 := Units.ext h
    simp [hu']
  have huinv1 : ((u⁻¹ : Kˣ) : K) ≠ 1 := by
    intro h
    apply hu1
    have hu' : u⁻¹ = 1 := Units.ext h
    simpa using congrArg (fun x : Kˣ ↦ (x⁻¹ : K)) hu'
  ext x y
  have hxy := congrFun (congrFun hM x) y
  rcases x with i | i
  · have hmul : (u : K) * M (Sum.inl i) y = M (Sum.inl i) y := by
      simpa [diagSymp1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Fin.eq_zero i] using hxy
    have hsub : ((u : K) - 1) * M (Sum.inl i) y = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu1)
  · have hmul : ((u⁻¹ : Kˣ) : K) * M (Sum.inr i) y = M (Sum.inr i) y := by
      simpa [diagSymp1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Fin.eq_zero i] using hxy
    have hsub : (((u⁻¹ : Kˣ) : K) - 1) * M (Sum.inr i) y = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr huinv1)

private theorem mul_diagSymp1_eq_self_imp_zero {K : Type*} [Field K] {α : Type*}
    {u : Kˣ} (hu : u ^ 2 ≠ 1) {M : Matrix α (Fin 1 ⊕ Fin 1) K}
    (hM : M * diagSymp1 u = M) : M = 0 := by
  have hT : diagSymp1 u * Mᵀ = Mᵀ := by
    have h1 := congrArg Matrix.transpose hM
    rw [Matrix.transpose_mul] at h1
    have hdT : (diagSymp1 u)ᵀ = diagSymp1 u := by
      simp [diagSymp1, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
        Matrix.transpose_one]
    rw [hdT] at h1
    exact h1
  have h0 : Mᵀ = 0 := diagSymp1_mul_eq_self_imp_zero hu hT
  simpa using congrArg Matrix.transpose h0

private theorem eq_diagSymp1_of_comm_of_symplectic {K : Type*} [Field K]
    {u : Kˣ} (hu : u ^ 2 ≠ 1) {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K}
    (hcomm : diagSymp1 u * M = M * diagSymp1 u)
    (hsymp : Mᵀ * Matrix.J (Fin 1) K * M = Matrix.J (Fin 1) K) :
    ∃ α : Kˣ, M = diagSymp1 α := by
  have hne : (u : K) ≠ ((u⁻¹ : Kˣ) : K) := by
    intro h
    apply hu
    have hu' : u = u⁻¹ := Units.ext h
    rw [sq]
    conv_rhs => rw [← mul_inv_cancel u]
    rw [← hu']
  have h12 : M (Sum.inl 0) (Sum.inr 0) = 0 := by
    have h := congrFun (congrFun hcomm (Sum.inl 0)) (Sum.inr 0)
    have h' : (u : K) * M (Sum.inl 0) (Sum.inr 0) =
        M (Sum.inl 0) (Sum.inr 0) * ((u⁻¹ : Kˣ) : K) := by
      simpa [diagSymp1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    have hsub : ((u : K) - ((u⁻¹ : Kˣ) : K)) * M (Sum.inl 0) (Sum.inr 0) = 0 := by
      rw [sub_mul, h', mul_comm (M (Sum.inl 0) (Sum.inr 0)) ((u⁻¹ : Kˣ) : K), sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have h21 : M (Sum.inr 0) (Sum.inl 0) = 0 := by
    have h := congrFun (congrFun hcomm (Sum.inr 0)) (Sum.inl 0)
    have h' : ((u⁻¹ : Kˣ) : K) * M (Sum.inr 0) (Sum.inl 0) =
        M (Sum.inr 0) (Sum.inl 0) * (u : K) := by
      simpa [diagSymp1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    have hsub : (((u⁻¹ : Kˣ) : K) - (u : K)) * M (Sum.inr 0) (Sum.inl 0) = 0 := by
      rw [sub_mul, h', mul_comm (M (Sum.inr 0) (Sum.inl 0)) (u : K), sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne.symm)
  have hmul_one : M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) = 1 := by
    have h := congrFun (congrFun hsymp (Sum.inl 0)) (Sum.inr 0)
    have h' : -(M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0)) = -1 := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply, h12, h21] using h
    exact neg_inj.mp h'
  let α : Kˣ := Units.mkOfMulEqOne (M (Sum.inl 0) (Sum.inl 0)) (M (Sum.inr 0) (Sum.inr 0)) hmul_one
  refine ⟨α, ?_⟩
  have hα : (α : K) = M (Sum.inl 0) (Sum.inl 0) := rfl
  have hαinv : ((α⁻¹ : Kˣ) : K) = M (Sum.inr 0) (Sum.inr 0) := by
    have h1 : (α : K) * ((α⁻¹ : Kˣ) : K) = (α : K) * M (Sum.inr 0) (Sum.inr 0) := by
      rw [Units.mul_inv, hα, hmul_one]
    exact mul_left_cancel₀ α.ne_zero h1
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · simp [Fin.eq_zero i, Fin.eq_zero j, diagSymp1, hα]
  · simp [Fin.eq_zero i, Fin.eq_zero j, diagSymp1, h12]
  · simp [Fin.eq_zero i, Fin.eq_zero j, diagSymp1, h21]
  · simp [Fin.eq_zero i, Fin.eq_zero j, diagSymp1, hαinv]

/-- **Proposition 6.1** (`prop:smaller-symp`, `symp.tex:2-4`): over an algebraically closed field
`K` of prime characteristic `p`, if `Sp(2m + 2, K)` is acceptable then `Sp(2m, K)` is acceptable. -/
theorem isAcceptable_symplecticGroup_of_succ
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (m : ℕ)
    (h : IsAcceptable (Matrix.symplecticGroup (Fin (m + 1)) K)) :
    IsAcceptable (Matrix.symplecticGroup (Fin m) K) := by
  obtain ⟨u, hu_fin, hu_sq⟩ := exists_isOfFinOrder_pow_ne_one K (m := 2) (by omega)
  let a : Matrix.symplecticGroup (Fin (m + 1)) K :=
    ⟨embedDiagSymp u 1, embedDiagSymp_mem u (1 : Matrix.symplecticGroup (Fin m) K).2⟩
  have ha_fin : IsOfFinOrder a := by
    obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_fin
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk_pos, ?_⟩
    apply Subtype.ext
    change (embedDiagSymp u (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)) ^ k = 1
    rw [embedDiagSymp_pow, hk_pow, one_pow, embedDiagSymp_one]
  have hcent_acc : IsAcceptable (Subgroup.centralizer ({a} :
      Set (Matrix.symplecticGroup (Fin (m + 1)) K))) :=
    isAcceptable_centralizer_of_isOfFinOrder h ha_fin
  let φ : Kˣ × Matrix.symplecticGroup (Fin m) K →*
      Subgroup.centralizer ({a} : Set (Matrix.symplecticGroup (Fin (m + 1)) K)) :=
    { toFun := fun p ↦
        ⟨⟨embedDiagSymp p.1 (p.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K),
          embedDiagSymp_mem p.1 p.2.2⟩, by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          apply Subtype.ext
          change embedDiagSymp u 1 *
              embedDiagSymp p.1 (p.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) =
            embedDiagSymp p.1 (p.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *
              embedDiagSymp u 1
          rw [embedDiagSymp_mul, embedDiagSymp_mul, mul_comm u p.1, Matrix.one_mul, Matrix.mul_one]⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        exact embedDiagSymp_one
      map_mul' := fun p q ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (embedDiagSymp_mul p.1 q.1
          (p.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)
          (q.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)).symm }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hmat : embedDiagSymp p.1 (p.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) =
          embedDiagSymp q.1 (q.2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :=
        congrArg (fun z ↦ (z.1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
          (Fin (m + 1) ⊕ Fin (m + 1)) K)) hpq
      have hblk := congrArg (fun M ↦ M.submatrix (splitSympEquiv m) (splitSympEquiv m)) hmat
      simp only [embedDiagSymp, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
        Matrix.submatrix_id_id, Matrix.fromBlocks_inj] at hblk
      refine Prod.ext ?_ (Subtype.ext hblk.2.2.2)
      apply Units.ext
      have h00 := congrFun (congrFun hblk.1 (Sum.inl 0)) (Sum.inl 0)
      simpa [diagSymp1] using h00
    · intro g
      set S : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m))
          ((Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m)) K :=
        ((g.1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K)).submatrix
          (splitSympEquiv m) (splitSympEquiv m)
      have hcomm_mat : embedDiagSymp u 1 *
          (g.1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K) =
          (g.1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K) *
            embedDiagSymp u 1 :=
        congrArg (fun z : Matrix.symplecticGroup (Fin (m + 1)) K ↦
          (z : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K)) (g.2 a rfl)
      have hcomm_S : Matrix.fromBlocks (diagSymp1 u) 0 0 1 * S =
          S * Matrix.fromBlocks (diagSymp1 u) 0 0 1 := by
        have h1 := congrArg (fun M ↦ M.submatrix (splitSympEquiv m) (splitSympEquiv m)) hcomm_mat
        rw [← Matrix.submatrix_mul_equiv _ _ _ (splitSympEquiv m),
          ← Matrix.submatrix_mul_equiv _ _ _ (splitSympEquiv m)] at h1
        simpa [embedDiagSymp, S, Matrix.submatrix_submatrix] using h1
      have hcomm_blk :
          diagSymp1 u * S.toBlocks₁₁ = S.toBlocks₁₁ * diagSymp1 u ∧
          diagSymp1 u * S.toBlocks₁₂ = S.toBlocks₁₂ ∧
          S.toBlocks₂₁ = S.toBlocks₂₁ * diagSymp1 u := by
        have h1 := hcomm_S
        rw [← Matrix.fromBlocks_toBlocks S, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_multiply] at h1
        simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
          add_zero, zero_add, Matrix.fromBlocks_inj] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      have hS12 : S.toBlocks₁₂ = 0 := diagSymp1_mul_eq_self_imp_zero hu_sq hcomm_blk.2.1
      have hS21 : S.toBlocks₂₁ = 0 := mul_diagSymp1_eq_self_imp_zero hu_sq hcomm_blk.2.2.symm
      have hS_eq : S = Matrix.fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂ := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
        rw [hS12, hS21]
      have hsymp_S : Sᵀ * Matrix.fromBlocks (Matrix.J (Fin 1) K) 0 0 (Matrix.J (Fin m) K) * S =
          Matrix.fromBlocks (Matrix.J (Fin 1) K) 0 0 (Matrix.J (Fin m) K) := by
        dsimp only [S]
        rw [Matrix.transpose_submatrix, ← J_submatrix_splitSympEquiv K m,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          SymplecticGroup.mem_iff'.mp g.1.2]
      rw [hS_eq, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply] at hsymp_S
      simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.fromBlocks_inj] at hsymp_S
      obtain ⟨α, hα⟩ := eq_diagSymp1_of_comm_of_symplectic hu_sq hcomm_blk.1 hsymp_S.1
      have hB_mem : S.toBlocks₂₂ ∈ Matrix.symplecticGroup (Fin m) K :=
        SymplecticGroup.mem_iff'.mpr hsymp_S.2.2.2
      refine ⟨(α, ⟨S.toBlocks₂₂, hB_mem⟩), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change embedDiagSymp α S.toBlocks₂₂ =
        (g.1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K)
      rw [embedDiagSymp, ← hα, ← hS_eq]
      simp [S, Matrix.submatrix_submatrix]
  have hprod_acc : IsAcceptable (Kˣ × Matrix.symplecticGroup (Fin m) K) :=
    (isAcceptable_iff_of_mulEquiv (MulEquiv.ofBijective φ hφ_bij)).mpr hcent_acc
  exact (isAcceptable_prod_iff.mp hprod_acc).2

/-- Corollary of Proposition 6.1 for `paperSymplecticGroup`. -/
theorem isAcceptable_paperSymplecticGroup_of_succ
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] (m : ℕ)
    (h : IsAcceptable (paperSymplecticGroup K (m + 1))) :
    IsAcceptable (paperSymplecticGroup K m) := by
  rw [← isAcceptable_iff_of_mulEquiv (symplecticGroupMulEquivPaper K m)]
  exact isAcceptable_symplecticGroup_of_succ m
    ((isAcceptable_iff_of_mulEquiv (symplecticGroupMulEquivPaper K (m + 1))).mpr h)

end InductiveStep

section BaseCaseAndSL2

/-- **Proposition 6.2** (`prop:sp2-not-acc`, `symp.tex:33-35`): over an algebraically closed field
`K` of prime characteristic `p`, `Sp(2, K)` is not acceptable. -/
theorem not_isAcceptable_symplecticGroup_one
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ¬ IsAcceptable (Matrix.symplecticGroup (Fin 1) K) := by
  rw [← isAcceptable_iff_of_mulEquiv (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 1) K)]
  let N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := Matrix.fromBlocks 0 1 0 0
  have hN0 : N ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inr 0)
    simp [N] at h
  have hN2 : N * N = 0 := by
    simp [N, Matrix.fromBlocks_multiply]
  have hmem_sp : ∀ c : K, 1 + c • N ∈ Matrix.symplecticGroup (Fin 1) K := by
    intro c
    have hblk : 1 + c • N = Matrix.fromBlocks 1 (c • 1) 0 1 := by
      simp [N, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    rw [hblk, SymplecticGroup.fromBlocks_mem_iff]
    simp [Matrix.transpose_smul, Matrix.transpose_one]
  obtain ⟨b, hlin, hsq⟩ := exists_not_in_primeSubfield_of_isAlgClosed K (p := p)
  refine not_isAcceptable_subgroup_gl_of_sq_zero (TauCeti.GLSymplectic (Fin 1) K)
    N hN0 hN2 1 b hlin hsq ?_ ?_
  · intro c _
    let s : Matrix.symplecticGroup (Fin 1) K := ⟨1 + c • N, hmem_sp c⟩
    refine ⟨(TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 1) K).symm s, ?_⟩
    rw [TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup_symm_apply,
      TauCeti.GLSymplectic.coe_ofSymplecticGroup]
  · intro c₁ c₂ _ _ hc₁ hc₂ g₁ g₂ hg₁ hg₂
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c₂ / c₁) (by norm_num : 0 < 2)
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at ht
      exact div_ne_zero hc₂ hc₁ ht.symm
    let u : Kˣ := Units.mk0 t ht0
    let s : Matrix.symplecticGroup (Fin 1) K := ⟨diagSymp1 u, diagSymp1_mem u⟩
    let h : TauCeti.GLSymplectic (Fin 1) K :=
      (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 1) K).symm s
    have hh_mat : ((h : GL (Fin 1 ⊕ Fin 1) K) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) = diagSymp1 u := by
      rw [TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup_symm_apply,
        TauCeti.GLSymplectic.coe_ofSymplecticGroup]
    rw [isConj_iff]
    refine ⟨h, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, hh_mat, hg₁, hg₂]
    have h1 : 1 + c₁ • N = Matrix.fromBlocks 1 (c₁ • 1) 0 1 := by
      simp [N, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    have h2 : 1 + c₂ • N = Matrix.fromBlocks 1 (c₂ • 1) 0 1 := by
      simp [N, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    rw [h1, h2, diagSymp1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
      Matrix.mul_smul, smul_smul, smul_zero]
    have hcoeff : c₁ * (u : K) = ((u⁻¹ : Kˣ) : K) * c₂ := by
      have hu_val : (u : K) = t := rfl
      have hu_inv : ((u⁻¹ : Kˣ) : K) = t⁻¹ := rfl
      rw [hu_val, hu_inv]
      have ht2 : t * t = c₂ / c₁ := by simpa [sq] using ht
      have hmul : t * t * c₁ = c₂ := by
        rw [ht2, div_mul_cancel₀ _ hc₁]
      rw [← hmul]
      field_simp [ht0]
    rw [hcoeff]

private abbrev finOneSumEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  finSumFinEquiv (m := 1) (n := 1)

private theorem mem_symplecticGroup_one_iff_det_eq_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.submatrix finOneSumEquiv finOneSumEquiv ∈ Matrix.symplecticGroup (Fin 1) R ↔
      M.det = 1 := by
  have h0 : finOneSumEquiv (Sum.inl 0) = 0 := rfl
  have h1 : finOneSumEquiv (Sum.inr 0) = 1 := rfl
  rw [SymplecticGroup.mem_iff', Matrix.det_fin_two]
  constructor
  · intro h
    have h10 := congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0)
    have hexp : M 1 1 * M 0 0 + -(M 0 1 * M 1 0) = 1 := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.one_apply,
        Matrix.submatrix_apply, h0, h1] using h10
    linear_combination hexp
  · intro hdet
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0, h1]
      ring
    · simp only [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0, h1]
      linear_combination -hdet
    · simp only [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0, h1]
      linear_combination hdet
    · simp only [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h0, h1]
      ring

/-- Group isomorphism `SL(2, R) ≃* Sp(2, R)` over any commutative ring `R`. -/
def slTwoMulEquivSymplecticOne (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R ≃* Matrix.symplecticGroup (Fin 1) R where
  toFun A :=
    ⟨(A : Matrix (Fin 2) (Fin 2) R).submatrix finOneSumEquiv finOneSumEquiv,
      (mem_symplecticGroup_one_iff_det_eq_one (A : Matrix (Fin 2) (Fin 2) R)).mpr A.2⟩
  invFun B :=
    ⟨(B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).submatrix
      finOneSumEquiv.symm finOneSumEquiv.symm, by
      rw [← mem_symplecticGroup_one_iff_det_eq_one]
      simp [Matrix.submatrix_submatrix]⟩
  left_inv A := by
    apply Subtype.ext
    change ((A : Matrix (Fin 2) (Fin 2) R).submatrix finOneSumEquiv finOneSumEquiv).submatrix
      finOneSumEquiv.symm finOneSumEquiv.symm = (A : Matrix (Fin 2) (Fin 2) R)
    rw [Matrix.submatrix_submatrix]
    simp
  right_inv B := by
    apply Subtype.ext
    change ((B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).submatrix
      finOneSumEquiv.symm finOneSumEquiv.symm).submatrix
      finOneSumEquiv finOneSumEquiv = (B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)
    rw [Matrix.submatrix_submatrix]
    simp
  map_mul' A B := by
    apply Subtype.ext
    change ((A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R)).submatrix
      finOneSumEquiv finOneSumEquiv =
      (A : Matrix (Fin 2) (Fin 2) R).submatrix finOneSumEquiv finOneSumEquiv *
      (B : Matrix (Fin 2) (Fin 2) R).submatrix finOneSumEquiv finOneSumEquiv
    rw [Matrix.submatrix_mul_equiv]

/-- **Corollary 6.3** (`cor:sp2-not-acc`, `symp.tex:61-63`): over an algebraically closed field `K`
of prime characteristic `p`, `SL(2, K)` is not acceptable. -/
theorem not_isAcceptable_sl_two
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ¬ IsAcceptable (Matrix.SpecialLinearGroup (Fin 2) K) := by
  rw [isAcceptable_iff_of_mulEquiv (slTwoMulEquivSymplecticOne K)]
  exact not_isAcceptable_symplecticGroup_one

/-- **Theorem 6.4** (`th:symplectic-not-acc`, `symp.tex:67-69`): over an algebraically closed field
`K` of prime characteristic `p`, `Sp(2n, K)` is not acceptable for every `n ≥ 1`. -/
theorem not_isAcceptable_symplecticGroup
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAcceptable (Matrix.symplecticGroup (Fin n) K) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact not_isAcceptable_symplecticGroup_one
    | succ k =>
      intro h
      exact ih (by omega) (isAcceptable_symplecticGroup_of_succ (k + 1) h)

/-- Corollary of Theorem 6.4 for `paperSymplecticGroup`. -/
theorem not_isAcceptable_paperSymplecticGroup
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAcceptable (paperSymplecticGroup K n) := by
  rw [← isAcceptable_iff_of_mulEquiv (symplecticGroupMulEquivPaper K n)]
  exact not_isAcceptable_symplecticGroup hn

end BaseCaseAndSL2

end Papers.arxiv_2303_01133
