/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for a class
   of pairs of commuting nilpotent matrices under simultaneous similarity", arXiv:2305.00176
   (v1), https://arxiv.org/abs/2305.00176. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00176.CanonicalRank

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Canonical Forms and Explicit Reducing Transformations (Section 3 of arXiv:2305.00176v1)

This module formalizes the canonical forms `B_{m,n,r}` and `B'_{m,n,r}`, their indecomposability,
Theorem 3.2 (explicit invertible stabilizer matrices `X ∈ Stab(J_m ⊕ J_n)` reducing any
indecomposable `B ∈ NilC(J_m ⊕ J_n)` to canonical form), and the existence half of Theorem 3.1
from Jiuzhao Hua, *Canonical forms for a class of pairs of commuting nilpotent matrices under
simultaneous similarity* (`arXiv:2305.00176v1`).

## Main declarations

* `canonicalFormB`, `canonicalFormB'`: the two families of canonical forms `B_{m,n,r}` and
  `B'_{m,n,r}` (`main.tex:316-339`).
* `IsCanonicalFormB`, `IsCanonicalFormB'`, `IsCanonicalFormPair`: predicates characterizing the
  canonical forms of Equation `(5)`.
* `isIndecomposablePair_canonicalFormB`, `isIndecomposablePair_canonicalFormB'`: proof that every
  canonical pair `(J_m ⊕ J_n, B_{m,n,r})` or `(J_m ⊕ J_n, B'_{m,n,r})` is indecomposable.
* `transformMatrixCaseI`, `transformMatrixCaseII`, `transformUnitCaseI`, `transformUnitCaseII`:
  explicit invertible elements of `Stab(J_m ⊕ J_n)` reducing `B` to canonical form.
* `conj_transformUnitCaseI_eq_canonicalFormB`, `conj_transformUnitCaseII_eq_canonicalFormB'`,
  `exists_stabilizer_conj_canonicalForm`: **Theorem 3.2**.
* `exists_similar_canonicalFormPair`: existence half of **Theorem 3.1**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.00176v1`):
* Equation `(5)` (`main.tex:313-339`): `canonicalFormB`, `canonicalFormB'`, `IsCanonicalFormPair`.
* Theorem 3.2 (`main.tex:402-469`): `conj_transformUnitCaseI_eq_canonicalFormB`,
  `conj_transformUnitCaseII_eq_canonicalFormB'`, `exists_stabilizer_conj_canonicalForm`.
* Theorem 3.1 existence (`main.tex:309-343`):
  `exists_similar_canonicalFormPair`.

## Formalization Notes

* In Theorem 3.2 Case II (`main.tex:439`), the lower-left block of `X` is printed as
  `0, 0, ..., 0, a_{m-r}, ..., a_{m-1}` without trailing zeros after `a_{m-1}`. In short-form
  coordinates (`main.tex:187-196`), `transformMatrixCaseII` places `a_{m-r}, ..., a_{m-1}` in the
  leading lower-left positions `z_0, ..., z_{r-1}` with `n - r` trailing zeros
  `z_r = ... = z_{n-1} = 0` (matching Case I's `y`-block at `main.tex:425`, the adjacent
  `b_{n-r}, ..., b_{n-1}, 0, ..., 0` block at `main.tex:439`, and all Appendix Case II reductions at
  `main.tex:510-749`); right-aligning `a_{m-r}, ..., a_{m-1}` fails to reduce `a_{m-r}` when
  `r < n` and `a_{m-r} ≠ 0` (see `transformMatrixCaseII_rightAligned_counterexample` in
  `Appendix.lean`).
-/

public section

namespace Papers.arxiv_2305_00176

open Matrix

/-! ### 1. Canonical form matrices `B_{m,n,r}` and `B'_{m,n,r}` -/

section CanonicalFormDefinitions

/-- **First canonical form matrix `B_{m,n,r}`** (`main.tex:316-327`) for `0 < n < m` and
`1 ≤ r ≤ n` with independent parameters `a_i` (`1 ≤ i ≤ m - r - 1`), `b_i` (`n - r ≤ i ≤ n - 1`),
and `d_i` (`n - r + 1 ≤ i ≤ n - 1`). Its leading cross-diagonal entry is `c_{n-r} = 1`, while
`a_i = 0` for `i ≥ m - r` and `c_i = 0` for `i ≠ n - r`. -/
@[expose] def canonicalFormB {m n : ℕ} (r : ℕ) {R : Type*} [Zero R] [One R] (a b d : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  shortFormMatrix m n
    (fun i ↦ if i = 0 then 0 else if i < m - r then a i else 0)
    (fun i ↦ if i < n - r then 0 else b i)
    (fun i ↦ if i = n - r then 1 else 0)
    (fun i ↦ if i = 0 then 0 else if i ≤ n - r then a i else d i)

/-- Definitional expansion of `canonicalFormB`. -/
theorem canonicalFormB_def {m n : ℕ} (r : ℕ) {R : Type*} [Zero R] [One R] (a b d : ℕ → R) :
    canonicalFormB (m := m) (n := n) r a b d =
      shortFormMatrix m n
        (fun i ↦ if i = 0 then 0 else if i < m - r then a i else 0)
        (fun i ↦ if i < n - r then 0 else b i)
        (fun i ↦ if i = n - r then 1 else 0)
        (fun i ↦ if i = 0 then 0 else if i ≤ n - r then a i else d i) :=
  rfl

/-- **Second canonical form matrix `B'_{m,n,r}`** (`main.tex:328-339`) for `0 < n < m` and
`1 ≤ r ≤ n` with independent parameters `a_i` (`1 ≤ i ≤ m - r - 1`),
`c_i` (`n - r + 1 ≤ i ≤ n - 1`), and `d_i` (`n - r + 1 ≤ i ≤ n - 1`). Its leading
cross-diagonal entry is `b_{n-r} = 1`, while `a_i = 0` for `i ≥ m - r`, `b_i = 0` for `i ≠ n - r`,
and `c_i = 0` for `i ≤ n - r`. -/
@[expose] def canonicalFormB' {m n : ℕ} (r : ℕ) {R : Type*} [Zero R] [One R] (a c d : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  shortFormMatrix m n
    (fun i ↦ if i = 0 then 0 else if i < m - r then a i else 0)
    (fun i ↦ if i = n - r then 1 else 0)
    (fun i ↦ if i ≤ n - r then 0 else c i)
    (fun i ↦ if i = 0 then 0 else if i ≤ n - r then a i else d i)

/-- Definitional expansion of `canonicalFormB'`. -/
theorem canonicalFormB'_def {m n : ℕ} (r : ℕ) {R : Type*} [Zero R] [One R] (a c d : ℕ → R) :
    canonicalFormB' (m := m) (n := n) r a c d =
      shortFormMatrix m n
        (fun i ↦ if i = 0 then 0 else if i < m - r then a i else 0)
        (fun i ↦ if i = n - r then 1 else 0)
        (fun i ↦ if i ≤ n - r then 0 else c i)
        (fun i ↦ if i = 0 then 0 else if i ≤ n - r then a i else d i) :=
  rfl

/-- Predicate asserting that `B` is in the first canonical form `B_{m,n,r}(a, b, d)` for some
`1 ≤ r ≤ n` and parameter sequences `a, b, d`. -/
@[expose] def IsCanonicalFormB {m n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) : Prop :=
  ∃ (r : ℕ) (_hr1 : 1 ≤ r) (_hrn : r ≤ n) (a b d : ℕ → R),
    B = canonicalFormB r a b d

/-- Predicate asserting that `B` is in the second canonical form `B'_{m,n,r}(a, c, d)` for some
`1 ≤ r ≤ n` and parameter sequences `a, c, d`. -/
@[expose] def IsCanonicalFormB' {m n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) : Prop :=
  ∃ (r : ℕ) (_hr1 : 1 ≤ r) (_hrn : r ≤ n) (a c d : ℕ → R),
    B = canonicalFormB' r a c d

/-- Predicate asserting that `(A, B)` is one of the canonical pairs `(J_m ⊕ J_n, B_{m,n,r})` or
`(J_m ⊕ J_n, B'_{m,n,r})` of Equation `(5)` (`main.tex:313-315`). -/
@[expose] def IsCanonicalFormPair {m n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin (m + n)) (Fin (m + n)) R) : Prop :=
  A = twoJordanBlock m n R ∧ (IsCanonicalFormB B ∨ IsCanonicalFormB' B)

theorem canonicalFormB_mem_nilpotentCommutator {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (a b d : ℕ → K) :
    canonicalFormB (m := m) (n := n) r a b d ∈ nilpotentCommutator (twoJordanBlock m n K) := by
  have hm : 0 < m := lt_trans hn hmn
  have hnm : n ≤ m := Nat.le_of_lt hmn
  rw [mem_nilpotentCommutator_twoJordanBlock_iff hn hmn]
  refine ⟨(commute_twoJordanBlock_iff hnm _).mpr ?_, ?_, ?_⟩
  · rw [canonicalFormB]
    exact shortFormMatrix_congr
      (fun k hk ↦ by simp [hk])
      (fun k hk ↦ by simp [hk])
      (fun k hk ↦ by simp [hk])
      (fun k hk ↦ by simp [hk])
  · rw [canonicalFormB, coeffA_shortFormMatrix _ _ _ _ hm]
    simp
  · rw [canonicalFormB, coeffD_shortFormMatrix _ _ _ _ hn]
    simp

theorem canonicalFormB'_mem_nilpotentCommutator {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (a c d : ℕ → K) :
    canonicalFormB' (m := m) (n := n) r a c d ∈ nilpotentCommutator (twoJordanBlock m n K) := by
  have hm : 0 < m := lt_trans hn hmn
  have hnm : n ≤ m := Nat.le_of_lt hmn
  rw [mem_nilpotentCommutator_twoJordanBlock_iff hn hmn]
  refine ⟨(commute_twoJordanBlock_iff hnm _).mpr ?_, ?_, ?_⟩
  · rw [canonicalFormB']
    exact shortFormMatrix_congr
      (fun k hk ↦ by simp [hk])
      (fun k hk ↦ by simp [hk])
      (fun k hk ↦ by simp [hk])
      (fun k hk ↦ by simp [hk])
  · rw [canonicalFormB', coeffA_shortFormMatrix _ _ _ _ hm]
    simp
  · rw [canonicalFormB', coeffD_shortFormMatrix _ _ _ _ hn]
    simp

end CanonicalFormDefinitions

/-! ### 2. Indecomposability of canonical-rank witnesses and canonical forms -/

section Indecomposability

private def finSumProdEquiv (m n : ℕ) (K : Type*) [Semiring K] :
    (Fin (m + n) → K) ≃ₗ[K] (Fin m → K) × (Fin n → K) where
  toFun v := (fun i ↦ v (finSumFinEquiv (Sum.inl i)), fun j ↦ v (finSumFinEquiv (Sum.inr j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p idx := Sum.elim p.1 p.2 (finSumFinEquiv.symm idx)
  left_inv v := by
    ext idx
    rcases h : finSumFinEquiv.symm idx with i | j
    · have hi : idx = finSumFinEquiv (Sum.inl i) := finSumFinEquiv.symm_apply_eq.mp h
      subst hi
      simp
    · have hj : idx = finSumFinEquiv (Sum.inr j) := finSumFinEquiv.symm_apply_eq.mp h
      subst hj
      simp
  right_inv p := by
    rcases p with ⟨u, w⟩
    ext i <;> simp

private theorem reindex_mul_self {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (M N : Matrix α α R) :
    Matrix.reindex e e (M * N) = Matrix.reindex e e M * Matrix.reindex e e N := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e.symm (fun k ↦ M (e.symm i) k * N k (e.symm j))).symm

private theorem reindex_pow_self {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Semiring R]
    (e : α ≃ β) (M : Matrix α α R) (k : ℕ) :
    Matrix.reindex e e (M ^ k) = (Matrix.reindex e e M) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  | succ d ih =>
    rw [pow_succ, pow_succ, reindex_mul_self, ih]

private theorem submoduleProdFinrank {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    (p : Submodule K M) (q : Submodule K N) :
    Module.finrank K ↥(p.prod q) = Module.finrank K p + Module.finrank K q := by
  let e : ↥(p.prod q) ≃ₗ[K] p × q :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

private theorem nilpotent_pow_dim_eq_zero {p k : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin p) (Fin p) K} (hpow : A ^ k = 0) : A ^ p = 0 := by
  classical
  let f : Module.End K (Fin p → K) := A.mulVecLin
  have hf_nil : IsNilpotent f :=
    ⟨k, by
      dsimp only [f]
      rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow, hpow, Matrix.toLin'_apply',
        Matrix.mulVecLin_zero]⟩
  obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hf_nil
  have hsum_len : ∑ i : ι, c.len i = p := by
    have hdim := c.finrank_eq_sum_len
    rw [Module.finrank_fin_fun] at hdim
    exact hdim.symm
  have hker_p : LinearMap.ker (f ^ p) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [c.finrank_ker_pow p, Module.finrank_fin_fun]
    have hsum_eq : (∑ i : ι, min p (c.len i)) = ∑ i : ι, c.len i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : c.len i ≤ p :=
        le_trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i))
          (le_of_eq hsum_len)
      exact min_eq_right hle
    exact hsum_eq.trans hsum_len
  ext i j
  have hv : (f ^ p) (Pi.single j 1) = 0 := by
    rw [← LinearMap.mem_ker, hker_p]
    trivial
  have hfp : f ^ p = (A ^ p).mulVecLin := by
    dsimp only [f]
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow]
    rfl
  rw [hfp, Matrix.mulVecLin_apply] at hv
  simpa [Matrix.mulVec_single_one] using congrFun hv i

private theorem directSum_mulVec_inl {n₁ n₂ : ℕ} {R : Type*} [Semiring R]
    (A₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R)
    (v : Fin (n₁ + n₂) → R) (i : Fin n₁) :
    (directSum A₁ A₂ *ᵥ v) (finSumFinEquiv (Sum.inl i)) =
      (A₁ *ᵥ fun i' ↦ v (finSumFinEquiv (Sum.inl i'))) i := by
  rw [directSum_def, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h0 :
      ∑ j : Fin n₂,
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂))
          (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) *
          v (finSumFinEquiv (Sum.inr j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂]
  rw [h0, add_zero, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]

private theorem directSum_mulVec_inr {n₁ n₂ : ℕ} {R : Type*} [Semiring R]
    (A₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R)
    (v : Fin (n₁ + n₂) → R) (j : Fin n₂) :
    (directSum A₁ A₂ *ᵥ v) (finSumFinEquiv (Sum.inr j)) =
      (A₂ *ᵥ fun j' ↦ v (finSumFinEquiv (Sum.inr j'))) j := by
  rw [directSum_def, Matrix.mulVec, dotProduct,
    ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h0 :
      ∑ i : Fin n₁,
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂))
          (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) *
          v (finSumFinEquiv (Sum.inl i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁]
  rw [h0, zero_add, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]

private theorem ker_finrank_directSum {n₁ n₂ : ℕ} {K : Type*} [Field K]
    (A₁ : Matrix (Fin n₁) (Fin n₁) K) (A₂ : Matrix (Fin n₂) (Fin n₂) K) :
    Module.finrank K (LinearMap.ker (directSum A₁ A₂).mulVecLin) =
      Module.finrank K (LinearMap.ker A₁.mulVecLin) +
        Module.finrank K (LinearMap.ker A₂.mulVecLin) := by
  let e := finSumProdEquiv n₁ n₂ K
  have hmap :
      Submodule.map e.toLinearMap (LinearMap.ker (directSum A₁ A₂).mulVecLin) =
        (LinearMap.ker A₁.mulVecLin).prod (LinearMap.ker A₂.mulVecLin) := by
    ext ⟨u, w⟩
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_prod,
      LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, hv, hvw⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvw
      refine ⟨?_, ?_⟩
      · ext i
        have hrow := congrFun hv (finSumFinEquiv (Sum.inl i))
        rw [directSum_mulVec_inl] at hrow
        exact hrow
      · ext j
        have hrow := congrFun hv (finSumFinEquiv (Sum.inr j))
        rw [directSum_mulVec_inr] at hrow
        exact hrow
    · rintro ⟨hu, hw⟩
      refine ⟨e.symm (u, w), ?_, e.apply_symm_apply (u, w)⟩
      ext idx
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      rcases s with i | j
      · rw [directSum_mulVec_inl]
        have heq : (fun i' ↦ e.symm (u, w) (finSumFinEquiv (Sum.inl i'))) = u := by
          ext i'; simp [e, finSumProdEquiv]
        rw [heq]
        exact congrFun hu i
      · rw [directSum_mulVec_inr]
        have heq : (fun j' ↦ e.symm (u, w) (finSumFinEquiv (Sum.inr j'))) = w := by
          ext j'; simp [e, finSumProdEquiv]
        rw [heq]
        exact congrFun hw j
  have hfin_map := LinearEquiv.finrank_map_eq e (LinearMap.ker (directSum A₁ A₂).mulVecLin)
  rw [← hfin_map, hmap, submoduleProdFinrank]

private theorem ker_finrank_twoJordanBlock {m n : ℕ} {K : Type*} [Field K]
    (hm : 0 < m) (hn : 0 < n) :
    Module.finrank K (LinearMap.ker (twoJordanBlock m n K).mulVecLin) = 2 := by
  classical
  have h1 : Module.finrank K (LinearMap.ker (upperJordanBlock m (0 : K)).mulVecLin) = 1 := by
    have h := finrank_ker_upperJordanBlock_sub_pow (K := K) m 0 0 1
    rw [map_zero, sub_zero, pow_one, Nat.min_eq_left hm] at h
    simpa using h
  have h2 : Module.finrank K (LinearMap.ker (upperJordanBlock n (0 : K)).mulVecLin) = 1 := by
    have h := finrank_ker_upperJordanBlock_sub_pow (K := K) n 0 0 1
    rw [map_zero, sub_zero, pow_one, Nat.min_eq_left hn] at h
    simpa using h
  rw [twoJordanBlock_def, ker_finrank_directSum, h1, h2]

private theorem ker_finrank_pow_twoJordanBlock {m n k : ℕ} {K : Type*} [Field K] :
    Module.finrank K (LinearMap.ker ((twoJordanBlock m n K) ^ k).mulVecLin) =
      min k m + min k n := by
  classical
  have hpow : (twoJordanBlock m n K) ^ k =
      directSum ((upperJordanBlock m (0 : K)) ^ k) ((upperJordanBlock n (0 : K)) ^ k) := by
    induction k with
    | zero => simp [twoJordanBlock_def]
    | succ d ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, twoJordanBlock_def, directSum_mul]
  have h1 : Module.finrank K (LinearMap.ker ((upperJordanBlock m (0 : K)) ^ k).mulVecLin) =
      min k m := by
    have h := finrank_ker_upperJordanBlock_sub_pow (K := K) m 0 0 k
    rw [map_zero, sub_zero] at h
    simpa using h
  have h2 : Module.finrank K (LinearMap.ker ((upperJordanBlock n (0 : K)) ^ k).mulVecLin) =
      min k n := by
    have h := finrank_ker_upperJordanBlock_sub_pow (K := K) n 0 0 k
    rw [map_zero, sub_zero] at h
    simpa using h
  rw [hpow, ker_finrank_directSum, h1, h2]

private theorem one_le_ker_finrank_of_pow_eq_zero {p k : ℕ} {K : Type*} [Field K]
    (hp : 0 < p) {A : Matrix (Fin p) (Fin p) K} (hpow : A ^ k = 0) :
    1 ≤ Module.finrank K (LinearMap.ker A.mulVecLin) := by
  by_contra h0
  have hfin0 : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hker_bot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hfin0
  have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker_bot
  have hinj_pow : ∀ d : ℕ, Function.Injective ((A ^ d).mulVecLin) := by
    intro d
    induction d with
    | zero =>
      simp [Function.injective_id]
    | succ d ih =>
      rw [pow_succ', Matrix.mulVecLin_mul]
      exact hinj.comp ih
  let v₀ : Fin p → K := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hp⟩)
  have heq : (A ^ k).mulVecLin v₀ = (A ^ k).mulVecLin 0 := by
    simp [hpow]
  exact hv₀ (hinj_pow k heq)

private def directSumUnit {m n : ℕ} {R : Type*} [CommRing R]
    (P₁ : (Matrix (Fin m) (Fin m) R)ˣ) (P₂ : (Matrix (Fin n) (Fin n) R)ˣ) :
    (Matrix (Fin (m + n)) (Fin (m + n)) R)ˣ where
  val := directSum P₁.val P₂.val
  inv := directSum P₁.inv P₂.inv
  val_inv := by rw [directSum_mul, P₁.val_inv, P₂.val_inv, directSum_one]
  inv_val := by rw [directSum_mul, P₁.inv_val, P₂.inv_val, directSum_one]

/-- **Converse to Lemma 2.1 (indecomposability of canonical-rank witnesses).**
If `0 < n < m`, `1 ≤ r ≤ n`, `B ∈ nilpotentCommutator (J_m ⊕ J_n)` satisfies
`(b_{n-r}, c_{n-r}) ≠ (0, 0)`, `(b_i, c_i) = (0, 0)` for `i < n - r`, and `d_i = a_i` for
`1 ≤ i ≤ n - r`, then `(J_m ⊕ J_n, B)` is indecomposable (and hence has canonical rank `r`). -/
theorem isIndecomposablePair_of_canonical_witness {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hne : coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0)
    (hvan : ∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0)
    (had : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i) :
    IsIndecomposablePair (twoJordanBlock m n K) B := by
  intro hdec
  have hm : 0 < m := lt_trans hn hmn
  have hnm : n ≤ m := Nat.le_of_lt hmn
  obtain ⟨n₁, n₂, hn₁, hn₂, hsum, A₁, B₁, A₂, B₂, hsim⟩ := hdec
  let M_A : Matrix (Fin (m + n)) (Fin (m + n)) K :=
    Matrix.reindex (finCongr hsum) (finCongr hsum) (directSum A₁ A₂)
  have hsimA : (twoJordanBlock m n K).IsSimilar M_A := hsim.isSimilar_fst
  have hpowM : M_A ^ m = 0 := by
    have hp := (hsimA.pow m).symm
    rw [twoJordanBlock_pow_eq_zero (le_refl m) hnm] at hp
    exact hp.eq_zero_of_isSimilar_zero
  have hpow_dir : (directSum A₁ A₂) ^ m = 0 := by
    have hreindex :
        Matrix.reindex (finCongr hsum) (finCongr hsum) ((directSum A₁ A₂) ^ m) = 0 := by
      rw [reindex_pow_self]
      exact hpowM
    ext i j
    have h := congrFun (congrFun hreindex (finCongr hsum i)) (finCongr hsum j)
    simpa [Matrix.reindex_apply] using h
  have hpowA₁ : A₁ ^ m = 0 := by
    have hp : ∀ t : ℕ, (directSum A₁ A₂) ^ t = directSum (A₁ ^ t) (A₂ ^ t) := by
      intro t
      induction t with
      | zero => simp
      | succ d ih => rw [pow_succ, pow_succ, pow_succ, ih, directSum_mul]
    rw [hp m] at hpow_dir
    ext i j
    have h := congrFun (congrFun hpow_dir (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
    simpa [directSum_def] using h
  have hpowA₂ : A₂ ^ m = 0 := by
    have hp : ∀ t : ℕ, (directSum A₁ A₂) ^ t = directSum (A₁ ^ t) (A₂ ^ t) := by
      intro t
      induction t with
      | zero => simp
      | succ d ih => rw [pow_succ, pow_succ, pow_succ, ih, directSum_mul]
    rw [hp m] at hpow_dir
    ext i j
    have h := congrFun (congrFun hpow_dir (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
    simpa [directSum_def] using h
  have hfinrank_reindex : ∀ {p q : ℕ} (h : p = q) (M : Matrix (Fin p) (Fin p) K),
      Module.finrank K (LinearMap.ker (Matrix.reindex (finCongr h) (finCongr h) M).mulVecLin) =
        Module.finrank K (LinearMap.ker M.mulVecLin) := by
    intro p q h M
    subst h
    have hM : Matrix.reindex (finCongr (rfl : p = p)) (finCongr (rfl : p = p)) M = M := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [hM]
  have hkerM : Module.finrank K (LinearMap.ker M_A.mulVecLin) = 2 := by
    rw [← hsimA.finrank_ker_eq, ker_finrank_twoJordanBlock hm hn]
  have hker_dir :
      Module.finrank K (LinearMap.ker (directSum A₁ A₂).mulVecLin) =
        Module.finrank K (LinearMap.ker M_A.mulVecLin) :=
    (hfinrank_reindex hsum (directSum A₁ A₂)).symm
  rw [ker_finrank_directSum, hkerM] at hker_dir
  have hk1_ge : 1 ≤ Module.finrank K (LinearMap.ker A₁.mulVecLin) :=
    one_le_ker_finrank_of_pow_eq_zero hn₁ hpowA₁
  have hk2_ge : 1 ≤ Module.finrank K (LinearMap.ker A₂.mulVecLin) :=
    one_le_ker_finrank_of_pow_eq_zero hn₂ hpowA₂
  have hk1 : Module.finrank K (LinearMap.ker A₁.mulVecLin) = 1 := by omega
  have hk2 : Module.finrank K (LinearMap.ker A₂.mulVecLin) = 1 := by omega
  have hA₁_sim : A₁.IsSimilar (upperJordanBlock n₁ 0) :=
    (isSimilar_upperJordanBlock_iff hn₁ A₁ 0).mpr
      ⟨by simpa [map_zero] using nilpotent_pow_dim_eq_zero hpowA₁,
       by rw [map_zero, sub_zero]; exact hk1⟩
  have hA₂_sim : A₂.IsSimilar (upperJordanBlock n₂ 0) :=
    (isSimilar_upperJordanBlock_iff hn₂ A₂ 0).mpr
      ⟨by simpa [map_zero] using nilpotent_pow_dim_eq_zero hpowA₂,
       by rw [map_zero, sub_zero]; exact hk2⟩
  have hJ_sim : (twoJordanBlock m n K).IsSimilar
      (Matrix.reindex (finCongr hsum) (finCongr hsum) (twoJordanBlock n₁ n₂ K)) := by
    refine hsimA.trans ?_
    have hdir_sim : (directSum A₁ A₂).IsSimilar (twoJordanBlock n₁ n₂ K) := by
      rw [twoJordanBlock_def]
      obtain ⟨P₁, hP₁⟩ := isSimilar_iff.mp hA₁_sim
      obtain ⟨P₂, hP₂⟩ := isSimilar_iff.mp hA₂_sim
      refine isSimilar_iff.mpr ⟨directSumUnit P₁ P₂, ?_⟩
      change directSum P₁.val P₂.val * directSum A₁ A₂ * directSum P₁.inv P₂.inv = _
      rw [directSum_mul, directSum_mul, hP₁, hP₂]
    obtain ⟨Q, hQ⟩ := isSimilar_iff.mp hdir_sim
    refine isSimilar_iff.mpr ⟨⟨Matrix.reindex (finCongr hsum) (finCongr hsum) Q.val,
      Matrix.reindex (finCongr hsum) (finCongr hsum) Q.inv, ?_, ?_⟩, ?_⟩
    · rw [← reindex_mul_self, Q.val_inv]
      ext i j
      simp [Matrix.reindex_apply, Matrix.one_apply]
    · rw [← reindex_mul_self, Q.inv_val]
      ext i j
      simp [Matrix.reindex_apply, Matrix.one_apply]
    · change Matrix.reindex (finCongr hsum) (finCongr hsum) Q.val * M_A *
        Matrix.reindex (finCongr hsum) (finCongr hsum) Q.inv = _
      dsimp only [M_A]
      rw [← reindex_mul_self, ← reindex_mul_self, hQ]
  have hker_k : ∀ k : ℕ, min k m + min k n = min k n₁ + min k n₂ := by
    intro k
    have h1 := ((hJ_sim.pow k)).finrank_ker_eq
    have hre :
        Module.finrank K
          (LinearMap.ker
            ((Matrix.reindex (finCongr hsum) (finCongr hsum)
              (twoJordanBlock n₁ n₂ K)) ^ k).mulVecLin) =
        Module.finrank K (LinearMap.ker ((twoJordanBlock n₁ n₂ K) ^ k).mulVecLin) := by
      rw [← reindex_pow_self]
      exact hfinrank_reindex hsum ((twoJordanBlock n₁ n₂ K) ^ k)
    rw [hre, ker_finrank_pow_twoJordanBlock, ker_finrank_pow_twoJordanBlock] at h1
    exact h1
  have hker_n := hker_k n
  have hker_max := hker_k (max n₁ n₂)
  have hn_le1 : n ≤ n₁ := by omega
  have hn_le2 : n ≤ n₂ := by omega
  have hm_le_max : m ≤ max n₁ n₂ := by omega
  have hex_off_zero : ∃ X ∈ stabilizerSubgroup (twoJordanBlock m n K),
      coeffB hnm (X.inv * B * X.val) (n - r) = 0 ∧
        coeffC hnm (X.inv * B * X.val) (n - r) = 0 := by
    by_cases hcase : n₁ = m
    · have hn₂_eq : n₂ = n := by omega
      subst n₁; subst n₂
      obtain ⟨P₁, hP₁⟩ := isSimilar_iff.mp hA₁_sim.symm
      obtain ⟨P₂, hP₂⟩ := isSimilar_iff.mp hA₂_sim.symm
      obtain ⟨Q, hQA, hQB⟩ := hsim
      have hQ' : Q.inv * twoJordanBlock m n K * Q.val = directSum A₁ A₂ := by
        simpa using hQA
      have hQB' : Q.inv * B * Q.val = directSum B₁ B₂ := by
        simpa using hQB
      let X : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ := Q * directSumUnit P₁ P₂
      have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) := by
        rw [mem_stabilizerSubgroup_iff]
        have hX_assoc :
            X.inv * twoJordanBlock m n K * X.val =
              (directSumUnit P₁ P₂).inv * (Q.inv * twoJordanBlock m n K * Q.val) *
                (directSumUnit P₁ P₂).val := by
          simp only [X, Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
        rw [hX_assoc, hQ']
        change directSum P₁.inv P₂.inv * directSum A₁ A₂ * directSum P₁.val P₂.val = _
        have hP₁' : P₁.inv * A₁ * P₁.val = upperJordanBlock m 0 := by
          calc
            P₁.inv * A₁ * P₁.val = P₁.inv * (P₁.val * upperJordanBlock m 0 * P₁.inv) * P₁.val := by
              rw [hP₁]
            _ = (P₁.inv * P₁.val) * upperJordanBlock m 0 * (P₁.inv * P₁.val) := by
              simp [mul_assoc]
            _ = upperJordanBlock m 0 := by simp
        have hP₂' : P₂.inv * A₂ * P₂.val = upperJordanBlock n 0 := by
          calc
            P₂.inv * A₂ * P₂.val = P₂.inv * (P₂.val * upperJordanBlock n 0 * P₂.inv) * P₂.val := by
              rw [hP₂]
            _ = (P₂.inv * P₂.val) * upperJordanBlock n 0 * (P₂.inv * P₂.val) := by
              simp [mul_assoc]
            _ = upperJordanBlock n 0 := by simp
        rw [directSum_mul, directSum_mul, hP₁', hP₂', twoJordanBlock_def]
      have hXB : X.inv * B * X.val =
          directSum (P₁.inv * B₁ * P₁.val) (P₂.inv * B₂ * P₂.val) := by
        have hXB_assoc :
            X.inv * B * X.val =
              (directSumUnit P₁ P₂).inv * (Q.inv * B * Q.val) *
                (directSumUnit P₁ P₂).val := by
          simp only [X, Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
        rw [hXB_assoc, hQB']
        change directSum P₁.inv P₂.inv * directSum B₁ B₂ * directSum P₁.val P₂.val = _
        rw [directSum_mul, directSum_mul]
      refine ⟨X, hX_mem, ?_, ?_⟩
      · rw [hXB, coeffB_def]
        split_ifs
        · rw [directSum_def, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
        · rfl
      · rw [hXB, coeffC_def]
        split_ifs
        · rw [directSum_def, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
        · rfl
    · have hn₁_eq : n₁ = n := by omega
      have hn₂_eq : n₂ = m := by omega
      subst n₁; subst n₂
      obtain ⟨P₁, hP₁⟩ := isSimilar_iff.mp hA₂_sim.symm
      obtain ⟨P₂, hP₂⟩ := isSimilar_iff.mp hA₁_sim.symm
      obtain ⟨Q, hQA, hQB⟩ := hsim
      let swapEquiv : Fin (m + n) ≃ Fin (m + n) :=
        finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans
          (finSumFinEquiv.trans (finCongr hsum)))
      let S : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ :=
        { val := Matrix.of fun i j ↦ if swapEquiv j = i then 1 else 0
          inv := Matrix.of fun i j ↦ if swapEquiv i = j then 1 else 0
          val_inv := by
            ext i j
            rw [Matrix.mul_apply, Finset.sum_eq_single (swapEquiv.symm i)]
            · simp [Matrix.one_apply, swapEquiv.apply_symm_apply]
            · intro k _ hne
              have hik : swapEquiv k ≠ i := fun h ↦
                hne (swapEquiv.injective (by rw [swapEquiv.apply_symm_apply, h]))
              simp [hik]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          inv_val := by
            ext i j
            rw [Matrix.mul_apply, Finset.sum_eq_single (swapEquiv i)]
            · simp [Matrix.one_apply, eq_comm]
            · intro k _ hne
              simp [Ne.symm hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _)) }
      have hS_dir : ∀ (U : Matrix (Fin n) (Fin n) K) (V : Matrix (Fin m) (Fin m) K),
          S.inv * Matrix.reindex (finCongr hsum) (finCongr hsum) (directSum U V) * S.val =
            directSum V U := by
        intro U V
        have hmul_idx : ∀ (M : Matrix (Fin (m + n)) (Fin (m + n)) K) (i j : Fin (m + n)),
            (S.inv * M * S.val) i j = M (swapEquiv i) (swapEquiv j) := by
          intro M i j
          rw [Matrix.mul_apply, Finset.sum_eq_single (swapEquiv j)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (swapEquiv i)]
            · simp [S]
            · intro k _ hne
              simp [S, Ne.symm hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          · intro k _ hne
            simp [S, Ne.symm hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hswap_inl : ∀ i₁ : Fin m,
            swapEquiv (finSumFinEquiv (Sum.inl i₁)) =
              finCongr hsum (finSumFinEquiv (Sum.inr i₁)) := by
          intro i₁
          simp [swapEquiv]
        have hswap_inr : ∀ j₁ : Fin n,
            swapEquiv (finSumFinEquiv (Sum.inr j₁)) =
              finCongr hsum (finSumFinEquiv (Sum.inl j₁)) := by
          intro j₁
          simp [swapEquiv]
        ext idx₁ idx₂
        rw [hmul_idx]
        obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
        obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
        rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hswap_inl,
            directSum_def, Equiv.symm_apply_apply, fromBlocks_apply₂₂, fromBlocks_apply₁₁]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hswap_inl, hswap_inr,
            directSum_def, Equiv.symm_apply_apply, fromBlocks_apply₂₁,
            fromBlocks_apply₁₂, Matrix.zero_apply]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hswap_inl, hswap_inr,
            directSum_def, Equiv.symm_apply_apply, fromBlocks_apply₁₂,
            fromBlocks_apply₂₁, Matrix.zero_apply]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hswap_inr,
            directSum_def, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
      let X : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ := Q * S * directSumUnit P₁ P₂
      have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) := by
        rw [mem_stabilizerSubgroup_iff]
        have hX_inv : X.inv = (directSumUnit P₁ P₂).inv * (S.inv * Q.inv) := by
          simp [X, _root_.mul_inv_rev, mul_assoc]
        have hX_val : X.val = (Q.val * S.val) * (directSumUnit P₁ P₂).val := by
          simp [X, mul_assoc]
        calc
          X.inv * twoJordanBlock m n K * X.val =
              (directSumUnit P₁ P₂).inv *
                (S.inv * (Q.inv * twoJordanBlock m n K * Q.val) * S.val) *
                (directSumUnit P₁ P₂).val := by
            rw [hX_inv, hX_val]
            simp only [mul_assoc]
          _ = directSum P₁.inv P₂.inv * directSum A₂ A₁ * directSum P₁.val P₂.val := by
            rw [hQA, hS_dir A₁ A₂]
            rfl
          _ = twoJordanBlock m n K := by
            have hP₁' : P₁.inv * A₂ * P₁.val = upperJordanBlock m 0 := by
              calc
                P₁.inv * A₂ * P₁.val =
                  P₁.inv * (P₁.val * upperJordanBlock m 0 * P₁.inv) * P₁.val := by
                  rw [hP₁]
                _ = (P₁.inv * P₁.val) * upperJordanBlock m 0 * (P₁.inv * P₁.val) := by
                  simp [mul_assoc]
                _ = upperJordanBlock m 0 := by simp
            have hP₂' : P₂.inv * A₁ * P₂.val = upperJordanBlock n 0 := by
              calc
                P₂.inv * A₁ * P₂.val =
                  P₂.inv * (P₂.val * upperJordanBlock n 0 * P₂.inv) * P₂.val := by
                  rw [hP₂]
                _ = (P₂.inv * P₂.val) * upperJordanBlock n 0 * (P₂.inv * P₂.val) := by
                  simp [mul_assoc]
                _ = upperJordanBlock n 0 := by simp
            rw [directSum_mul, directSum_mul, hP₁', hP₂', twoJordanBlock_def]
      have hXB : X.inv * B * X.val =
          directSum (P₁.inv * B₂ * P₁.val) (P₂.inv * B₁ * P₂.val) := by
        have hX_inv : X.inv = (directSumUnit P₁ P₂).inv * (S.inv * Q.inv) := by
          simp [X, _root_.mul_inv_rev, mul_assoc]
        have hX_val : X.val = (Q.val * S.val) * (directSumUnit P₁ P₂).val := by
          simp [X, mul_assoc]
        calc
          X.inv * B * X.val =
              (directSumUnit P₁ P₂).inv * (S.inv * (Q.inv * B * Q.val) * S.val) *
                (directSumUnit P₁ P₂).val := by
            rw [hX_inv, hX_val]
            simp only [mul_assoc]
          _ = directSum P₁.inv P₂.inv * directSum B₂ B₁ * directSum P₁.val P₂.val := by
            rw [hQB, hS_dir B₁ B₂]
            rfl
          _ = directSum (P₁.inv * B₂ * P₁.val) (P₂.inv * B₁ * P₂.val) := by
            rw [directSum_mul, directSum_mul]
      refine ⟨X, hX_mem, ?_, ?_⟩
      · rw [hXB, coeffB_def]
        split_ifs
        · rw [directSum_def, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
        · rfl
      · rw [hXB, coeffC_def]
        split_ifs
        · rw [directSum_def, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
        · rfl
  obtain ⟨X, hX_mem, hb0, hc0⟩ := hex_off_zero
  obtain ⟨hx₀, hw₀, _, _, hb_lead, hc_lead⟩ :=
    stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hB hvan had hX_mem
  rcases hne with hb | hc
  · apply hb
    have hmul : coeffB hnm B (n - r) * coeffD X.val 0 * (coeffA X.val 0)⁻¹ = 0 := by
      rw [← hb_lead, hb0]
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
      (inv_ne_zero hx₀))).resolve_right hw₀)
  · apply hc
    have hmul : coeffC hnm B (n - r) * coeffA X.val 0 * (coeffD X.val 0)⁻¹ = 0 := by
      rw [← hc_lead, hc0]
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
      (inv_ne_zero hw₀))).resolve_right hx₀)

theorem isIndecomposablePair_canonicalFormB {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b d : ℕ → K) :
    IsIndecomposablePair (twoJordanBlock m n K) (canonicalFormB r a b d) := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  refine isIndecomposablePair_of_canonical_witness hn hmn hr1 hrn
    (canonicalFormB_mem_nilpotentCommutator hn hmn a b d) ?_ ?_ ?_
  · right
    rw [canonicalFormB, coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp
  · intro i hi
    rw [canonicalFormB, coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [hi, Nat.ne_of_lt hi]
  · intro i hi1 hir
    rw [canonicalFormB, coeffD_shortFormMatrix _ _ _ _ (by omega),
      coeffA_shortFormMatrix _ _ _ _ (by omega)]
    have hi0 : i ≠ 0 := by omega
    have him : i < m - r := by omega
    simp [hi0, hir, him]

theorem isIndecomposablePair_canonicalFormB' {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c d : ℕ → K) :
    IsIndecomposablePair (twoJordanBlock m n K) (canonicalFormB' r a c d) := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  refine isIndecomposablePair_of_canonical_witness hn hmn hr1 hrn
    (canonicalFormB'_mem_nilpotentCommutator hn hmn a c d) ?_ ?_ ?_
  · left
    rw [canonicalFormB', coeffB_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp
  · intro i hi
    rw [canonicalFormB', coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [Nat.ne_of_lt hi, Nat.le_of_lt hi]
  · intro i hi1 hir
    rw [canonicalFormB', coeffD_shortFormMatrix _ _ _ _ (by omega),
      coeffA_shortFormMatrix _ _ _ _ (by omega)]
    have hi0 : i ≠ 0 := by omega
    have him : i < m - r := by omega
    simp [hi0, hir, him]

end Indecomposability

/-! ### 3. Theorem 3.2: Explicit stabilizer matrices reducing `(J_m ⊕ J_n, B)` to canonical form -/

section Theorem3_2

/-- **Explicit stabilizer matrix `X` in Case I (`c_{n-r} ≠ 0`) of Theorem 3.2**
(`main.tex:420-430`):
`X = shortFormMatrix m n x y 0 w` with `x = δ_0`, `y_i = a_{m - r + i}` (`0 ≤ i < r`),
`z = 0`, and `w_i = c_{n - r + i}` (`0 ≤ i < r`). -/
@[expose] def transformMatrixCaseI {m n r : ℕ} {R : Type*} [Zero R] [One R]
    (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  let _ := hmn; let _ := hr1; let _ := hrn
  shortFormMatrix m n
    (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ if i < r then a (m - r + i) else 0)
    (fun _ ↦ 0)
    (fun i ↦ if i < r then c (n - r + i) else 0)

/-- Definitional expansion of `transformMatrixCaseI`. -/
theorem transformMatrixCaseI_def {m n r : ℕ} {R : Type*} [Zero R] [One R]
    (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c : ℕ → R) :
    transformMatrixCaseI hmn hr1 hrn a c =
      shortFormMatrix m n
        (fun i ↦ if i = 0 then 1 else 0)
        (fun i ↦ if i < r then a (m - r + i) else 0)
        (fun _ ↦ 0)
        (fun i ↦ if i < r then c (n - r + i) else 0) :=
  rfl

/-- **Explicit stabilizer matrix `X` in Case II (`c_{n-r} = 0 ∧ b_{n-r} ≠ 0`) of Theorem 3.2**
(`main.tex:431-442`, `main.tex:439`):
`X = shortFormMatrix m n x 0 z w` with `x = δ_0`, `y = 0`, `z_i = a_{m - r + i}` (`0 ≤ i < r`)
left-aligned with trailing zeros `z_i = 0` (`r ≤ i < n`), and `w_i = b_{n - r + i}` (`0 ≤ i < r`)
with trailing zeros `w_i = 0` (`r ≤ i < n`). -/
@[expose] def transformMatrixCaseII {m n r : ℕ} {R : Type*} [Zero R] [One R]
    (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  let _ := hmn; let _ := hr1; let _ := hrn
  shortFormMatrix m n
    (fun i ↦ if i = 0 then 1 else 0)
    (fun _ ↦ 0)
    (fun i ↦ if i < r then a (m - r + i) else 0)
    (fun i ↦ if i < r then b (n - r + i) else 0)

/-- Definitional expansion of `transformMatrixCaseII`. -/
theorem transformMatrixCaseII_def {m n r : ℕ} {R : Type*} [Zero R] [One R]
    (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b : ℕ → R) :
    transformMatrixCaseII hmn hr1 hrn a b =
      shortFormMatrix m n
        (fun i ↦ if i = 0 then 1 else 0)
        (fun _ ↦ 0)
        (fun i ↦ if i < r then a (m - r + i) else 0)
        (fun i ↦ if i < r then b (n - r + i) else 0) :=
  rfl

/-- Unit wrapper for `transformMatrixCaseI` when `c (n - r) ≠ 0`. -/
noncomputable def transformUnitCaseI {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c : ℕ → K)
    (hc : c (n - r) ≠ 0) : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ :=
  let _ := hrn
  IsUnit.unit ((isUnit_shortFormMatrix_iff hn hmn
    (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ if i < r then a (m - r + i) else 0)
    (fun _ ↦ 0)
    (fun i ↦ if i < r then c (n - r + i) else 0)).mpr
    ⟨one_ne_zero, by simpa [show 0 < r by omega] using hc⟩)

/-- Unit wrapper for `transformMatrixCaseII` when `b (n - r) ≠ 0`. -/
noncomputable def transformUnitCaseII {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b : ℕ → K)
    (hb : b (n - r) ≠ 0) : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ :=
  let _ := hrn
  IsUnit.unit ((isUnit_shortFormMatrix_iff hn hmn
    (fun i ↦ if i = 0 then 1 else 0)
    (fun _ ↦ 0)
    (fun i ↦ if i < r then a (m - r + i) else 0)
    (fun i ↦ if i < r then b (n - r + i) else 0)).mpr
    ⟨one_ne_zero, by simpa [show 0 < r by omega] using hb⟩)

@[simp]
theorem transformUnitCaseI_val {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c : ℕ → K)
    (hc : c (n - r) ≠ 0) :
    (transformUnitCaseI hn hmn hr1 hrn a c hc).val = transformMatrixCaseI hmn hr1 hrn a c :=
  IsUnit.unit_spec _

@[simp]
theorem transformUnitCaseII_val {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b : ℕ → K)
    (hb : b (n - r) ≠ 0) :
    (transformUnitCaseII hn hmn hr1 hrn a b hb).val = transformMatrixCaseII hmn hr1 hrn a b :=
  IsUnit.unit_spec _

theorem transformUnitCaseI_mem_stabilizerSubgroup {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c : ℕ → K)
    (hc : c (n - r) ≠ 0) :
    transformUnitCaseI hn hmn hr1 hrn a c hc ∈ stabilizerSubgroup (twoJordanBlock m n K) := by
  apply mem_stabilizerSubgroup_of_commute
  rw [commute_twoJordanBlock_iff (Nat.le_of_lt hmn), transformUnitCaseI_val, transformMatrixCaseI]
  exact shortFormMatrix_congr
    (fun k hk ↦ by simp [hk]) (fun k hk ↦ by simp [hk])
    (fun k hk ↦ by simp [hk]) (fun k hk ↦ by simp [hk])

theorem transformUnitCaseII_mem_stabilizerSubgroup {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b : ℕ → K)
    (hb : b (n - r) ≠ 0) :
    transformUnitCaseII hn hmn hr1 hrn a b hb ∈ stabilizerSubgroup (twoJordanBlock m n K) := by
  apply mem_stabilizerSubgroup_of_commute
  rw [commute_twoJordanBlock_iff (Nat.le_of_lt hmn), transformUnitCaseII_val, transformMatrixCaseII]
  exact shortFormMatrix_congr
    (fun k hk ↦ by simp [hk]) (fun k hk ↦ by simp [hk])
    (fun k hk ↦ by simp [hk]) (fun k hk ↦ by simp [hk])

/-- **Theorem 3.2, Part I (`main.tex:419-430`).**
When `B ∈ nilpotentCommutator (J_m ⊕ J_n)` has canonical rank `r` (`1 ≤ r ≤ n`) and
`c_{n-r} ≠ 0`, conjugating `B` by `X = transformUnitCaseI` produces `X⁻¹ * B * X` in the first
canonical form `B_{m,n,r}`. -/
theorem conj_transformUnitCaseI_eq_canonicalFormB {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hvan : ∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0)
    (had : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i)
    (hc : coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0) :
    let X := transformUnitCaseI hn hmn hr1 hrn (coeffA B) (coeffC (Nat.le_of_lt hmn) B) hc
    let B' := X.inv * B * X.val
    B' = canonicalFormB r (coeffA B) (coeffB (Nat.le_of_lt hmn) B') (coeffD B') ∧
      IsCanonicalFormB B' := by
  intro X B'
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := lt_trans hn hmn
  obtain ⟨hcommB, ha0, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hsfB := (commute_twoJordanBlock_iff hnm B).mp hcommB
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) :=
    transformUnitCaseI_mem_stabilizerSubgroup hn hmn hr1 hrn _ _ hc
  have hB' : B' ∈ nilpotentCommutator (twoJordanBlock m n K) :=
    conj_mem_nilpotentCommutator hB hX_mem
  obtain ⟨hcommB', ha'0, hd'0⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B').mp hB'
  have hsfB' := (commute_twoJordanBlock_iff hnm B').mp hcommB'
  obtain ⟨_, _, had', hvan', _, hc_lead⟩ :=
    stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hB hvan had hX_mem
  have hx₀ : coeffA X.val 0 = 1 := by
    dsimp only [X]
    rw [transformUnitCaseI_val, transformMatrixCaseI, coeffA_shortFormMatrix _ _ _ _ hm]
    simp
  have hw₀ : coeffD X.val 0 = coeffC hnm B (n - r) := by
    dsimp only [X]
    rw [transformUnitCaseI_val, transformMatrixCaseI, coeffD_shortFormMatrix _ _ _ _ hn]
    simp [show 0 < r by omega]
  have hc'_nr : coeffC hnm B' (n - r) = 1 := by
    rw [hc_lead, hx₀, hw₀, mul_one, mul_inv_cancel₀ hc]
  have hBX :
      shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) *
        shortFormMatrix m n (fun i ↦ if i = 0 then 1 else 0)
          (fun i ↦ if i < r then coeffA B (m - r + i) else 0) (fun _ ↦ 0)
          (fun i ↦ if i < r then coeffC hnm B (n - r + i) else 0) =
      shortFormMatrix m n (fun i ↦ if i = 0 then 1 else 0)
        (fun i ↦ if i < r then coeffA B (m - r + i) else 0) (fun _ ↦ 0)
        (fun i ↦ if i < r then coeffC hnm B (n - r + i) else 0) *
      shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B') := by
    rw [← hsfB, ← hsfB']
    have hX_val :
        shortFormMatrix m n (fun i ↦ if i = 0 then 1 else 0)
          (fun i ↦ if i < r then coeffA B (m - r + i) else 0) (fun _ ↦ 0)
          (fun i ↦ if i < r then coeffC hnm B (n - r + i) else 0) = X.val := by
      dsimp only [X]
      rw [transformUnitCaseI_val, transformMatrixCaseI]
    rw [hX_val]
    dsimp only [B']
    calc
      B * X.val = (X.val * X.inv) * (B * X.val) := by rw [X.val_inv, one_mul]
      _ = X.val * (X.inv * B * X.val) := by simp only [mul_assoc]
  rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hBX
  have hc'_gt : ∀ t : ℕ, 1 ≤ t → t < r → coeffC hnm B' (n - r + t) = 0 := by
    intro t ht1 htr
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hk : n - r + t < n := by omega
      have h21 := congrArg (fun M ↦ coeffC hnm M (n - r + t)) hBX
      rw [coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffC_shortFormMatrix hnm _ _ _ _ hk] at h21
      have hlhs :
          polyMul (coeffC hnm B) (fun i ↦ if i = 0 then 1 else 0) (n - r + t) +
            polyMul (coeffD B) (fun _ ↦ (0 : K)) (n - r + t) =
          coeffC hnm B (n - r + t) := by
        have h0 : polyMul (coeffD B) (fun _ ↦ (0 : K)) (n - r + t) = 0 := by simp [polyMul_def]
        rw [h0, add_zero, polyMul_def, Finset.sum_eq_single (n - r + t)]
        · simp
        · intro i hi hne
          have hi_le : i ≤ n - r + t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : n - r + t - i ≠ 0 := by omega
          simp [hsub]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      have hrhs :
          polyMul (fun _ ↦ (0 : K)) (coeffA B') (n - r + t) +
            polyMul (fun i ↦ if i < r then coeffC hnm B (n - r + i) else 0)
              (coeffC hnm B') (n - r + t) =
          coeffC hnm B (n - r + t) + coeffC hnm B (n - r) * coeffC hnm B' (n - r + t) := by
        have h0 : polyMul (fun _ ↦ (0 : K)) (coeffA B') (n - r + t) = 0 := by simp [polyMul_def]
        rw [h0, zero_add, polyMul_def]
        have hsplit :
            ∑ i ∈ Finset.range (n - r + t + 1),
              (if i < r then coeffC hnm B (n - r + i) else 0) * coeffC hnm B' (n - r + t - i) =
            (if 0 < r then coeffC hnm B (n - r + 0) else 0) * coeffC hnm B' (n - r + t - 0) +
              (if t < r then coeffC hnm B (n - r + t) else 0) * coeffC hnm B' (n - r + t - t) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
          congr 1
          rw [Finset.sum_eq_single t]
          · intro u hu hne
            obtain ⟨hu0, hu_mem⟩ := Finset.mem_erase.mp hu
            have hu_le : u ≤ n - r + t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_mem)
            by_cases hut : u < t
            · have hidx : n - r + t - u = n - r + (t - u) := by omega
              rw [hidx, ih (t - u) (by omega) (by omega) (by omega), mul_zero]
            · have hlt_nr : n - r + t - u < n - r := by omega
              rw [(hvan' _ hlt_nr).2, mul_zero]
          · intro hnot
            exfalso
            apply hnot
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [hsplit]
        simp [show 0 < r by omega, htr, hc'_nr]
        ring
      rw [hlhs, hrhs] at h21
      have hmul : coeffC hnm B (n - r) * coeffC hnm B' (n - r + t) = 0 := by
        linear_combination -h21
      exact (mul_eq_zero.mp hmul).resolve_left hc
  have hc'_all : ∀ k < n, coeffC hnm B' k = if k = n - r then 1 else 0 := by
    intro k hk
    by_cases hlt : k < n - r
    · simp only [Nat.ne_of_lt hlt, ↓reduceIte]
      exact (hvan' k hlt).2
    · by_cases heq : k = n - r
      · subst heq; simp [hc'_nr]
      · have hgt : n - r < k := by omega
        obtain ⟨t, rfl⟩ : ∃ t, k = n - r + t := ⟨k - (n - r), by omega⟩
        simp [hc'_gt t (by omega) (by omega), show t ≠ 0 by omega]
  have ha'_all : ∀ k < m,
      coeffA B' k = if k = 0 then 0 else if k < m - r then coeffA B k else 0 := by
    intro k hk
    have h11 := congrArg (fun M ↦ coeffA M k) hBX
    rw [coeffA_shortFormMatrix _ _ _ _ hk, coeffA_shortFormMatrix _ _ _ _ hk] at h11
    have hlhs :
        polyMul (coeffA B) (fun i ↦ if i = 0 then 1 else 0) k +
          polyShift (m - n) (polyMul (coeffB hnm B) (fun _ ↦ (0 : K))) k =
        coeffA B k := by
      have hsh0 : polyShift (m - n) (polyMul (coeffB hnm B) (fun _ ↦ (0 : K))) k = 0 := by
        rw [polyShift_apply]
        split_ifs
        · simp [polyMul_def]
        · rfl
      rw [hsh0, add_zero, polyMul_def, Finset.sum_eq_single k]
      · simp
      · intro i hi hne
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : k - i ≠ 0 := by omega
        simp [hsub]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hrhs_x : polyMul (fun i ↦ if i = 0 then 1 else 0) (coeffA B') k = coeffA B' k := by
      rw [polyMul_def, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        simp [hi0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
    rw [hlhs, hrhs_x] at h11
    by_cases hk0 : k = 0
    · subst hk0; simp [ha'0]
    · by_cases hkmr : k < m - r
      · have hsh0 :
            polyShift (m - n)
              (polyMul (fun i ↦ if i < r then coeffA B (m - r + i) else 0)
                (coeffC hnm B')) k = 0 := by
          rw [polyShift_apply]
          split_ifs with hsk
          · rw [polyMul_def]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hi_le : i ≤ k - (m - n) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hsub_lt : k - (m - n) - i < n - r := by omega
            rw [hc'_all _ (by omega)]
            simp [Nat.ne_of_lt hsub_lt]
          · rfl
        rw [hsh0, add_zero] at h11
        simp [hk0, hkmr, h11]
      · have hsk : m - n ≤ k := by omega
        have hsh_eq :
            polyShift (m - n)
              (polyMul (fun i ↦ if i < r then coeffA B (m - r + i) else 0)
                (coeffC hnm B')) k =
            coeffA B k := by
          rw [polyShift_apply]
          split_ifs
          rw [polyMul_def]
          have hidx_lt : k - (m - n) - (n - r) < r := by omega
          rw [Finset.sum_eq_single (k - (m - n) - (n - r))]
          · have hsub1 : k - (m - n) - (k - (m - n) - (n - r)) = n - r := by omega
            have hadd1 : m - r + (k - (m - n) - (n - r)) = k := by omega
            rw [hsub1, hc'_nr]
            simp [hidx_lt, hadd1]
          · intro i hi hne
            have hi_le : i ≤ k - (m - n) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hsub_ne : k - (m - n) - i ≠ n - r := by omega
            rw [hc'_all _ (by omega)]
            simp [hsub_ne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
        rw [hsh_eq] at h11
        simp only [hk0, hkmr, ↓reduceIte]
        linear_combination -h11
  have hd'_all : ∀ k < n,
      coeffD B' k =
        if k = 0 then 0
        else if k ≤ n - r then coeffA B k
        else coeffD
          (shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B')) k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hd'0]
    · by_cases hknr : k ≤ n - r
      · simp only [hk0, hknr, ↓reduceIte]
        rw [(had' k hknr).2, had k (Nat.one_le_iff_ne_zero.mpr hk0) hknr]
      · simp only [hk0, hknr, ↓reduceIte]
        rw [← hsfB']
  have hb'_all : ∀ k < n,
      coeffB hnm B' k =
        if k < n - r then 0
        else coeffB hnm
          (shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B')) k := by
    intro k hk
    by_cases hknr : k < n - r
    · simp only [hknr, ↓reduceIte]
      exact (hvan' k hknr).1
    · simp only [hknr, ↓reduceIte]
      rw [← hsfB']
  have hcan : B' = canonicalFormB r (coeffA B) (coeffB hnm B') (coeffD B') := by
    rw [hsfB', canonicalFormB]
    exact shortFormMatrix_congr ha'_all hb'_all hc'_all hd'_all
  exact ⟨hcan, ⟨r, hr1, hrn, coeffA B, coeffB hnm B', coeffD B', hcan⟩⟩

/-- **Theorem 3.2, Part II (`main.tex:431-442`).**
When `B ∈ nilpotentCommutator (J_m ⊕ J_n)` has canonical rank `r` (`1 ≤ r ≤ n`) with
`c_{n-r} = 0` and `b_{n-r} ≠ 0`, conjugating `B` by `X = transformUnitCaseII` produces
`X * B * X⁻¹` in the second canonical form `B'_{m,n,r}`. -/
theorem conj_transformUnitCaseII_eq_canonicalFormB' {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hvan : ∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0)
    (had : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i)
    (hc0 : coeffC (Nat.le_of_lt hmn) B (n - r) = 0)
    (hb : coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0) :
    let X := transformUnitCaseII hn hmn hr1 hrn (coeffA B) (coeffB (Nat.le_of_lt hmn) B) hb
    let B' := X.val * B * X.inv
    B' = canonicalFormB' r (coeffA B) (coeffC (Nat.le_of_lt hmn) B') (coeffD B') ∧
      IsCanonicalFormB' B' := by
  intro X B'
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := lt_trans hn hmn
  obtain ⟨hcommB, ha0, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B).mp hB
  have hsfB := (commute_twoJordanBlock_iff hnm B).mp hcommB
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) :=
    transformUnitCaseII_mem_stabilizerSubgroup hn hmn hr1 hrn _ _ hb
  have hXinv_mem : X⁻¹ ∈ stabilizerSubgroup (twoJordanBlock m n K) :=
    Subgroup.inv_mem _ hX_mem
  have hB'_eq : B' = (X⁻¹).inv * B * (X⁻¹).val := rfl
  have hB' : B' ∈ nilpotentCommutator (twoJordanBlock m n K) := by
    rw [hB'_eq]
    exact conj_mem_nilpotentCommutator hB hXinv_mem
  obtain ⟨hcommB', ha'0, hd'0⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn B').mp hB'
  have hsfB' := (commute_twoJordanBlock_iff hnm B').mp hcommB'
  obtain ⟨hxinv₀, hwinv₀, had', hvan', hb_lead, hc_lead⟩ :=
    stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hB hvan had hXinv_mem
  rw [← hB'_eq] at had' hvan' hb_lead hc_lead
  have hx₀ : coeffA X.val 0 = 1 := by
    dsimp only [X]
    rw [transformUnitCaseII_val, transformMatrixCaseII, coeffA_shortFormMatrix _ _ _ _ hm]
    simp
  have hw₀ : coeffD X.val 0 = coeffB hnm B (n - r) := by
    dsimp only [X]
    rw [transformUnitCaseII_val, transformMatrixCaseII, coeffD_shortFormMatrix _ _ _ _ hn]
    simp [show 0 < r by omega]
  have hX_id : X.val * X.inv = 1 := X.val_inv
  have hxinv_val : coeffA (X⁻¹).val 0 = 1 := by
    have hsfX :=
      (commute_twoJordanBlock_iff hnm X.val).mp (commute_of_mem_stabilizerSubgroup hX_mem)
    have hsfXi := (commute_twoJordanBlock_iff hnm (X⁻¹).val).mp
      (commute_of_mem_stabilizerSubgroup hXinv_mem)
    have hprod := hX_id
    change X.val * (X⁻¹).val = 1 at hprod
    rw [hsfX, hsfXi, shortFormMatrix_mul hnm] at hprod
    have h0 := congrArg (fun M ↦ coeffA M 0) hprod
    rw [coeffA_shortFormMatrix _ _ _ _ hm] at h0
    have h1 : coeffA (1 : Matrix (Fin (m + n)) (Fin (m + n)) K) 0 = 1 := by
      simp [coeffA_def]
      omega
    rw [h1] at h0
    have hsh0 : polyShift (m - n) (polyMul (coeffB hnm X.val) (coeffC hnm (X⁻¹).val)) 0 = 0 := by
      rw [polyShift_apply]
      split_ifs with hsk
      · omega
      · rfl
    rw [hsh0, add_zero, polyMul_def, Finset.sum_range_one, Nat.sub_zero, hx₀, one_mul] at h0
    exact h0
  have hwinv_val : coeffD (X⁻¹).val 0 = (coeffB hnm B (n - r))⁻¹ := by
    have hsfX :=
      (commute_twoJordanBlock_iff hnm X.val).mp (commute_of_mem_stabilizerSubgroup hX_mem)
    have hsfXi := (commute_twoJordanBlock_iff hnm (X⁻¹).val).mp
      (commute_of_mem_stabilizerSubgroup hXinv_mem)
    have hprod := hX_id
    change X.val * (X⁻¹).val = 1 at hprod
    rw [hsfX, hsfXi, shortFormMatrix_mul hnm] at hprod
    have h0 := congrArg (fun M ↦ coeffD M 0) hprod
    rw [coeffD_shortFormMatrix _ _ _ _ hn] at h0
    have h1 : coeffD (1 : Matrix (Fin (m + n)) (Fin (m + n)) K) 0 = 1 := by
      simp [coeffD_def]
      omega
    rw [h1] at h0
    have hsh0 : polyShift (m - n) (polyMul (coeffC hnm X.val) (coeffB hnm (X⁻¹).val)) 0 = 0 := by
      rw [polyShift_apply]
      split_ifs with hsk
      · omega
      · rfl
    rw [hsh0, zero_add, polyMul_def, Finset.sum_range_one, Nat.sub_zero, hw₀] at h0
    calc
      coeffD (X⁻¹).val 0 =
          (coeffB hnm B (n - r))⁻¹ * (coeffB hnm B (n - r) * coeffD (X⁻¹).val 0) := by
        rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      _ = (coeffB hnm B (n - r))⁻¹ * 1 := by rw [h0]
      _ = (coeffB hnm B (n - r))⁻¹ := mul_one _
  have hb'_nr : coeffB hnm B' (n - r) = 1 := by
    rw [hb_lead, hxinv_val, hwinv_val, inv_one, mul_one, mul_inv_cancel₀ hb]
  have hc'_nr : coeffC hnm B' (n - r) = 0 := by
    rw [hc_lead, hc0, zero_mul, zero_mul]
  have hXB :
      shortFormMatrix m n (fun i ↦ if i = 0 then 1 else 0) (fun _ ↦ 0)
        (fun i ↦ if i < r then coeffA B (m - r + i) else 0)
        (fun i ↦ if i < r then coeffB hnm B (n - r + i) else 0) *
      shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) =
      shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B') *
      shortFormMatrix m n (fun i ↦ if i = 0 then 1 else 0) (fun _ ↦ 0)
        (fun i ↦ if i < r then coeffA B (m - r + i) else 0)
        (fun i ↦ if i < r then coeffB hnm B (n - r + i) else 0) := by
    rw [← hsfB, ← hsfB']
    have hX_val :
        shortFormMatrix m n (fun i ↦ if i = 0 then 1 else 0) (fun _ ↦ 0)
          (fun i ↦ if i < r then coeffA B (m - r + i) else 0)
          (fun i ↦ if i < r then coeffB hnm B (n - r + i) else 0) = X.val := by
      dsimp only [X]
      rw [transformUnitCaseII_val, transformMatrixCaseII]
    rw [hX_val]
    dsimp only [B']
    calc
      X.val * B = (X.val * B) * (X.inv * X.val) := by rw [X.inv_val, mul_one]
      _ = (X.val * B * X.inv) * X.val := by simp only [mul_assoc]
  rw [shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hXB
  have hb'_gt : ∀ t : ℕ, 1 ≤ t → t < r → coeffB hnm B' (n - r + t) = 0 := by
    intro t ht1 htr
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hk : n - r + t < n := by omega
      have h12 := congrArg (fun M ↦ coeffB hnm M (n - r + t)) hXB
      rw [coeffB_shortFormMatrix hnm _ _ _ _ hk, coeffB_shortFormMatrix hnm _ _ _ _ hk] at h12
      have hlhs :
          polyMul (fun i ↦ if i = 0 then 1 else 0) (coeffB hnm B) (n - r + t) +
            polyMul (fun _ ↦ (0 : K)) (coeffD B) (n - r + t) =
          coeffB hnm B (n - r + t) := by
        have h0 : polyMul (fun _ ↦ (0 : K)) (coeffD B) (n - r + t) = 0 := by simp [polyMul_def]
        rw [h0, add_zero, polyMul_def, Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0
          simp [hi0]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      have hrhs :
          polyMul (coeffA B') (fun _ ↦ (0 : K)) (n - r + t) +
            polyMul (coeffB hnm B')
              (fun i ↦ if i < r then coeffB hnm B (n - r + i) else 0) (n - r + t) =
          coeffB hnm B (n - r + t) + coeffB hnm B' (n - r + t) * coeffB hnm B (n - r) := by
        have h0 : polyMul (coeffA B') (fun _ ↦ (0 : K)) (n - r + t) = 0 := by simp [polyMul_def]
        rw [h0, zero_add, polyMul_def]
        have hsplit :
            ∑ i ∈ Finset.range (n - r + t + 1),
              coeffB hnm B' i *
                (if n - r + t - i < r then coeffB hnm B (n - r + (n - r + t - i)) else 0) =
            coeffB hnm B' (n - r) * (if t < r then coeffB hnm B (n - r + t) else 0) +
              coeffB hnm B' (n - r + t) * (if 0 < r then coeffB hnm B (n - r + 0) else 0) := by
          rw [← Finset.add_sum_erase _ _
            (Finset.mem_range.mpr (by omega : n - r < n - r + t + 1))]
          have hsub_nr : n - r + t - (n - r) = t := by omega
          rw [hsub_nr]
          congr 1
          rw [Finset.sum_eq_single (n - r + t)]
          · simp
          · intro u hu hne
            obtain ⟨hunr, hu_mem⟩ := Finset.mem_erase.mp hu
            have hu_le : u ≤ n - r + t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_mem)
            by_cases hunr_lt : u < n - r
            · rw [(hvan' u hunr_lt).1, zero_mul]
            · have hidx : u = n - r + (u - (n - r)) := by omega
              rw [hidx, ih (u - (n - r)) (by omega) (by omega) (by omega), zero_mul]
          · intro hnot
            exfalso
            apply hnot
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
        rw [hsplit]
        simp [show 0 < r by omega, htr, hb'_nr]
      rw [hlhs, hrhs] at h12
      have hmul : coeffB hnm B' (n - r + t) * coeffB hnm B (n - r) = 0 := by
        linear_combination -h12
      exact (mul_eq_zero.mp hmul).resolve_right hb
  have hb'_all : ∀ k < n, coeffB hnm B' k = if k = n - r then 1 else 0 := by
    intro k hk
    by_cases hlt : k < n - r
    · simp only [Nat.ne_of_lt hlt, ↓reduceIte]
      exact (hvan' k hlt).1
    · by_cases heq : k = n - r
      · subst heq; simp [hb'_nr]
      · obtain ⟨t, rfl⟩ : ∃ t, k = n - r + t := ⟨k - (n - r), by omega⟩
        simp [hb'_gt t (by omega) (by omega), show t ≠ 0 by omega]
  have ha'_all : ∀ k < m,
      coeffA B' k = if k = 0 then 0 else if k < m - r then coeffA B k else 0 := by
    intro k hk
    have h11 := congrArg (fun M ↦ coeffA M k) hXB
    rw [coeffA_shortFormMatrix _ _ _ _ hk, coeffA_shortFormMatrix _ _ _ _ hk] at h11
    have hlhs :
        polyMul (fun i ↦ if i = 0 then 1 else 0) (coeffA B) k +
          polyShift (m - n) (polyMul (fun _ ↦ (0 : K)) (coeffC hnm B)) k =
        coeffA B k := by
      have hsh0 : polyShift (m - n) (polyMul (fun _ ↦ (0 : K)) (coeffC hnm B)) k = 0 := by
        rw [polyShift_apply]
        split_ifs
        · simp [polyMul_def]
        · rfl
      rw [hsh0, add_zero, polyMul_def, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        simp [hi0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
    have hrhs_x : polyMul (coeffA B') (fun i ↦ if i = 0 then 1 else 0) k = coeffA B' k := by
      rw [polyMul_def, Finset.sum_eq_single k]
      · simp
      · intro i hi hne
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : k - i ≠ 0 := by omega
        simp [hsub]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    rw [hlhs, hrhs_x] at h11
    by_cases hk0 : k = 0
    · subst hk0; simp [ha'0]
    · by_cases hkmr : k < m - r
      · have hsh0 :
            polyShift (m - n)
              (polyMul (coeffB hnm B')
                (fun i ↦ if i < r then coeffA B (m - r + i) else 0)) k = 0 := by
          rw [polyShift_apply]
          split_ifs with hsk
          · rw [polyMul_def]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hi_lt : i < n - r := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
            rw [hb'_all i (by omega)]
            simp [Nat.ne_of_lt hi_lt]
          · rfl
        rw [hsh0, add_zero] at h11
        simp [hk0, hkmr, h11]
      · have hsk : m - n ≤ k := by omega
        have hsh_eq :
            polyShift (m - n)
              (polyMul (coeffB hnm B')
                (fun i ↦ if i < r then coeffA B (m - r + i) else 0)) k =
            coeffA B k := by
          rw [polyShift_apply]
          split_ifs
          rw [polyMul_def]
          have hnr_lt : n - r < k - (m - n) + 1 := by omega
          rw [Finset.sum_eq_single (n - r)]
          · have hsub_lt : k - (m - n) - (n - r) < r := by omega
            have hadd1 : m - r + (k - (m - n) - (n - r)) = k := by omega
            rw [hb'_nr]
            simp [hsub_lt, hadd1]
          · intro i hi hne
            have hi_le : i ≤ k - (m - n) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [hb'_all i (by omega)]
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr hnr_lt))
        rw [hsh_eq] at h11
        simp only [hk0, hkmr, ↓reduceIte]
        linear_combination -h11
  have hc'_all : ∀ k < n,
      coeffC hnm B' k =
        if k ≤ n - r then 0
        else coeffC hnm
          (shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B')) k := by
    intro k hk
    by_cases hknr : k ≤ n - r
    · simp only [hknr, ↓reduceIte]
      by_cases heq : k = n - r
      · subst heq; exact hc'_nr
      · exact (hvan' k (by omega)).2
    · simp only [hknr, ↓reduceIte]
      rw [← hsfB']
  have hd'_all : ∀ k < n,
      coeffD B' k =
        if k = 0 then 0
        else if k ≤ n - r then coeffA B k
        else coeffD
          (shortFormMatrix m n (coeffA B') (coeffB hnm B') (coeffC hnm B') (coeffD B')) k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hd'0]
    · by_cases hknr : k ≤ n - r
      · simp only [hk0, hknr, ↓reduceIte]
        rw [(had' k hknr).2, had k (Nat.one_le_iff_ne_zero.mpr hk0) hknr]
      · simp only [hk0, hknr, ↓reduceIte]
        rw [← hsfB']
  have hcan : B' = canonicalFormB' r (coeffA B) (coeffC hnm B') (coeffD B') := by
    rw [hsfB', canonicalFormB']
    exact shortFormMatrix_congr ha'_all hb'_all hc'_all hd'_all
  exact ⟨hcan, ⟨r, hr1, hrn, coeffA B, coeffC hnm B', coeffD B', hcan⟩⟩

/-- **Combined Theorem 3.2 (`main.tex:402-469`, Hua, `arXiv:2305.00176v1`).**
For any indecomposable commuting nilpotent pair `(J_m ⊕ J_n, B)` (`0 < n < m`) of canonical rank
`r`, there exists an explicit invertible stabilizer element `X ∈ stabilizerSubgroup (J_m ⊕ J_n)`
(namely `transformUnitCaseI` when `c_{n-r} ≠ 0` and `(transformUnitCaseII)⁻¹` when `c_{n-r} = 0`)
such that `(J_m ⊕ J_n, X⁻¹ * B * X)` is a canonical form pair. -/
theorem exists_stabilizer_conj_canonicalForm {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hind : IsIndecomposablePair (twoJordanBlock m n K) B) :
    ∃ X ∈ stabilizerSubgroup (twoJordanBlock m n K),
      IsCanonicalFormPair (twoJordanBlock m n K) (X.inv * B * X.val) := by
  obtain ⟨hr1, hrn, hne, hvan, had⟩ :=
    canonicalRank_spec_of_isIndecomposablePair hn hmn hB hind
  set r := canonicalRank hmn B
  by_cases hc : coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0
  · refine ⟨transformUnitCaseI hn hmn hr1 hrn (coeffA B) (coeffC (Nat.le_of_lt hmn) B) hc,
      transformUnitCaseI_mem_stabilizerSubgroup hn hmn hr1 hrn _ _ hc, rfl, Or.inl ?_⟩
    exact (conj_transformUnitCaseI_eq_canonicalFormB hn hmn hr1 hrn hB hvan had hc).2
  · have hc0 : coeffC (Nat.le_of_lt hmn) B (n - r) = 0 := not_not.mp hc
    have hb : coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0 := hne.resolve_right hc
    let U := transformUnitCaseII hn hmn hr1 hrn (coeffA B) (coeffB (Nat.le_of_lt hmn) B) hb
    refine ⟨U⁻¹, Subgroup.inv_mem _
      (transformUnitCaseII_mem_stabilizerSubgroup hn hmn hr1 hrn _ _ hb), rfl, Or.inr ?_⟩
    exact (conj_transformUnitCaseII_eq_canonicalFormB' hn hmn hr1 hrn hB hvan had hc0 hb).2

end Theorem3_2

/-! ### 4. Theorem 3.1 (Existence): Reduction of arbitrary indecomposable pairs `(A, B)` -/

section Theorem3_1_Existence

/-- **Theorem 3.1, Existence (`main.tex:309-343`, Hua, `arXiv:2305.00176v1`).**
Let `0 < n < m` and let `(A, B)` be an indecomposable pair of commuting nilpotent matrices of
order `(m + n) × (m + n)` over a field `K` such that `A` is similar to `J_m ⊕ J_n`. Then `(A, B)`
is simultaneously similar to a canonical pair `(J_m ⊕ J_n, B_{m,n,r})` or
`(J_m ⊕ J_n, B'_{m,n,r})` for some `1 ≤ r ≤ n`. -/
theorem exists_similar_canonicalFormPair {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {A B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hpair : IsCommutingNilpotentPair A B)
    (hind : IsIndecomposablePair A B)
    (hA : A.IsSimilar (twoJordanBlock m n K)) :
    ∃ C : Matrix (Fin (m + n)) (Fin (m + n)) K,
      IsCanonicalFormPair (twoJordanBlock m n K) C ∧
      AreSimilarPairs A B (twoJordanBlock m n K) C := by
  obtain ⟨P, hPA⟩ := isSimilar_iff.mp hA
  let Q : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ := P⁻¹
  have hQA : Q.inv * A * Q.val = twoJordanBlock m n K := hPA
  let B₀ : Matrix (Fin (m + n)) (Fin (m + n)) K := Q.inv * B * Q.val
  have hsim₀ : AreSimilarPairs A B (twoJordanBlock m n K) B₀ := ⟨Q, hQA, rfl⟩
  have hpair₀ : IsCommutingNilpotentPair (twoJordanBlock m n K) B₀ :=
    (hsim₀.isCommutingNilpotentPair_iff).mp hpair
  have hind₀ : IsIndecomposablePair (twoJordanBlock m n K) B₀ :=
    (hsim₀.isIndecomposablePair_iff).mp hind
  have hB₀ : B₀ ∈ nilpotentCommutator (twoJordanBlock m n K) :=
    ((isCommutingNilpotentPair_iff_mem_nilpotentCommutator
      (twoJordanBlock_pow_eq_zero (Nat.le_add_right m n) (Nat.le_add_left n m))).mp hpair₀)
  obtain ⟨X, hX_mem, hcan⟩ := exists_stabilizer_conj_canonicalForm hn hmn hB₀ hind₀
  refine ⟨X.inv * B₀ * X.val, hcan, hsim₀.trans ⟨X, hX_mem, rfl⟩⟩

end Theorem3_1_Existence

end Papers.arxiv_2305_00176
