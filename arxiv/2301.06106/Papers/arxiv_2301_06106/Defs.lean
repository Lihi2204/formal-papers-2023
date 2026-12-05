module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Definitions and Elementary Matrix API for Torsion-Nilpotent Decompositions

Core definitions and reusable `mulVec` / invertibility / conjugacy API for `arXiv:2301.06106`,
working over arbitrary rings and fields on canonical `Mathlib` and `PaperLib` carriers
(`IsOfFinOrder`, `Matrix.companion`, `Matrix.IsSimilar`).

## Main declarations

* `Papers.arxiv_2301_06106.IsTorsionNilpotentDecomp`: predicate stating `A = T + N` with
  `IsOfFinOrder T` and `N ^ k = 0`, with similarity and ring-homomorphism invariance.
* `Papers.arxiv_2301_06106.elemAdd`, `elemSwap`, `elemScale`, `signDiag`: elementary
  matrices $P_{i,j}(t)$, $P_{i,j}$, $Q_i(s)$, and $Q_{a,b} = \prod_{r=a}^b Q_r(-1)$, with
  explicit `mulVec` and unit/inverse APIs.
* `Papers.arxiv_2301_06106.eOne`: 1-based elementary matrix unit $e_{a,b}$ guarded on
  `1 ≤ a ≤ n ∧ 1 ≤ b ≤ n`.
* `Papers.arxiv_2301_06106.singleJordanAndZeros`: nilpotent matrix $A_{n,s}$ consisting of one
  lower Jordan block of size $n - s$ and $s$ Jordan blocks of size $1$.
* `Papers.arxiv_2301_06106.matN`, `matN'`, `matT`, `matT'`: the square-zero families
  $N_{s,r}, N'_{s,r}$ and perturbed matrices $T_{s,r}, T'_{s,r}$ from Definition `\label{nilp}`,
  together with companion/zero evaluations.

## Source correspondence

* Section 1 (`main.tex:85`): torsion characterization via `IsOfFinOrder`.
* Section 3 (`main.tex:308-330`): `singleJordanAndZeros`, `matN`, `matN'`,
  `matT`, `matT'`, `elemAdd`, `elemSwap`, `elemScale`, `signDiag` (reading $Q_{i,j}$ as the
  product $\prod_{r=i}^j Q_r(-1)$ as required by `main.tex:315,361`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open PaperLib Polynomial
open scoped Matrix

section TorsionHelpers

/-- A matrix `A` decomposes as `T + N` with `T` torsion (`IsOfFinOrder T`) and `N ^ k = 0`. -/
@[expose]
def IsTorsionNilpotentDecomp {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) (k : ℕ) : Prop :=
  ∃ T N : Matrix n n R, IsOfFinOrder T ∧ N ^ k = 0 ∧ A = T + N

/-- Definitional expansion of `IsTorsionNilpotentDecomp`. -/
theorem isTorsionNilpotentDecomp_def {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) (k : ℕ) :
    IsTorsionNilpotentDecomp A k =
      (∃ T N : Matrix n n R, IsOfFinOrder T ∧ N ^ k = 0 ∧ A = T + N) :=
  rfl

/-- Characterization of `IsTorsionNilpotentDecomp`. -/
@[simp]
theorem isTorsionNilpotentDecomp_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {A : Matrix n n R} {k : ℕ} :
    IsTorsionNilpotentDecomp A k ↔
      ∃ T N : Matrix n n R, IsOfFinOrder T ∧ N ^ k = 0 ∧ A = T + N :=
  Iff.rfl

/-- Every torsion matrix (`IsOfFinOrder T`) is invertible and satisfies `T ^ (s + 1) = T` for
some `s ≥ 1`. -/
theorem isUnit_and_pow_succ_of_isOfFinOrder {M : Type*} [Monoid M] {T : M}
    (hT : IsOfFinOrder T) : IsUnit T ∧ ∃ s : ℕ, 0 < s ∧ T ^ (s + 1) = T := by
  refine ⟨hT.isUnit, ?_⟩
  obtain ⟨s, hs, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
  exact ⟨s, hs, by rw [pow_succ, hpow, one_mul]⟩

private theorem units_conj_pow {R : Type*} [Ring R] (P : Rˣ) (A : R) (m : ℕ) :
    (P.inv * A * P.val) ^ m = P.inv * A ^ m * P.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (P.inv * A * P.val) ^ (m + 1)
          = (P.inv * A * P.val) ^ m * (P.inv * A * P.val) := pow_succ _ m
      _ = (P.inv * A ^ m * P.val) * (P.inv * A * P.val) := by rw [ih]
      _ = P.inv * A ^ m * (P.val * P.inv) * A * P.val := by simp only [mul_assoc]
      _ = P.inv * (A ^ m * A) * P.val := by rw [P.val_inv, mul_one]; simp only [mul_assoc]
      _ = P.inv * A ^ (m + 1) * P.val := by rw [← pow_succ]

/-- Similarity (`Matrix.IsSimilar`) preserves `IsTorsionNilpotentDecomp`. -/
theorem isTorsionNilpotentDecomp_of_isSimilar {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {A B : Matrix n n R} (hAB : Matrix.IsSimilar A B) {k : ℕ}
    (hB : IsTorsionNilpotentDecomp B k) : IsTorsionNilpotentDecomp A k := by
  obtain ⟨P, hP⟩ := hAB
  obtain ⟨T, N, hT, hN, rfl⟩ := hB
  refine ⟨P.inv * T * P.val, P.inv * N * P.val, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs, ?_⟩
    rw [units_conj_pow P T s, hpow]
    simp
  · rw [units_conj_pow P N k, hN]
    simp
  · calc
      A = P.inv * (P.val * A * P.inv) * P.val := by simp [mul_assoc]
      _ = P.inv * (T + N) * P.val := by rw [hP]
      _ = P.inv * T * P.val + P.inv * N * P.val := by simp [mul_add, add_mul]

/-- Similarity preserves `IsTorsionNilpotentDecomp` in both directions. -/
theorem isTorsionNilpotentDecomp_iff_of_isSimilar {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {A B : Matrix n n R} (hAB : Matrix.IsSimilar A B) (k : ℕ) :
    IsTorsionNilpotentDecomp A k ↔ IsTorsionNilpotentDecomp B k :=
  ⟨fun hA ↦ isTorsionNilpotentDecomp_of_isSimilar hAB.symm hA,
   fun hB ↦ isTorsionNilpotentDecomp_of_isSimilar hAB hB⟩

/-- Any ring homomorphism preserves `IsTorsionNilpotentDecomp`. -/
theorem isTorsionNilpotentDecomp_map {n R S : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [Ring S] (φ : R →+* S) {A : Matrix n n R} {k : ℕ}
    (hA : IsTorsionNilpotentDecomp A k) : IsTorsionNilpotentDecomp (A.map φ) k := by
  obtain ⟨T, N, hT, hN, rfl⟩ := hA
  refine ⟨T.map φ, N.map φ, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs, ?_⟩
    rw [← Matrix.map_pow, hpow, Matrix.map_one] <;> simp
  · rw [← Matrix.map_pow, hN, Matrix.map_zero]; simp
  · rw [Matrix.map_add]; simp

end TorsionHelpers

section MatrixEquivHelpers

variable {n : ℕ} {R : Type*} [Ring R]

/-- Two square matrices agree iff they agree on all standard basis vectors `Pi.single j 1`. -/
theorem matrix_eq_iff_mulVec_single {A B : Matrix (Fin n) (Fin n) R} :
    A = B ↔ ∀ j : Fin n, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 := by
  refine ⟨fun h j ↦ by rw [h], fun h ↦ ?_⟩
  ext i j
  have hi := congrFun (h j) i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single j] at hi
  · simpa using hi
  · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- 1-based elementary matrix unit $e_{a,b} \in M_n(R)$, returning `0` if indices fall out of
`1 ≤ a ≤ n ∧ 1 ≤ b ≤ n`. -/
@[expose]
def eOne (n : ℕ) (a b : ℕ) : Matrix (Fin n) (Fin n) R :=
  if h : 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n then
    Matrix.single ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ 1
  else 0

/-- Definitional expansion of `eOne`. -/
theorem eOne_def (n a b : ℕ) :
    eOne (R := R) n a b =
      if h : 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n then
        Matrix.single ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ 1
      else 0 :=
  rfl

/-- Entrywise evaluation of `eOne`. -/
@[simp]
theorem eOne_apply (n a b : ℕ) (i j : Fin n) :
    eOne (R := R) n a b i j = if i.1 + 1 = a ∧ j.1 + 1 = b then 1 else 0 := by
  rw [eOne_def]
  by_cases h : 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n
  · rw [dite_eq_left h, Matrix.single_apply]
    by_cases hij : i.1 + 1 = a ∧ j.1 + 1 = b
    · rw [ite_eq_left hij, ite_eq_left]
      exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    · rw [ite_eq_right hij, ite_eq_right]
      intro hp
      apply hij
      exact ⟨by have := congrArg Fin.val hp.1; dsimp at this; omega,
        by have := congrArg Fin.val hp.2; dsimp at this; omega⟩
  · rw [dite_eq_right h, Matrix.zero_apply, ite_eq_right]
    intro hij
    apply h
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Left multiplication of `Pi.single j 1` by `eOne n a b`. -/
@[simp high]
theorem eOne_mulVec_single (n a b : ℕ) (j : Fin n) :
    eOne (R := R) n a b *ᵥ Pi.single j 1 =
      if h : 1 ≤ a ∧ a ≤ n ∧ j.1 + 1 = b then Pi.single ⟨a - 1, by omega⟩ 1 else 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one, eOne_apply]
    by_cases h : 1 ≤ a ∧ a ≤ n ∧ j.1 + 1 = b
    · rw [dite_eq_left h, Pi.single_apply]
      by_cases hi : i.1 + 1 = a
      · rw [ite_eq_left ⟨hi, h.2.2⟩, ite_eq_left (Fin.ext (by dsimp; omega))]
      · rw [ite_eq_right (fun hp ↦ hi hp.1), ite_eq_right]
        intro hp
        apply hi
        have := congrArg Fin.val hp
        dsimp at this
        omega
    · rw [dite_eq_right h, Pi.zero_apply, ite_eq_right]
      intro hp
      exact h ⟨by omega, by omega, hp.2⟩
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `eOne n a b` vanishes when `a = 0`, `n < a`, `b = 0`, or `n < b`. -/
theorem eOne_eq_zero_of_not_mem (n a b : ℕ) (h : ¬ (1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n)) :
    eOne (R := R) n a b = 0 := by
  rw [eOne_def, dite_eq_right h]

/-- Multiplication rule for 1-based elementary matrix units `eOne`. -/
@[simp]
theorem eOne_mul_eOne (n a b c d : ℕ) :
    eOne (R := R) n a b * eOne n c d =
      if 1 ≤ b ∧ b ≤ n ∧ b = c then eOne n a d else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hbc : 1 ≤ b ∧ b ≤ n ∧ b = c
  · rw [ite_eq_left hbc, eOne_apply]
    have hb : b - 1 < n := by omega
    have hbc1 : 1 ≤ c := by omega
    rw [Finset.sum_eq_single ⟨b - 1, hb⟩]
    · simp only [eOne_apply]
      by_cases hi : i.1 + 1 = a <;> by_cases hj : j.1 + 1 = d <;>
        simp [hi, hj, hbc.2.2, show c - 1 + 1 = c by omega]
    · intro k _ hk
      simp only [eOne_apply]
      by_cases hk1 : i.1 + 1 = a ∧ k.1 + 1 = b
      · exfalso; apply hk; exact Fin.ext (by dsimp; omega)
      · rw [ite_eq_right hk1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hbc, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [eOne_apply]
    by_cases hk1 : i.1 + 1 = a ∧ k.1 + 1 = b
    · have hk2 : ¬ (k.1 + 1 = c ∧ j.1 + 1 = d) := fun h ↦
        hbc ⟨by omega, by omega, by omega⟩
      rw [ite_eq_right hk2, mul_zero]
    · rw [ite_eq_right hk1, zero_mul]

end MatrixEquivHelpers

section ElementaryMatrices

variable {n : ℕ} {R : Type*} [Ring R]

/-- Elementary row-addition matrix $P_{i,j}(t) = I + t e_{i,j}$. -/
@[expose]
def elemAdd (i j : Fin n) (t : R) : Matrix (Fin n) (Fin n) R :=
  1 + t • Matrix.single i j 1

/-- Definitional expansion of `elemAdd`. -/
theorem elemAdd_def (i j : Fin n) (t : R) :
    elemAdd i j t = 1 + t • Matrix.single i j 1 :=
  rfl

/-- Entrywise evaluation of `elemAdd`. -/
@[simp]
theorem elemAdd_apply (i j a b : Fin n) (t : R) :
    elemAdd i j t a b = (if a = b then 1 else 0) + (if a = i ∧ b = j then t else 0) := by
  rw [elemAdd_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hai : a = i <;> by_cases hbj : b = j <;> simp_all [eq_comm]

/-- Elementary row-swap matrix $P_{i,j} = I + e_{i,j} + e_{j,i} - e_{i,i} - e_{j,j}$. -/
@[expose]
def elemSwap (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single i j 1 + Matrix.single j i 1 - Matrix.single i i 1 - Matrix.single j j 1

/-- Definitional expansion of `elemSwap`. -/
theorem elemSwap_def (i j : Fin n) :
    elemSwap (n := n) (R := R) i j =
      1 + Matrix.single i j 1 + Matrix.single j i 1 -
        Matrix.single i i 1 - Matrix.single j j 1 :=
  rfl

/-- Entrywise evaluation of `elemSwap`. -/
@[simp]
theorem elemSwap_apply (i j a b : Fin n) :
    elemSwap (n := n) (R := R) i j a b = if a = Equiv.swap i j b then 1 else 0 := by
  rw [elemSwap_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h1 : a = b <;> by_cases h2 : i = a <;> by_cases h3 : j = b <;>
    by_cases h4 : j = a <;> by_cases h5 : i = b <;>
    simp [Equiv.swap_apply_def, h1, h2, h3, h4, h5, eq_comm]

/-- Elementary row-scaling matrix $Q_i(s) = I + (s - 1) e_{i,i}$. -/
@[expose]
def elemScale (i : Fin n) (s : R) : Matrix (Fin n) (Fin n) R :=
  1 + (s - 1) • Matrix.single i i 1

/-- Definitional expansion of `elemScale`. -/
theorem elemScale_def (i : Fin n) (s : R) :
    elemScale i s = 1 + (s - 1) • Matrix.single i i 1 :=
  rfl

/-- Entrywise evaluation of `elemScale`. -/
@[simp]
theorem elemScale_apply (i a b : Fin n) (s : R) :
    elemScale i s a b = if a = b then (if a = i then s else 1) else 0 := by
  rw [elemScale_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hab : a = b <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
    simp [hab, hia, hib, eq_comm]

/-- Sign-flip diagonal matrix $Q_{a,b} = \prod_{r=a}^b Q_r(-1)$ (in 1-based indices). -/
@[expose]
def signDiag (a b : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ if a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b then (-1 : R) else 1

/-- Definitional expansion of `signDiag`. -/
theorem signDiag_def (a b : ℕ) :
    signDiag (n := n) (R := R) a b =
      Matrix.diagonal fun i : Fin n ↦ if a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b then (-1 : R) else 1 :=
  rfl

/-- Entrywise evaluation of `signDiag`. -/
@[simp]
theorem signDiag_apply (a b : ℕ) (i j : Fin n) :
    signDiag (n := n) (R := R) a b i j =
      if i = j then (if a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b then (-1 : R) else 1) else 0 := by
  by_cases hij : i = j <;> simp [signDiag_def, hij]

/-- Action of `elemAdd i j t` on a standard basis vector `Pi.single k 1`. -/
@[simp high]
theorem elemAdd_mulVec_single (i j k : Fin n) (t : R) :
    elemAdd i j t *ᵥ Pi.single k 1 =
      Pi.single k 1 + (if k = j then Pi.single i t else 0) := by
  ext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one, elemAdd_apply, Pi.add_apply]
    by_cases hak : a = k <;> by_cases hai : a = i <;> by_cases hkj : k = j <;>
      simp [hak, hai, hkj, Pi.single_apply, eq_comm]
  · intro m _ hmk
    rw [Pi.single_eq_of_ne hmk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Action of `elemSwap i j` on a standard basis vector `Pi.single k 1`. -/
@[simp high]
theorem elemSwap_mulVec_single (i j k : Fin n) :
    (elemSwap i j : Matrix (Fin n) (Fin n) R) *ᵥ Pi.single k 1 =
      Pi.single (Equiv.swap i j k) 1 := by
  ext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one, elemSwap_apply, Pi.single_apply]
  · intro m _ hmk
    rw [Pi.single_eq_of_ne hmk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Action of `elemScale i s` on a standard basis vector `Pi.single k 1`. -/
@[simp high]
theorem elemScale_mulVec_single (i k : Fin n) (s : R) :
    elemScale i s *ᵥ Pi.single k 1 =
      if k = i then Pi.single k s else Pi.single k 1 := by
  ext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one, elemScale_apply]
    by_cases hki : k = i
    · subst hki; by_cases hak : a = k <;> simp [hak]
    · by_cases hak : a = k <;> simp [hki, hak]
  · intro m _ hmk
    rw [Pi.single_eq_of_ne hmk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Action of `signDiag a b` on a standard basis vector `Pi.single k 1`. -/
@[simp high]
theorem signDiag_mulVec_single (a b : ℕ) (k : Fin n) :
    (signDiag a b : Matrix (Fin n) (Fin n) R) *ᵥ Pi.single k 1 =
      if a ≤ k.1 + 1 ∧ k.1 + 1 ≤ b then -Pi.single k 1 else Pi.single k 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, mul_one, signDiag_apply]
    by_cases hik : i = k
    · subst hik
      by_cases hk : a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b
      · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left rfl, Pi.neg_apply, Pi.single_eq_same]
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left rfl, Pi.single_eq_same]
    · rw [ite_eq_right hik]
      by_cases hk : a ≤ k.1 + 1 ∧ k.1 + 1 ≤ b
      · rw [ite_eq_left hk, Pi.neg_apply, Pi.single_eq_of_ne hik, neg_zero]
      · rw [ite_eq_right hk, Pi.single_eq_of_ne hik]
  · intro m _ hmk
    rw [Pi.single_eq_of_ne hmk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- When `i ≠ j`, `elemAdd i j t * elemAdd i j (-t) = 1`. -/
theorem elemAdd_mul_neg {i j : Fin n} (hij : i ≠ j) (t : R) :
    elemAdd i j t * elemAdd i j (-t) = 1 := by
  have hsq : (t • Matrix.single i j (1 : R)) * ((-t) • Matrix.single i j (1 : R)) = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases hak : i = a ∧ j = k
    · have hkb : ¬ (i = k ∧ j = b) := fun h ↦ hij (h.1.trans hak.2.symm)
      rw [ite_eq_right hkb, mul_zero, mul_zero]
    · rw [ite_eq_right hak, mul_zero, zero_mul]
  calc
    elemAdd i j t * elemAdd i j (-t)
        = (1 + t • Matrix.single i j 1) * (1 + (-t) • Matrix.single i j 1) := rfl
    _ = 1 * (1 + (-t) • Matrix.single i j 1) +
          (t • Matrix.single i j 1) * (1 + (-t) • Matrix.single i j 1) := add_mul _ _ _
    _ = (1 + (-t) • Matrix.single i j 1) +
          (t • Matrix.single i j 1 + (t • Matrix.single i j 1) * ((-t) • Matrix.single i j 1)) := by
        rw [one_mul, mul_add, mul_one]
    _ = 1 + ((-t) + t) • Matrix.single i j 1 := by
        rw [hsq, add_zero, add_assoc, ← add_smul]
    _ = 1 := by rw [neg_add_cancel, zero_smul, add_zero]

/-- `elemAdd i j t` is invertible when `i ≠ j`. -/
theorem isUnit_elemAdd {i j : Fin n} (hij : i ≠ j) (t : R) :
    IsUnit (elemAdd i j t) :=
  ⟨⟨elemAdd i j t, elemAdd i j (-t), elemAdd_mul_neg hij t,
    by simpa using elemAdd_mul_neg hij (-t)⟩, rfl⟩

/-- `elemAdd i j t` equals `Matrix.transvection i j t` over a commutative ring. -/
theorem elemAdd_eq_transvection {S : Type*} [CommRing S] (i j : Fin n) (t : S) :
    elemAdd i j t = Matrix.transvection i j t := by
  ext a b
  rw [elemAdd_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hai : a = i <;> by_cases hbj : b = j <;> simp_all [eq_comm]

/-- `elemAdd i j t` has determinant `1` over a commutative ring when `i ≠ j`. -/
theorem det_elemAdd {S : Type*} [CommRing S] {i j : Fin n} (hij : i ≠ j) (t : S) :
    (elemAdd i j t).det = 1 := by
  rw [elemAdd_eq_transvection]
  exact Matrix.det_transvection_of_ne i j hij t

/-- `elemSwap i j` is an involution: `elemSwap i j * elemSwap i j = 1`. -/
@[simp]
theorem elemSwap_mul_self (i j : Fin n) :
    (elemSwap i j : Matrix (Fin n) (Fin n) R) * elemSwap i j = 1 := by
  rw [matrix_eq_iff_mulVec_single]
  intro k
  rw [← Matrix.mulVec_mulVec, elemSwap_mulVec_single, elemSwap_mulVec_single,
    Equiv.swap_apply_self, Matrix.one_mulVec]

/-- `elemSwap i j` is invertible. -/
theorem isUnit_elemSwap (i j : Fin n) : IsUnit (elemSwap (n := n) (R := R) i j) :=
  ⟨⟨elemSwap i j, elemSwap i j, elemSwap_mul_self i j, elemSwap_mul_self i j⟩, rfl⟩

/-- `elemScale i 1` is the identity matrix. -/
@[simp]
theorem elemScale_one (i : Fin n) :
    (elemScale i (1 : R) : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [elemScale_def, sub_self, zero_smul, add_zero]

/-- Product of two `elemScale` matrices on the same row index. -/
@[simp]
theorem elemScale_mul_elemScale (i : Fin n) (s t : R) :
    (elemScale i s : Matrix (Fin n) (Fin n) R) * elemScale i t = elemScale i (s * t) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [elemScale_apply]
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i <;> simp [hai]
    · simp [hab]
  · intro k _ hka
    rw [elemScale_apply, ite_eq_right hka.symm, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- `elemScale i s` is invertible when `s` is a unit. -/
theorem isUnit_elemScale {i : Fin n} {s : R} (hs : IsUnit s) :
    IsUnit (elemScale i s) := by
  obtain ⟨u, rfl⟩ := hs
  refine ⟨⟨elemScale i u.val, elemScale i u.inv, ?_, ?_⟩, rfl⟩
  · rw [elemScale_mul_elemScale, u.val_inv, elemScale_one]
  · rw [elemScale_mul_elemScale, u.inv_val, elemScale_one]

/-- `signDiag a b` is an involution: `signDiag a b * signDiag a b = 1`. -/
@[simp]
theorem signDiag_mul_self (a b : ℕ) :
    (signDiag (n := n) (R := R) a b) * signDiag a b = 1 := by
  rw [signDiag_def, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `signDiag a b` is invertible. -/
theorem isUnit_signDiag (a b : ℕ) : IsUnit (signDiag (n := n) (R := R) a b) :=
  ⟨⟨signDiag a b, signDiag a b, signDiag_mul_self a b, signDiag_mul_self a b⟩, rfl⟩

private lemma list_range'_elemScale_prod (a k : ℕ) :
    ((List.range' a k).map fun r ↦
        if h : 1 ≤ r ∧ r ≤ n then elemScale (n := n) (R := R) ⟨r - 1, by omega⟩ (-1) else 1).prod =
      Matrix.diagonal fun i : Fin n ↦
        if a ≤ i.1 + 1 ∧ i.1 + 1 < a + k then (-1 : R) else 1 := by
  induction k generalizing a with
  | zero =>
    rw [List.range'_zero, List.map_nil, List.prod_nil]
    ext i j
    rw [Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun h ↦ by omega)]
    · rw [ite_eq_right hij, ite_eq_right hij]
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.prod_cons, ih (a + 1)]
    have hfirst :
        (if h : 1 ≤ a ∧ a ≤ n then elemScale (n := n) (R := R) ⟨a - 1, by omega⟩ (-1) else 1) =
          Matrix.diagonal (fun i : Fin n ↦ if i.1 + 1 = a then (-1 : R) else 1) := by
      split_ifs with ha
      · ext i j
        rw [elemScale_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ite_eq_left rfl]
          have heq : (i = ⟨a - 1, by omega⟩) ↔ i.1 + 1 = a := by
            simp [Fin.ext_iff]; omega
          simp [heq]
        · rw [ite_eq_right hij, ite_eq_right hij]
      · ext i j
        rw [Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, ite_eq_left rfl]
          have hi : i.1 < n := i.2
          have hne : i.1 + 1 ≠ a := fun h ↦ ha ⟨by omega, by omega⟩
          rw [ite_eq_right hne]
        · rw [ite_eq_right hij, ite_eq_right hij]
    rw [hfirst, Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases h1 : i.1 + 1 = a
      · rw [ite_eq_left h1, ite_eq_right (fun h ↦ by omega), ite_eq_left (by omega), mul_one]
      · rw [ite_eq_right h1, one_mul]
        by_cases h2 : a + 1 ≤ i.1 + 1 ∧ i.1 + 1 < a + 1 + k
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (fun h ↦ by omega)]
    · rw [ite_eq_right hij, ite_eq_right hij]

/-- `signDiag a b` equals the product of `elemScale ⟨r - 1, _⟩ (-1)` over `a ≤ r ≤ b`. -/
theorem signDiag_eq_prod (a b : ℕ) :
    (signDiag (n := n) (R := R) a b) =
      ((List.range' a (b + 1 - a)).map fun r ↦
        if h : 1 ≤ r ∧ r ≤ n then elemScale ⟨r - 1, by omega⟩ (-1) else 1).prod := by
  rw [list_range'_elemScale_prod, signDiag_def]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases h1 : a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ by omega)]
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- Conjugating `eOne n x y` by `signDiag a b` flips the sign iff exactly one of `x, y` lies
in `[a, b]`. -/
theorem signDiag_mul_eOne_mul_signDiag (a b x y : ℕ) :
    (signDiag (n := n) (R := R) a b) * eOne n x y * signDiag a b =
      if (a ≤ x ∧ x ≤ b) ↔ (a ≤ y ∧ y ≤ b) then eOne n x y else -eOne n x y := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [signDiag_apply, eOne_apply]
      by_cases h1 : i.1 + 1 = x ∧ j.1 + 1 = y
      · by_cases ha : a ≤ x ∧ x ≤ b <;> by_cases hb : a ≤ y ∧ y ≤ b <;>
          simp [h1, ha, hb]
      · split_ifs <;> simp [eOne_apply, h1]
    · intro k _ hki
      rw [signDiag_apply, ite_eq_right hki.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj
    rw [signDiag_apply, ite_eq_right hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end ElementaryMatrices

section SectionThreeDefs

variable {R : Type*} [Ring R]

/-- The nilpotent $n \times n$ matrix $A_{n,s}$ consisting of one lower Jordan block of size
$n - s$ and $s$ Jordan blocks of size $1$ (Definition `\label{nilp}`). -/
@[expose]
def singleJordanAndZeros (n s : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if i.1 = j.1 + 1 ∧ j.1 + 1 < n - s then 1 else 0

/-- Definitional expansion of `singleJordanAndZeros`. -/
theorem singleJordanAndZeros_def (n s : ℕ) :
    singleJordanAndZeros (R := R) n s =
      Matrix.of fun i j : Fin n ↦ if i.1 = j.1 + 1 ∧ j.1 + 1 < n - s then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `singleJordanAndZeros`. -/
@[simp]
theorem singleJordanAndZeros_apply (n s : ℕ) (i j : Fin n) :
    singleJordanAndZeros (R := R) n s i j =
      if i.1 = j.1 + 1 ∧ j.1 + 1 < n - s then 1 else 0 :=
  rfl

/-- Action of `singleJordanAndZeros n s` on a standard basis vector `Pi.single j 1`. -/
@[simp high]
theorem singleJordanAndZeros_mulVec_single (n s : ℕ) (j : Fin n) :
    singleJordanAndZeros (R := R) n s *ᵥ Pi.single j 1 =
      if h : j.1 + 1 < n - s then Pi.single ⟨j.1 + 1, by omega⟩ 1 else 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one, singleJordanAndZeros_apply]
    by_cases hj : j.1 + 1 < n - s
    · rw [dite_eq_left hj, Pi.single_apply]
      by_cases hi : i.1 = j.1 + 1
      · rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left (Fin.ext (by dsimp; omega))]
      · rw [ite_eq_right (fun h ↦ hi h.1), ite_eq_right]
        intro h
        apply hi
        have := congrArg Fin.val h
        dsimp at this
        omega
    · rw [dite_eq_right hj, Pi.zero_apply, ite_eq_right (fun h ↦ hj h.2)]
  · intro m _ hmj
    rw [Pi.single_eq_of_ne hmj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Positive power action of `singleJordanAndZeros n s` on `Pi.single j 1`. -/
theorem singleJordanAndZeros_pow_succ_mulVec_single (n s m : ℕ) (j : Fin n) :
    (singleJordanAndZeros (R := R) n s) ^ (m + 1) *ᵥ Pi.single j 1 =
      if h : j.1 + (m + 1) < n - s then Pi.single ⟨j.1 + (m + 1), by omega⟩ 1 else 0 := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, singleJordanAndZeros_mulVec_single]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    by_cases hm : j.1 + (m + 1) < n - s
    · rw [dite_eq_left hm, singleJordanAndZeros_mulVec_single]
      by_cases hms : j.1 + (m + 1 + 1) < n - s
      · rw [dite_eq_left hms, dite_eq_left (by dsimp; omega)]
        rfl
      · rw [dite_eq_right hms, dite_eq_right (by dsimp; omega)]
    · have hms : ¬ j.1 + (m + 1 + 1) < n - s := by omega
      rw [dite_eq_right hm, dite_eq_right hms, Matrix.mulVec_zero]

/-- `singleJordanAndZeros n s` is nilpotent (`(singleJordanAndZeros n s) ^ n = 0`). -/
theorem singleJordanAndZeros_pow_eq_zero (n s : ℕ) :
    (singleJordanAndZeros (R := R) n s) ^ n = 0 := by
  cases n with
  | zero =>
    ext i
    exact i.elim0
  | succ d =>
    rw [matrix_eq_iff_mulVec_single]
    intro j
    rw [singleJordanAndZeros_pow_succ_mulVec_single, dite_eq_right (by omega), Matrix.zero_mulVec]

/-- `singleJordanAndZeros n s` is nilpotent (`IsNilpotent`). -/
theorem isNilpotent_singleJordanAndZeros (n s : ℕ) :
    IsNilpotent (singleJordanAndZeros (R := R) n s) :=
  ⟨n, singleJordanAndZeros_pow_eq_zero n s⟩

/-- `singleJordanAndZeros n 0` equals `Matrix.companion n (X ^ n)`. -/
theorem singleJordanAndZeros_zero_eq_companion (n : ℕ) :
    singleJordanAndZeros (R := R) n 0 = Matrix.companion n (Polynomial.X ^ n) := by
  ext i j
  rw [singleJordanAndZeros_apply, Matrix.companion_apply, tsub_zero]
  by_cases hj : j.1 + 1 < n
  · rw [ite_eq_left hj]
    by_cases hij : i.1 = j.1 + 1 <;> simp [hij, hj]
  · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj h.2), Polynomial.coeff_X_pow,
      ite_eq_right i.2.ne, neg_zero]

/-- `Matrix.companion n (X ^ n - 1)` equals `singleJordanAndZeros n 0 + eOne n 1 n`
when `1 ≤ n`. -/
theorem companion_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Matrix.companion n (Polynomial.X ^ n - 1 : R[X]) =
      singleJordanAndZeros (R := R) n 0 + eOne n 1 n := by
  ext i j
  rw [Matrix.companion_apply, Matrix.add_apply, singleJordanAndZeros_apply, eOne_apply, tsub_zero]
  by_cases hj : j.1 + 1 < n
  · rw [ite_eq_left hj, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = n ↦ by omega), add_zero]
    by_cases hij : i.1 = j.1 + 1 <;> simp [hij, hj]
  · rw [ite_eq_right hj, ite_eq_right (fun h : i.1 = j.1 + 1 ∧ j.1 + 1 < n ↦ hj h.2), zero_add]
    have hj_eq : j.1 + 1 = n := by omega
    have hn0 : n ≠ 0 := by omega
    by_cases hi0 : i.1 = 0 <;>
      simp [hi0, hj_eq, hn0, Polynomial.coeff_X_pow, i.2.ne, Polynomial.coeff_one, eq_comm]

/-- `Matrix.companion n (X ^ n + 1)` equals `singleJordanAndZeros n 0 - eOne n 1 n`
when `1 ≤ n`. -/
theorem companion_X_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    Matrix.companion n (Polynomial.X ^ n + 1 : R[X]) =
      singleJordanAndZeros (R := R) n 0 - eOne n 1 n := by
  ext i j
  rw [Matrix.companion_apply, Matrix.sub_apply, singleJordanAndZeros_apply, eOne_apply, tsub_zero]
  by_cases hj : j.1 + 1 < n
  · rw [ite_eq_left hj, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = n ↦ by omega), sub_zero]
    by_cases hij : i.1 = j.1 + 1 <;> simp [hij, hj]
  · rw [ite_eq_right hj, ite_eq_right (fun h : i.1 = j.1 + 1 ∧ j.1 + 1 < n ↦ hj h.2), zero_sub]
    have hj_eq : j.1 + 1 = n := by omega
    have hn0 : n ≠ 0 := by omega
    by_cases hi0 : i.1 = 0 <;>
      simp [hi0, hj_eq, hn0, Polynomial.coeff_X_pow, i.2.ne, Polynomial.coeff_one, eq_comm]

/-- `singleJordanAndZeros n s` equals the sum `∑ t ∈ Finset.Ico 1 (n - s), eOne n (t + 1) t`. -/
theorem singleJordanAndZeros_eq_sum_eOne (n s : ℕ) :
    singleJordanAndZeros (R := R) n s =
      ∑ t ∈ Finset.Ico 1 (n - s), eOne n (t + 1) t := by
  ext i j
  rw [singleJordanAndZeros_apply, Matrix.sum_apply]
  simp only [eOne_apply]
  by_cases hj : j.1 + 1 < n - s
  · rw [Finset.sum_eq_single (j.1 + 1)]
    · by_cases hij : i.1 = j.1 + 1 <;> simp [hij, hj]
    · intro t _ htj
      rw [ite_eq_right (fun h : i.1 + 1 = t + 1 ∧ j.1 + 1 = t ↦ htj h.2.symm)]
    · intro hmem
      exact absurd (Finset.mem_Ico.mpr ⟨by omega, hj⟩) hmem
  · rw [ite_eq_right (fun h ↦ hj h.2)]
    refine (Finset.sum_eq_zero fun t ht ↦ ?_).symm
    rw [Finset.mem_Ico] at ht
    rw [ite_eq_right (fun h : i.1 + 1 = t + 1 ∧ j.1 + 1 = t ↦ by omega)]

/-- The square-zero perturbation matrix $N_{s,r}$ from Definition `\label{nilp}`. -/
@[expose]
def matN (n s r : ℕ) : Matrix (Fin n) (Fin n) R :=
  if s = 0 then -eOne n 1 n
  else
    ∑ i ∈ Finset.Icc (n - 2 * s - r) (n - s - r - 2),
        (eOne n (i + 1) i + eOne n (i + 1 + s + r + 1) i) +
      eOne n 1 (n - s - r - 1) -
    ∑ i ∈ Finset.Icc (n - s) (n - 1),
        (eOne n (i + 1) i + eOne n (i + 1 - s - r - 1) i) -
      eOne n 1 n

/-- The conjugate square-zero perturbation matrix $N'_{s,r}$ from Definition `\label{nilp}`. -/
@[expose]
def matN' (n s r : ℕ) : Matrix (Fin n) (Fin n) R :=
  if s = 0 then -eOne n 1 n
  else
    signDiag (n - 2 * s - r) (n - s - r - 1) * matN n s r *
      signDiag (n - 2 * s - r) (n - s - r - 1)

/-- The matrix $T_{s,r} = A_{n,s} - N_{s,r}$ from Definition `\label{nilp}`. -/
@[expose]
def matT (n s r : ℕ) : Matrix (Fin n) (Fin n) R :=
  singleJordanAndZeros n s - matN n s r

/-- The matrix $T'_{s,r} = A_{n,s} - N'_{s,r}$ from Definition `\label{nilp}`. -/
@[expose]
def matT' (n s r : ℕ) : Matrix (Fin n) (Fin n) R :=
  singleJordanAndZeros n s - matN' n s r

/-- Definitional expansion of `matN`. -/
theorem matN_def (n s r : ℕ) :
    matN (R := R) n s r =
      if s = 0 then -eOne n 1 n
      else
        ∑ i ∈ Finset.Icc (n - 2 * s - r) (n - s - r - 2),
            (eOne n (i + 1) i + eOne n (i + 1 + s + r + 1) i) +
          eOne n 1 (n - s - r - 1) -
        ∑ i ∈ Finset.Icc (n - s) (n - 1),
            (eOne n (i + 1) i + eOne n (i + 1 - s - r - 1) i) -
          eOne n 1 n :=
  rfl

/-- Evaluation of `matN` at `s = 0`. -/
@[simp]
theorem matN_zero (n r : ℕ) :
    matN (R := R) n 0 r = -eOne n 1 n := by
  rw [matN_def, ite_eq_left rfl]

/-- Evaluation of `matN` when `s ≠ 0`. -/
theorem matN_of_ne_zero (n : ℕ) {s : ℕ} (hs : s ≠ 0) (r : ℕ) :
    matN (R := R) n s r =
      ∑ i ∈ Finset.Icc (n - 2 * s - r) (n - s - r - 2),
          (eOne n (i + 1) i + eOne n (i + 1 + s + r + 1) i) +
        eOne n 1 (n - s - r - 1) -
      ∑ i ∈ Finset.Icc (n - s) (n - 1),
          (eOne n (i + 1) i + eOne n (i + 1 - s - r - 1) i) -
        eOne n 1 n := by
  rw [matN_def, ite_eq_right hs]

/-- Definitional expansion of `matN'`. -/
theorem matN'_def (n s r : ℕ) :
    matN' (R := R) n s r =
      if s = 0 then -eOne n 1 n
      else
        signDiag (n - 2 * s - r) (n - s - r - 1) * matN n s r *
          signDiag (n - 2 * s - r) (n - s - r - 1) :=
  rfl

/-- Evaluation of `matN'` at `s = 0`. -/
@[simp]
theorem matN'_zero (n r : ℕ) :
    matN' (R := R) n 0 r = -eOne n 1 n := by
  rw [matN'_def, ite_eq_left rfl]

/-- Evaluation of `matN'` when `s ≠ 0`. -/
theorem matN'_of_ne_zero (n : ℕ) {s : ℕ} (hs : s ≠ 0) (r : ℕ) :
    matN' (R := R) n s r =
      signDiag (n - 2 * s - r) (n - s - r - 1) * matN n s r *
        signDiag (n - 2 * s - r) (n - s - r - 1) := by
  rw [matN'_def, ite_eq_right hs]

/-- Definitional expansion of `matT`. -/
theorem matT_def (n s r : ℕ) :
    matT (R := R) n s r = singleJordanAndZeros n s - matN n s r :=
  rfl

/-- Definitional expansion of `matT'`. -/
theorem matT'_def (n s r : ℕ) :
    matT' (R := R) n s r = singleJordanAndZeros n s - matN' n s r :=
  rfl

/-- Evaluation of `matT` at `s = 0`. -/
@[simp]
theorem matT_zero (n r : ℕ) :
    matT (R := R) n 0 r = singleJordanAndZeros n 0 + eOne n 1 n := by
  rw [matT_def, matN_zero, sub_neg_eq_add]

/-- Evaluation of `matT'` at `s = 0`. -/
@[simp]
theorem matT'_zero (n r : ℕ) :
    matT' (R := R) n 0 r = singleJordanAndZeros n 0 + eOne n 1 n := by
  rw [matT'_def, matN'_zero, sub_neg_eq_add]

/-- When `1 ≤ n`, `matT n 0 r` equals `Matrix.companion n (X ^ n - 1)`. -/
theorem matT_zero_eq_companion {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    matT (R := R) n 0 r = Matrix.companion n (Polynomial.X ^ n - 1) := by
  rw [matT_zero, companion_X_pow_sub_one hn]

/-- When `1 ≤ n`, `matT' n 0 r` equals `Matrix.companion n (X ^ n - 1)`. -/
theorem matT'_zero_eq_companion {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    matT' (R := R) n 0 r = Matrix.companion n (Polynomial.X ^ n - 1) := by
  rw [matT'_zero, companion_X_pow_sub_one hn]

end SectionThreeDefs

end Papers.arxiv_2301_06106
