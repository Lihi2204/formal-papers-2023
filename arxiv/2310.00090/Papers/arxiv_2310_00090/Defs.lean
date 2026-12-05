module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanta Samanta, "On the Counting of
   Involutory MDS Matrices", arXiv:2310.00090 (v4), https://arxiv.org/abs/2310.00090, DOI:
   https://doi.org/10.1007/s12095-024-00756-5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Definitions and Algebraic Identities for Involutory MDS and Near-MDS Matrices

This module defines the core matrix classes and coding-theoretic predicates from Section 2 and
Section 5 of Susanta Samanta, *On the Counting of Involutory MDS Matrices* (`arXiv:2310.00090v4`),
stated on canonical `TauCeti.LinearCode`, `TauCeti.IsMDS`, and `Matrix` carriers:

* `IsMDSMatrix` and `IsNMDS` / `IsNMDSMatrix`: MDS and Near-MDS matrices via the systematic
  linear code `[I_n | M].generatedBy` (`Definition 1` and `Definition 2`).
* `IsInvolutory`: square matrices satisfying `M * M = 1` (`Definition 3`).
* `Matrix.rowCirculant` (from `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`) and
  `rowCirculant_mul`: row-circulant matrices determined by their first row (`Definition 4`,
  `\label{CIRCULANT}`).
* `ffHadamard`: recursive block-structured Finite Field Hadamard matrices of order `2^m`
  (`Definition 5`), together with their bitwise-XOR entry formula, symmetry, multiplication law,
  and involutory row-sum characterization over fields of characteristic `2`.
* `typeICirculantLike` and `typeIICirculantLike`: Type-I and Type-II circulant-like matrices
  (`Definition 6`, `\label{clm1}` and `Definition 7`, `\label{clm2}`), together with the
  involutivity of nonsingular Type-II circulant-like matrices over characteristic `2`.

## Main declarations

* `Papers.«arxiv-2310.00090».IsMDSMatrix`: `TauCeti.IsMDS (Matrix.fromCols 1 M).generatedBy`.
* `Papers.«arxiv-2310.00090».IsNMDS`, `Papers.«arxiv-2310.00090».IsNMDSMatrix`: Near-MDS linear
  codes and matrices.
* `Papers.«arxiv-2310.00090».IsInvolutory`: `M * M = 1`.
* `Papers.«arxiv-2310.00090».rowCirculant_mul`: closure of `Matrix.rowCirculant` under
  multiplication.
* `Papers.«arxiv-2310.00090».ffHadamard`, `Papers.«arxiv-2310.00090».ffHadamard_apply_xor`,
  `Papers.«arxiv-2310.00090».ffHadamard_sq`,
  `Papers.«arxiv-2310.00090».ffHadamard_isInvolutory_iff`: Finite Field Hadamard matrices and
  their characteristic-`2` square and involutory properties.
* `Papers.«arxiv-2310.00090».typeICirculantLike`,
  `Papers.«arxiv-2310.00090».typeIICirculantLike`,
  `Papers.«arxiv-2310.00090».isInvolutory_typeIICirculantLike`: Type-I and Type-II circulant-like
  matrices.

## Source correspondence

* `IMDS.tex` (`arXiv:2310.00090v4`):
  * Section 2 (`\label{Sec:Definition}`): Definition 1 (`IsMDSMatrix`), Definition 2 (`IsNMDS`,
    `IsNMDSMatrix`), Definition 3 (`IsInvolutory`), Definition 4 (`\label{CIRCULANT}`,
    `Matrix.rowCirculant`, `rowCirculant_mul`), Definition 5 (`ffHadamard`, `ffHadamard_sq`,
    `ffHadamard_isInvolutory_iff`).
  * Section 5 (`\label{Sec:Near-MDS}`): Definition 6 (`\label{clm1}`, `typeICirculantLike`,
    permitting `0` and `1` entries as used in Proposition 5), Definition 7 (`\label{clm2}`,
    `typeIICirculantLike`, `isInvolutory_typeIICirculantLike`).
-/

@[expose] public section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2310_00090

/-! ### MDS, Near-MDS, and involutory predicates -/

section CodePredicates

variable {F : Type*} [Field F] [DecidableEq F]

/-- A square matrix `M` of order `n` is an **MDS matrix** if `[I_n | M]` generates a `[2n, n]`
Maximum Distance Separable linear code (`TauCeti.IsMDS`). -/
def IsMDSMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  TauCeti.IsMDS (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) M).generatedBy

/-- Unfolding lemma for `IsMDSMatrix`. -/
theorem isMDSMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsMDSMatrix M ↔
      TauCeti.IsMDS (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) M).generatedBy :=
  Iff.rfl

/-- A `0 × 0` matrix is never an MDS matrix because its generated code is `⊥`. -/
@[simp]
theorem not_isMDSMatrix_zero (M : Matrix (Fin 0) (Fin 0) F) : ¬ IsMDSMatrix M := by
  intro h
  have hne : (Matrix.fromCols (1 : Matrix (Fin 0) (Fin 0) F) M).generatedBy ≠ ⊥ := h.ne_bot
  exact hne (Subsingleton.elim _ _)

/-- A linear code `C ≤ ι → F` is **Near-MDS (NMDS)** if both `C` and its Euclidean dual
`C.euclideanDual` are nonzero and attain minimum Hamming distance `length - dim` and `dim`
respectively (`d(C) = n - k` and `d(C⊥) = k`). -/
def IsNMDS {ι : Type*} [Fintype ι] (C : LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ C.euclideanDual ≠ ⊥ ∧
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C ∧
    (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C

/-- Unfolding lemma for `IsNMDS`. -/
theorem isNMDS_def {ι : Type*} [Fintype ι] (C : LinearCode F ι) :
    IsNMDS C ↔
      C ≠ ⊥ ∧ C.euclideanDual ≠ ⊥ ∧
        (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C ∧
        (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C :=
  Iff.rfl

/-- An MDS code is never Near-MDS since its minimum distance is `n - k + 1 ≠ n - k`. -/
theorem IsMDS.not_isNMDS {ι : Type*} [Fintype ι] {C : LinearCode F ι} (h : TauCeti.IsMDS C) :
    ¬ IsNMDS C := by
  intro hn
  have h1 := h.hammingMinDist_eq
  have h2 := hn.2.2.1
  omega

/-- A square matrix `M` of order `n` is a **Near-MDS (NMDS) matrix** if `[I_n | M]` generates a
`[2n, n]` Near-MDS linear code. -/
def IsNMDSMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  IsNMDS (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) M).generatedBy

/-- Unfolding lemma for `IsNMDSMatrix`. -/
theorem isNMDSMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    IsNMDSMatrix M ↔
      IsNMDS (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) M).generatedBy :=
  Iff.rfl

/-- An MDS matrix is never an NMDS matrix. -/
theorem IsMDSMatrix.not_isNMDSMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (h : IsMDSMatrix M) :
    ¬ IsNMDSMatrix M :=
  IsMDS.not_isNMDS h

/-- A `0 × 0` matrix is never an NMDS matrix. -/
@[simp]
theorem not_isNMDSMatrix_zero (M : Matrix (Fin 0) (Fin 0) F) : ¬ IsNMDSMatrix M := by
  intro h
  exact h.1 (Subsingleton.elim _ _)

end CodePredicates

section Involutory

variable {R : Type*} [Semiring R]

/-- A square matrix `M` of order `n` is **involutory** if `M * M = 1`. -/
def IsInvolutory {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  M * M = 1

/-- Unfolding lemma for `IsInvolutory`. -/
theorem isInvolutory_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    IsInvolutory M ↔ M * M = 1 :=
  Iff.rfl

/-- `IsInvolutory` expressed via `M ^ 2 = 1`. -/
theorem isInvolutory_iff_sq_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    IsInvolutory M ↔ M ^ 2 = 1 := by
  rw [isInvolutory_def, sq]

end Involutory

/-! ### Row-indexed circulant matrices -/

section RowCirculant

/-- The product of two `Matrix.rowCirculant` matrices is again a `Matrix.rowCirculant` matrix. -/
theorem rowCirculant_mul {R : Type*} [CommSemiring R] :
    ∀ {n : ℕ} (a b : Fin n → R),
      Matrix.rowCirculant a * Matrix.rowCirculant b =
        Matrix.rowCirculant
          (fun k : Fin n ↦ (Matrix.rowCirculant a * Matrix.rowCirculant b) ⟨0, k.pos⟩ k)
  | 0, _, _ => by simp [eq_iff_true_of_subsingleton]
  | m + 1, a, b => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.rowCirculant_apply]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun x ↦ ?_
    have h0 : (⟨0, (j - i).pos⟩ : Fin (m + 1)) = 0 := rfl
    simp only [Equiv.subRight_apply, h0, sub_zero, sub_sub_sub_cancel_right]

end RowCirculant

/-! ### Finite Field Hadamard matrices -/

section FFHadamard

/-- Equivalence splitting `Fin (2 ^ m) ⊕ Fin (2 ^ m)` into `Fin (2 ^ (m + 1))`. -/
def halfSumEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

private lemma halfSumEquiv_inl_val (m : ℕ) (i : Fin (2 ^ m)) :
    (halfSumEquiv m (Sum.inl i)).1 = i.1 :=
  rfl

private lemma halfSumEquiv_inr_val (m : ℕ) (i : Fin (2 ^ m)) :
    (halfSumEquiv m (Sum.inr i)).1 = 2 ^ m + i.1 :=
  rfl

/-- Bitwise XOR of two natural numbers strictly less than `2 ^ m` remains strictly less than
`2 ^ m`. -/
theorem xor_lt_two_pow : ∀ (m x y : ℕ), x < 2 ^ m → y < 2 ^ m → (x ^^^ y) < 2 ^ m
  | 0, x, y, hx, hy => by
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    simp [hx0, hy0]
  | m + 1, x, y, hx, hy => by
    have hx' : x / 2 < 2 ^ m := by omega
    have hy' : y / 2 < 2 ^ m := by omega
    have ih := xor_lt_two_pow m (x / 2) (y / 2) hx' hy'
    have hdiv : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := Nat.xor_div_two
    have hmod : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by omega)
    omega

private lemma testBit_two_pow_add_zero (m x : ℕ) : (2 ^ (m + 1) + x).testBit 0 = x.testBit 0 := by
  simp only [Nat.testBit_zero]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hmod : (2 ^ (m + 1) + x) % 2 = x % 2 := by omega
  rw [hmod]

private lemma testBit_two_pow_add_succ (m x k : ℕ) :
    (2 ^ (m + 1) + x).testBit (k + 1) = (2 ^ m + x / 2).testBit k := by
  have h : (2 ^ (m + 1) + x) / 2 = 2 ^ m + x / 2 := by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  rw [Nat.testBit_succ, h]

private lemma xor_two_pow_add_left (m x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    ((2 ^ m + x) ^^^ y) = 2 ^ m + (x ^^^ y) := by
  induction m generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    simp [hx0, hy0]
  | succ m ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      simp only [Nat.testBit_xor, testBit_two_pow_add_zero]
    | succ k =>
      have hx' : x / 2 < 2 ^ m := by omega
      have hy' : y / 2 < 2 ^ m := by omega
      rw [Nat.testBit_xor, testBit_two_pow_add_succ, Nat.testBit_succ, ← Nat.testBit_xor,
        ih _ _ hx' hy', testBit_two_pow_add_succ, Nat.xor_div_two]

private lemma xor_two_pow_add_right (m x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    (x ^^^ (2 ^ m + y)) = 2 ^ m + (x ^^^ y) := by
  rw [Nat.xor_comm, xor_two_pow_add_left m y x hy hx, Nat.xor_comm]

private lemma xor_two_pow_add_both (m x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    ((2 ^ m + x) ^^^ (2 ^ m + y)) = (x ^^^ y) := by
  induction m generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    simp [hx0, hy0]
  | succ m ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      simp only [Nat.testBit_xor, testBit_two_pow_add_zero]
    | succ k =>
      have hx' : x / 2 < 2 ^ m := by omega
      have hy' : y / 2 < 2 ^ m := by omega
      rw [Nat.testBit_xor, testBit_two_pow_add_succ, testBit_two_pow_add_succ, ← Nat.testBit_xor,
        ih _ _ hx' hy', Nat.testBit_succ, Nat.xor_div_two]

private lemma finset_sum_sq_charTwo {R ι : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (f : ι → R) :
    (∑ k ∈ s, f k) ^ 2 = ∑ k ∈ s, f k ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two, CharTwo.two_eq_zero (R := R), zero_mul, zero_mul,
      add_zero, ih, Finset.sum_insert ha]

private lemma eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk : (a ^^^ b).testBit k = (0 : ℕ).testBit k := congrArg (·.testBit k) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hk
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

/-- The `2^m × 2^m` Finite Field Hadamard matrix `Hada(a)` generated recursively by
`[[U, V], [V, U]]` from its first row `a : Fin (2 ^ m) → α`. -/
def ffHadamard {α : Type*} : ∀ {m : ℕ}, (Fin (2 ^ m) → α) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) α
  | 0, a => Matrix.of fun _ _ ↦ a ⟨0, by norm_num⟩
  | m + 1, a =>
    let u := ffHadamard fun i : Fin (2 ^ m) ↦ a (halfSumEquiv m (Sum.inl i))
    let v := ffHadamard fun i : Fin (2 ^ m) ↦ a (halfSumEquiv m (Sum.inr i))
    (Matrix.fromBlocks u v v u).submatrix (halfSumEquiv m).symm (halfSumEquiv m).symm

/-- Entry formula for `ffHadamard a`: the `(i, j)`-th entry is `a ⟨i ^^^ j, _⟩`. -/
theorem ffHadamard_apply_xor {α : Type*} :
    ∀ {m : ℕ} (a : Fin (2 ^ m) → α) (i j : Fin (2 ^ m)),
      ffHadamard a i j = a ⟨i.1 ^^^ j.1, xor_lt_two_pow m i.1 j.1 i.2 j.2⟩
  | 0, a, i, j => by
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    rfl
  | m + 1, a, i, j => by
    obtain ⟨si, rfl⟩ := (halfSumEquiv m).surjective i
    obtain ⟨sj, rfl⟩ := (halfSumEquiv m).surjective j
    simp only [ffHadamard, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases si with
    | inl i' =>
      cases sj with
      | inl j' =>
        simp only [Matrix.fromBlocks_apply₁₁, ffHadamard_apply_xor]
        rfl
      | inr j' =>
        simp only [Matrix.fromBlocks_apply₁₂, ffHadamard_apply_xor]
        congr 1
        ext
        simp only [halfSumEquiv_inl_val, halfSumEquiv_inr_val]
        exact (xor_two_pow_add_right m i'.1 j'.1 i'.2 j'.2).symm
    | inr i' =>
      cases sj with
      | inl j' =>
        simp only [Matrix.fromBlocks_apply₂₁, ffHadamard_apply_xor]
        congr 1
        ext
        simp only [halfSumEquiv_inl_val, halfSumEquiv_inr_val]
        exact (xor_two_pow_add_left m i'.1 j'.1 i'.2 j'.2).symm
      | inr j' =>
        simp only [Matrix.fromBlocks_apply₂₂, ffHadamard_apply_xor]
        congr 1
        ext
        simp only [halfSumEquiv_inr_val]
        exact (xor_two_pow_add_both m i'.1 j'.1 i'.2 j'.2).symm

/-- The first row of `ffHadamard a` is `a`. -/
@[simp]
theorem ffHadamard_zero_apply {α : Type*} {m : ℕ} (a : Fin (2 ^ m) → α) (j : Fin (2 ^ m)) :
    ffHadamard a 0 j = a j := by
  rw [ffHadamard_apply_xor]
  congr 1
  ext
  simp

/-- Every Finite Field Hadamard matrix is symmetric. -/
theorem ffHadamard_isSymm {α : Type*} {m : ℕ} (a : Fin (2 ^ m) → α) :
    (ffHadamard a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ffHadamard_apply_xor]
  congr 1
  ext
  exact Nat.xor_comm j.1 i.1

/-- Transpose of `ffHadamard a` is `ffHadamard a`. -/
@[simp]
theorem transpose_ffHadamard {α : Type*} {m : ℕ} (a : Fin (2 ^ m) → α) :
    (ffHadamard a)ᵀ = ffHadamard a :=
  ffHadamard_isSymm a

/-- Over any commutative ring, the product of two `ffHadamard` matrices of order `2^m` is
again `ffHadamard` (specifically `ffHadamard ((ffHadamard a) *ᵥ b)`). -/
theorem ffHadamard_mul {R : Type*} [CommRing R] {m : ℕ}
    (a b : Fin (2 ^ m) → R) :
    ffHadamard a * ffHadamard b = ffHadamard ((ffHadamard a) *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, ffHadamard_apply_xor, Matrix.mulVec, dotProduct]
  let e : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
    { toFun := fun k ↦ ⟨k.1 ^^^ j.1, xor_lt_two_pow m k.1 j.1 k.2 j.2⟩
      invFun := fun k ↦ ⟨k.1 ^^^ j.1, xor_lt_two_pow m k.1 j.1 k.2 j.2⟩
      left_inv := fun k ↦ by ext; simp [Nat.xor_assoc]
      right_inv := fun k ↦ by ext; simp [Nat.xor_assoc] }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have h1 : (⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩ : Fin (2 ^ m)) =
      ⟨(i.1 ^^^ j.1) ^^^ (e k).1,
        xor_lt_two_pow m _ _ (xor_lt_two_pow m i.1 j.1 i.2 j.2) (e k).2⟩ := by
    ext
    change i.1 ^^^ k.1 = (i.1 ^^^ j.1) ^^^ (k.1 ^^^ j.1)
    rw [Nat.xor_assoc, ← Nat.xor_assoc j.1 k.1 j.1, Nat.xor_comm j.1 k.1, Nat.xor_assoc k.1 j.1 j.1,
      Nat.xor_self, Nat.xor_zero]
  have h2 : (⟨k.1 ^^^ j.1, xor_lt_two_pow m k.1 j.1 k.2 j.2⟩ : Fin (2 ^ m)) = e k := rfl
  rw [h1, h2]

/-- Over a commutative ring of characteristic `2`, `Hada(a)^2 = (∑ i, a i)^2 • I_{2^m}`. -/
theorem ffHadamard_sq {R : Type*} [CommRing R] [CharP R 2] {m : ℕ} (a : Fin (2 ^ m) → R) :
    ffHadamard a * ffHadamard a =
      ((∑ i, a i) ^ 2) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) := by
  ext i j
  simp only [Matrix.mul_apply, ffHadamard_apply_xor, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ k : Fin (2 ^ m),
        a ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩ *
          a ⟨k.1 ^^^ i.1, xor_lt_two_pow m k.1 i.1 k.2 i.2⟩ =
        a ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩ ^ 2 := by
      intro k
      have hk : (⟨k.1 ^^^ i.1, xor_lt_two_pow m k.1 i.1 k.2 i.2⟩ : Fin (2 ^ m)) =
          ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩ := by
        ext; exact Nat.xor_comm k.1 i.1
      rw [hk, sq]
    simp_rw [hdiag, ite_true, mul_one]
    let e : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
      { toFun := fun k ↦ ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩
        invFun := fun k ↦ ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩
        left_inv := fun k ↦ by ext; simp [← Nat.xor_assoc]
        right_inv := fun k ↦ by ext; simp [← Nat.xor_assoc] }
    have hsum : (∑ k : Fin (2 ^ m), a (e k) ^ 2) = ∑ k : Fin (2 ^ m), a k ^ 2 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    change (∑ k : Fin (2 ^ m), a (e k) ^ 2) = (∑ k, a k) ^ 2
    rw [hsum, finset_sum_sq_charTwo]
  · simp only [hij, ite_false, mul_zero]
    let inv : Fin (2 ^ m) → Fin (2 ^ m) := fun k ↦
      ⟨(i.1 ^^^ j.1) ^^^ k.1, xor_lt_two_pow m _ _ (xor_lt_two_pow m i.1 j.1 i.2 j.2) k.2⟩
    have hinv_invol : ∀ k, inv (inv k) = k := fun k ↦ by
      ext; simp [inv, ← Nat.xor_assoc]
    have hinv_ne : ∀ k, inv k ≠ k := by
      intro k hk
      have hval : ((i.1 ^^^ j.1) ^^^ k.1) = k.1 := congrArg Fin.val hk
      have h0 : i.1 ^^^ j.1 = 0 := by
        have h1 : ((i.1 ^^^ j.1) ^^^ k.1) ^^^ k.1 = k.1 ^^^ k.1 := congrArg (· ^^^ k.1) hval
        simpa [Nat.xor_assoc] using h1
      exact hij (Fin.ext (eq_of_xor_eq_zero h0))
    have hterm_eq : ∀ k,
        a ⟨i.1 ^^^ (inv k).1, xor_lt_two_pow m i.1 (inv k).1 i.2 (inv k).2⟩ *
          a ⟨(inv k).1 ^^^ j.1, xor_lt_two_pow m (inv k).1 j.1 (inv k).2 j.2⟩ =
        a ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩ *
          a ⟨k.1 ^^^ j.1, xor_lt_two_pow m k.1 j.1 k.2 j.2⟩ := by
      intro k
      have hL : (⟨i.1 ^^^ (inv k).1, xor_lt_two_pow m i.1 (inv k).1 i.2 (inv k).2⟩ : Fin (2 ^ m)) =
          ⟨k.1 ^^^ j.1, xor_lt_two_pow m k.1 j.1 k.2 j.2⟩ := by
        ext
        change i.1 ^^^ ((i.1 ^^^ j.1) ^^^ k.1) = k.1 ^^^ j.1
        rw [← Nat.xor_assoc i.1 (i.1 ^^^ j.1) k.1, ← Nat.xor_assoc i.1 i.1 j.1, Nat.xor_self,
          Nat.zero_xor, Nat.xor_comm j.1 k.1]
      have hR : (⟨(inv k).1 ^^^ j.1, xor_lt_two_pow m (inv k).1 j.1 (inv k).2 j.2⟩ : Fin (2 ^ m)) =
          ⟨i.1 ^^^ k.1, xor_lt_two_pow m i.1 k.1 i.2 k.2⟩ := by
        ext
        change ((i.1 ^^^ j.1) ^^^ k.1) ^^^ j.1 = i.1 ^^^ k.1
        rw [Nat.xor_assoc (i.1 ^^^ j.1) k.1 j.1, Nat.xor_comm k.1 j.1,
          ← Nat.xor_assoc (i.1 ^^^ j.1) j.1 k.1, Nat.xor_assoc i.1 j.1 j.1, Nat.xor_self,
          Nat.xor_zero]
      rw [hL, hR, mul_comm]
    exact Finset.sum_involution (fun k _ ↦ inv k)
      (fun k _ ↦ by
        rw [hterm_eq, ← two_mul, CharTwo.two_eq_zero, zero_mul])
      (fun k _ _ ↦ hinv_ne k)
      (fun k _ ↦ Finset.mem_univ _)
      (fun k _ ↦ hinv_invol k)

/-- Over a reduced commutative ring of characteristic `2` (such as a field), a Finite Field
Hadamard matrix `ffHadamard a` is involutory if and only if the first row sums to `1`. -/
theorem ffHadamard_isInvolutory_iff {R : Type*} [CommRing R] [IsReduced R] [CharP R 2]
    {m : ℕ} (a : Fin (2 ^ m) → R) :
    IsInvolutory (ffHadamard a) ↔ ∑ i, a i = 1 := by
  rw [isInvolutory_def, ffHadamard_sq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hsq0 : (∑ i, a i - 1) ^ 2 = 0 := by
      rw [sub_sq, h00, one_pow, CharTwo.two_eq_zero (R := R)]
      simp [CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨2, hsq0⟩)
  · intro h
    rw [h, one_pow, one_smul]

end FFHadamard

/-! ### Type-I and Type-II circulant-like matrices -/

section CirculantLike

/-- Equivalence splitting `Fin 1 ⊕ Fin (n + 1)` into `Fin (n + 2)`. -/
def onePlusEquiv (n : ℕ) : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- A `(n + 2) × (n + 2)` Type-I circulant-like matrix `TypeI(a, Circ(1, u_0, ..., u_{n-1}))`,
with top-left entry `a`, border entries `1`, and lower-right `(n + 1) × (n + 1)` circulant block
`Matrix.rowCirculant (Fin.cons 1 u)`. -/
def typeICirculantLike {R : Type*} [One R] {n : ℕ} (a : R) (u : Fin n → R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
    (Matrix.rowCirculant (Fin.cons 1 u))).submatrix (onePlusEquiv n).symm (onePlusEquiv n).symm

private lemma onePlusEquiv_symm_zero (n : ℕ) : (onePlusEquiv n).symm 0 = Sum.inl 0 := by
  apply (onePlusEquiv n).injective
  ext
  simp [onePlusEquiv]

private lemma onePlusEquiv_symm_succ (n : ℕ) (i : Fin (n + 1)) :
    (onePlusEquiv n).symm i.succ = Sum.inr i := by
  apply (onePlusEquiv n).injective
  ext
  simp [onePlusEquiv]

/-- Entry `(0, 0)` of `typeICirculantLike a u` is `a`. -/
@[simp]
theorem typeICirculantLike_zero_zero {R : Type*} [One R] {n : ℕ} (a : R) (u : Fin n → R) :
    typeICirculantLike a u 0 0 = a := by
  simp [typeICirculantLike, onePlusEquiv_symm_zero]

/-- Top-border entries `(0, j.succ)` of `typeICirculantLike a u` equal `1`. -/
@[simp]
theorem typeICirculantLike_zero_succ {R : Type*} [One R] {n : ℕ} (a : R) (u : Fin n → R)
    (j : Fin (n + 1)) :
    typeICirculantLike a u 0 j.succ = 1 := by
  simp [typeICirculantLike, onePlusEquiv_symm_zero, onePlusEquiv_symm_succ]

/-- Left-border entries `(i.succ, 0)` of `typeICirculantLike a u` equal `1`. -/
@[simp]
theorem typeICirculantLike_succ_zero {R : Type*} [One R] {n : ℕ} (a : R) (u : Fin n → R)
    (i : Fin (n + 1)) :
    typeICirculantLike a u i.succ 0 = 1 := by
  simp [typeICirculantLike, onePlusEquiv_symm_succ, onePlusEquiv_symm_zero]

/-- Lower-right block entries `(i.succ, j.succ)` of `typeICirculantLike a u` equal
`Matrix.rowCirculant (Fin.cons 1 u) i j`. -/
@[simp]
theorem typeICirculantLike_succ_succ {R : Type*} [One R] {n : ℕ} (a : R) (u : Fin n → R)
    (i j : Fin (n + 1)) :
    typeICirculantLike a u i.succ j.succ = Matrix.rowCirculant (Fin.cons 1 u) i j := by
  simp [typeICirculantLike, onePlusEquiv_symm_succ]

/-- Equivalence splitting `Fin n ⊕ Fin n` into `Fin (2 * n)`. -/
def doubleEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- A `2n × 2n` Type-II circulant-like matrix `TypeII(Circ(a_0, ..., a_{n-1}))`, formed from
`A = Matrix.rowCirculant a` as the `2 × 2` block matrix `[[A, A⁻¹], [A^3 + A, A]]`. -/
noncomputable def typeIICirculantLike {F : Type*} [Field F] {n : ℕ} (a : Fin n → F) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  let A := Matrix.rowCirculant a
  (Matrix.fromBlocks A A⁻¹ (A ^ 3 + A) A).submatrix (doubleEquiv n).symm (doubleEquiv n).symm

/-- Block form of `typeIICirculantLike a` under `doubleEquiv n`. -/
theorem typeIICirculantLike_submatrix {F : Type*} [Field F] {n : ℕ} (a : Fin n → F) :
    (typeIICirculantLike a).submatrix (doubleEquiv n) (doubleEquiv n) =
      Matrix.fromBlocks (Matrix.rowCirculant a) (Matrix.rowCirculant a)⁻¹
        ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) (Matrix.rowCirculant a) := by
  ext i j
  simp [typeIICirculantLike]

private lemma matrix_add_self_eq_zero {R : Type*} [Ring R] [CharP R 2] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (M i j)

/-- Over a field of characteristic `2`, every Type-II circulant-like matrix `TypeII(Circ(a))` with
nonsingular `A = Matrix.rowCirculant a` is involutory (`M * M = 1`). -/
theorem isInvolutory_typeIICirculantLike {F : Type*} [Field F] [CharP F 2] {n : ℕ}
    {a : Fin n → F} (hA : IsUnit (Matrix.rowCirculant a)) :
    IsInvolutory (typeIICirculantLike a) := by
  rw [isInvolutory_def]
  have hinv_mul : (Matrix.rowCirculant a)⁻¹ * Matrix.rowCirculant a = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hmul_inv : Matrix.rowCirculant a * (Matrix.rowCirculant a)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  apply Matrix.submatrix_injective (doubleEquiv n).surjective (doubleEquiv n).surjective
  dsimp only
  rw [Matrix.submatrix_mul (he₂ := (doubleEquiv n).bijective), typeIICirculantLike_submatrix,
    Matrix.fromBlocks_multiply]
  have h11 :
      Matrix.rowCirculant a * Matrix.rowCirculant a +
        (Matrix.rowCirculant a)⁻¹ * ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) = 1 := by
    have hpow :
        (Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a =
          Matrix.rowCirculant a * ((Matrix.rowCirculant a) ^ 2 + 1) := by
      rw [mul_add, ← pow_succ', mul_one]
    rw [hpow, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul, ← sq, ← add_assoc,
      matrix_add_self_eq_zero, zero_add]
  have h12 :
      Matrix.rowCirculant a * (Matrix.rowCirculant a)⁻¹ +
        (Matrix.rowCirculant a)⁻¹ * Matrix.rowCirculant a = 0 := by
    rw [hmul_inv, hinv_mul, matrix_add_self_eq_zero]
  have h21 : ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) * Matrix.rowCirculant a +
      Matrix.rowCirculant a * ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) = 0 := by
    have hcomm : ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) * Matrix.rowCirculant a =
        Matrix.rowCirculant a * ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) := by
      rw [add_mul, mul_add, ← pow_succ, ← pow_succ']
    rw [hcomm, matrix_add_self_eq_zero]
  have h22 :
      ((Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a) * (Matrix.rowCirculant a)⁻¹ +
        Matrix.rowCirculant a * Matrix.rowCirculant a = 1 := by
    have hpow :
        (Matrix.rowCirculant a) ^ 3 + Matrix.rowCirculant a =
          ((Matrix.rowCirculant a) ^ 2 + 1) * Matrix.rowCirculant a := by
      rw [add_mul, ← pow_succ, one_mul]
    rw [hpow, Matrix.mul_assoc, hmul_inv, Matrix.mul_one, ← sq, add_right_comm,
      matrix_add_self_eq_zero, zero_add]
  rw [h11, h12, h21, h22]
  ext (i | i) (j | j)
  · simp [doubleEquiv, Matrix.one_apply]
  · simp [doubleEquiv, Matrix.one_apply, Fin.ext_iff]
    omega
  · simp [doubleEquiv, Matrix.one_apply, Fin.ext_iff]
    omega
  · simp [doubleEquiv, Matrix.one_apply]

end CirculantLike

end Papers.arxiv_2310_00090
