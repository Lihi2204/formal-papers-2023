/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import PaperLib.LinearAlgebra.JordanNormalForm.Centralizer
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Simultaneous Similarity, Commuting Nilpotent Pairs, and TA Block Algebra

Core definitions and algebraic infrastructure for classifying indecomposable pairs `(A, B)` of
commuting nilpotent matrices over an arbitrary field `K` where `A` is similar to the direct sum
`J_m ⊕ J_n` of two nilpotent Jordan blocks with `m > n ≥ 1`:

1. **Matrix direct sums, simultaneous similarity, stabilizers, and indecomposability**:
   `directSum`, `AreSimilarPairs`, `IsCommutingNilpotentPair`, `nilpotentCommutator`,
   `stabilizerSubgroup`, `IsDecomposablePair`, `IsIndecomposablePair`, and `twoJordanBlock`.
2. **Short-form TA block parameterization (`shortFormMatrix`)**:
   explicit bijection between matrices commuting with `twoJordanBlock m n R` (`n ≤ m`) and
   quadruples `(a, b, c, d)` of diagonal coefficient sequences, together with the exact
   truncated Cauchy-product multiplication law `shortFormMatrix_mul`, nilpotency criterion
   `mem_nilpotentCommutator_twoJordanBlock_iff`, and invertibility criterion
   `isUnit_shortFormMatrix_iff`.

## Main declarations

* `Papers.arxiv_2305_00176.directSum`, `Papers.arxiv_2305_00176.AreSimilarPairs`,
  `Papers.arxiv_2305_00176.IsCommutingNilpotentPair`,
  `Papers.arxiv_2305_00176.nilpotentCommutator`,
  `Papers.arxiv_2305_00176.stabilizerSubgroup`,
  `Papers.arxiv_2305_00176.IsDecomposablePair`,
  `Papers.arxiv_2305_00176.IsIndecomposablePair`,
  `Papers.arxiv_2305_00176.twoJordanBlock`.
* `Papers.arxiv_2305_00176.shortFormMatrix`, `Papers.arxiv_2305_00176.coeffA`,
  `Papers.arxiv_2305_00176.coeffB`, `Papers.arxiv_2305_00176.coeffC`,
  `Papers.arxiv_2305_00176.coeffD`, `Papers.arxiv_2305_00176.polyMul`,
  `Papers.arxiv_2305_00176.polyShift`,
  `Papers.arxiv_2305_00176.commute_twoJordanBlock_iff`,
  `Papers.arxiv_2305_00176.shortFormMatrix_mul`,
  `Papers.arxiv_2305_00176.mem_nilpotentCommutator_twoJordanBlock_iff`,
  `Papers.arxiv_2305_00176.isUnit_shortFormMatrix_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.00176v1`):
* Section 1 (`main.tex:34-81`): simultaneous similarity, commuting nilpotent pairs, direct sums,
  decomposability, `Stab(A)`, `NilC(A)`, and Jordan blocks `J_n`.
* Section 2 (`main.tex:159-200`, Equations `(2)` and `(3)`):
  short-form representation of matrices commuting with `J_m ⊕ J_n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_00176

open Matrix

/-! ### 1. Matrix direct sums, simultaneous similarity, and indecomposability -/

section CoreDefinitions

/-- Direct sum `M ⊕ N` of square matrices `M` (`m × m`) and `N` (`n × n`), indexed by
`Fin (m + n)` via `finSumFinEquiv`. -/
@[expose] def directSum {m n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin m) (Fin m) R)
    (N : Matrix (Fin n) (Fin n) R) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

/-- Definitional expansion of `directSum`. -/
theorem directSum_def {m n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin m) (Fin m) R)
    (N : Matrix (Fin n) (Fin n) R) :
    directSum M N =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N) :=
  rfl

/-- Direct sum of identity matrices equals the identity matrix. -/
@[simp]
theorem directSum_one {m n : ℕ} {R : Type*} [Zero R] [One R] :
    directSum (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rw [directSum_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rcases hi_eq : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases hj_eq : finSumFinEquiv.symm j with j₁ | j₂
  · have hi : i = finSumFinEquiv (Sum.inl i₁) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
  · have hi : i = finSumFinEquiv (Sum.inl i₁) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Fin.ext_iff,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | (have := i₁.isLt; omega)
  · have hi : i = finSumFinEquiv (Sum.inr i₂) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Fin.ext_iff,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | (have := j₁.isLt; omega)
  · have hi : i = finSumFinEquiv (Sum.inr i₂) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- Direct sum of zero matrices equals the zero matrix. -/
@[simp]
theorem directSum_zero {m n : ℕ} {R : Type*} [Zero R] :
    directSum (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  rw [directSum_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp

/-- Direct sum is multiplicative. -/
@[simp]
theorem directSum_mul {m n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin m) (Fin m) R) (N₁ N₂ : Matrix (Fin n) (Fin n) R) :
    directSum M₁ N₁ * directSum M₂ N₂ = directSum (M₁ * M₂) (N₁ * N₂) := by
  simp [directSum_def, Matrix.fromBlocks_multiply]

/-- Two pairs `(A, B)` and `(C, D)` of `N × N` matrices are simultaneously similar if there is an
invertible matrix `X` with `X⁻¹ * A * X = C` and `X⁻¹ * B * X = D`. -/
@[expose] def AreSimilarPairs {N : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin N) (Fin N) R) : Prop :=
  ∃ X : (Matrix (Fin N) (Fin N) R)ˣ, X.inv * A * X.val = C ∧ X.inv * B * X.val = D

/-- Definitional expansion of `AreSimilarPairs`. -/
theorem areSimilarPairs_def {N : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin N) (Fin N) R) :
    AreSimilarPairs A B C D ↔
      ∃ X : (Matrix (Fin N) (Fin N) R)ˣ, X.inv * A * X.val = C ∧ X.inv * B * X.val = D :=
  Iff.rfl

/-- Reflexivity of simultaneous similarity. -/
theorem AreSimilarPairs.refl {N : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin N) (Fin N) R) : AreSimilarPairs A B A B :=
  ⟨1, by simp, by simp⟩

/-- Symmetry of simultaneous similarity. -/
theorem AreSimilarPairs.symm {N : ℕ} {R : Type*} [Semiring R]
    {A B C D : Matrix (Fin N) (Fin N) R} (h : AreSimilarPairs A B C D) :
    AreSimilarPairs C D A B := by
  obtain ⟨X, hA, hB⟩ := h
  refine ⟨X⁻¹, ?_, ?_⟩
  · change X.val * C * X.inv = A
    calc
      X.val * C * X.inv = X.val * (X.inv * A * X.val) * X.inv := by rw [← hA]
      _ = (X.val * X.inv) * A * (X.val * X.inv) := by simp [mul_assoc]
      _ = A := by simp
  · change X.val * D * X.inv = B
    calc
      X.val * D * X.inv = X.val * (X.inv * B * X.val) * X.inv := by rw [← hB]
      _ = (X.val * X.inv) * B * (X.val * X.inv) := by simp [mul_assoc]
      _ = B := by simp

/-- Transitivity of simultaneous similarity. -/
theorem AreSimilarPairs.trans {N : ℕ} {R : Type*} [Semiring R]
    {A B C D E F : Matrix (Fin N) (Fin N) R}
    (h₁ : AreSimilarPairs A B C D) (h₂ : AreSimilarPairs C D E F) :
    AreSimilarPairs A B E F := by
  obtain ⟨X, hXA, hXB⟩ := h₁
  obtain ⟨Y, hYC, hYD⟩ := h₂
  refine ⟨X * Y, ?_, ?_⟩
  · change Y.inv * X.inv * A * (X.val * Y.val) = E
    calc
      Y.inv * X.inv * A * (X.val * Y.val) = Y.inv * (X.inv * A * X.val) * Y.val := by
        simp [mul_assoc]
      _ = Y.inv * C * Y.val := by rw [hXA]
      _ = E := hYC
  · change Y.inv * X.inv * B * (X.val * Y.val) = F
    calc
      Y.inv * X.inv * B * (X.val * Y.val) = Y.inv * (X.inv * B * X.val) * Y.val := by
        simp [mul_assoc]
      _ = Y.inv * D * Y.val := by rw [hXB]
      _ = F := hYD

/-- Simultaneous similarity implies similarity of the first components. -/
theorem AreSimilarPairs.isSimilar_fst {N : ℕ} {R : Type*} [Semiring R]
    {A B C D : Matrix (Fin N) (Fin N) R} (h : AreSimilarPairs A B C D) :
    Matrix.IsSimilar A C := by
  obtain ⟨X, hA, _⟩ := h
  exact ⟨X⁻¹, hA⟩

/-- Simultaneous similarity implies similarity of the second components. -/
theorem AreSimilarPairs.isSimilar_snd {N : ℕ} {R : Type*} [Semiring R]
    {A B C D : Matrix (Fin N) (Fin N) R} (h : AreSimilarPairs A B C D) :
    Matrix.IsSimilar B D := by
  obtain ⟨X, _, hB⟩ := h
  exact ⟨X⁻¹, hB⟩

/-- A pair `(A, B)` of `N × N` matrices is a commuting nilpotent pair if `A * B = B * A`,
`A ^ N = 0`, and `B ^ N = 0`. -/
@[expose] def IsCommutingNilpotentPair {N : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin N) (Fin N) R) : Prop :=
  A * B = B * A ∧ A ^ N = 0 ∧ B ^ N = 0

/-- Definitional expansion of `IsCommutingNilpotentPair`. -/
theorem isCommutingNilpotentPair_def {N : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin N) (Fin N) R) :
    IsCommutingNilpotentPair A B ↔ A * B = B * A ∧ A ^ N = 0 ∧ B ^ N = 0 :=
  Iff.rfl

/-- Simultaneous similarity preserves the commuting nilpotent property. -/
theorem AreSimilarPairs.isCommutingNilpotentPair_iff {N : ℕ} {R : Type*} [Semiring R]
    {A B C D : Matrix (Fin N) (Fin N) R} (h : AreSimilarPairs A B C D) :
    IsCommutingNilpotentPair A B ↔ IsCommutingNilpotentPair C D := by
  suffices hfwd : ∀ {P Q U V : Matrix (Fin N) (Fin N) R},
      AreSimilarPairs P Q U V → IsCommutingNilpotentPair P Q → IsCommutingNilpotentPair U V from
    ⟨hfwd h, hfwd h.symm⟩
  rintro P Q U V ⟨X, rfl, rfl⟩ ⟨hcomm, hP, hQ⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      (X.inv * P * X.val) * (X.inv * Q * X.val) =
          X.inv * P * (X.val * X.inv) * Q * X.val := by simp [mul_assoc]
      _ = X.inv * (P * Q) * X.val := by simp [mul_assoc]
      _ = X.inv * (Q * P) * X.val := by rw [hcomm]
      _ = X.inv * Q * (X.val * X.inv) * P * X.val := by simp [mul_assoc]
      _ = (X.inv * Q * X.val) * (X.inv * P * X.val) := by simp [mul_assoc]
  · have hpow : ∀ t : ℕ, (X.inv * P * X.val) ^ t = X.inv * P ^ t * X.val := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        simp [mul_assoc]
    rw [hpow N, hP, Matrix.mul_zero, Matrix.zero_mul]
  · have hpow : ∀ t : ℕ, (X.inv * Q * X.val) ^ t = X.inv * Q ^ t * X.val := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        simp [mul_assoc]
    rw [hpow N, hQ, Matrix.mul_zero, Matrix.zero_mul]

/-- The nilpotent commutator `NilC(A)` of an `N × N` matrix `A`: all `N × N` matrices `B`
satisfying `B ^ N = 0` and `A * B = B * A`. -/
@[expose] def nilpotentCommutator {N : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin N) (Fin N) R) : Set (Matrix (Fin N) (Fin N) R) :=
  {B | B ^ N = 0 ∧ A * B = B * A}

/-- Membership characterization for `nilpotentCommutator`. -/
@[simp, grind =]
theorem mem_nilpotentCommutator_iff {N : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin N) (Fin N) R} :
    B ∈ nilpotentCommutator A ↔ B ^ N = 0 ∧ A * B = B * A :=
  Iff.rfl

/-- `B ∈ nilpotentCommutator A` together with `A ^ N = 0` is equivalent to
`IsCommutingNilpotentPair A B`. -/
theorem isCommutingNilpotentPair_iff_mem_nilpotentCommutator {N : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin N) (Fin N) R} (hA : A ^ N = 0) :
    IsCommutingNilpotentPair A B ↔ B ∈ nilpotentCommutator A :=
  ⟨fun h ↦ ⟨h.2.2, h.1⟩, fun h ↦ ⟨h.2, hA, h.1⟩⟩

/-- The stabilizer subgroup `Stab(A)` of `A` in `GL(N, R)`: units `X` satisfying
`X⁻¹ * A * X = A`. -/
@[expose] def stabilizerSubgroup {N : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin N) (Fin N) R) : Subgroup (Matrix (Fin N) (Fin N) R)ˣ where
  carrier := {X | X.inv * A * X.val = A}
  mul_mem' {X Y} hX hY := by
    change Y.inv * X.inv * A * (X.val * Y.val) = A
    calc
      Y.inv * X.inv * A * (X.val * Y.val) = Y.inv * (X.inv * A * X.val) * Y.val := by
        simp [mul_assoc]
      _ = Y.inv * A * Y.val := by rw [hX]
      _ = A := hY
  one_mem' := by simp
  inv_mem' {X} hX := by
    change X.val * A * X.inv = A
    calc
      X.val * A * X.inv = X.val * (X.inv * A * X.val) * X.inv := by nth_rw 1 [← hX]
      _ = (X.val * X.inv) * A * (X.val * X.inv) := by simp [mul_assoc]
      _ = A := by simp

/-- Membership characterization for `stabilizerSubgroup`. -/
@[simp, grind =]
theorem mem_stabilizerSubgroup_iff {N : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin N) (Fin N) R} {X : (Matrix (Fin N) (Fin N) R)ˣ} :
    X ∈ stabilizerSubgroup A ↔ X.inv * A * X.val = A :=
  Iff.rfl

/-- Elements of `stabilizerSubgroup A` commute with `A`. -/
theorem commute_of_mem_stabilizerSubgroup {N : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin N) (Fin N) R} {X : (Matrix (Fin N) (Fin N) R)ˣ}
    (hX : X ∈ stabilizerSubgroup A) : Commute A X.val := by
  rw [commute_iff_eq]
  calc
    A * X.val = (X.val * X.inv) * A * X.val := by simp
    _ = X.val * (X.inv * A * X.val) := by simp [mul_assoc]
    _ = X.val * A := by rw [hX]

/-- An invertible matrix commuting with `A` lies in `stabilizerSubgroup A`. -/
theorem mem_stabilizerSubgroup_of_commute {N : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin N) (Fin N) R} {X : (Matrix (Fin N) (Fin N) R)ˣ}
    (hcomm : Commute A X.val) : X ∈ stabilizerSubgroup A := by
  rw [mem_stabilizerSubgroup_iff]
  calc
    X.inv * A * X.val = X.inv * (A * X.val) := by simp [mul_assoc]
    _ = X.inv * (X.val * A) := by rw [hcomm.eq]
    _ = (X.inv * X.val) * A := by simp
    _ = A := by simp

/-- Conjugation by `X ∈ stabilizerSubgroup A` preserves `nilpotentCommutator A`. -/
theorem conj_mem_nilpotentCommutator {N : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin N) (Fin N) R} (hB : B ∈ nilpotentCommutator A)
    {X : (Matrix (Fin N) (Fin N) R)ˣ} (hX : X ∈ stabilizerSubgroup A) :
    X.inv * B * X.val ∈ nilpotentCommutator A := by
  rw [mem_nilpotentCommutator_iff] at hB ⊢
  refine ⟨?_, ?_⟩
  · have hpow : ∀ t : ℕ, (X.inv * B * X.val) ^ t = X.inv * B ^ t * X.val := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        simp [mul_assoc]
    rw [hpow N, hB.1, Matrix.mul_zero, Matrix.zero_mul]
  · calc
      A * (X.inv * B * X.val) = (X.inv * A * X.val) * (X.inv * B * X.val) := by
        nth_rw 1 [← hX]
      _ = X.inv * A * (X.val * X.inv) * B * X.val := by simp [mul_assoc]
      _ = X.inv * (A * B) * X.val := by simp [mul_assoc]
      _ = X.inv * (B * A) * X.val := by rw [hB.2]
      _ = X.inv * B * (X.val * X.inv) * A * X.val := by simp [mul_assoc]
      _ = (X.inv * B * X.val) * (X.inv * A * X.val) := by simp [mul_assoc]
      _ = (X.inv * B * X.val) * A := by rw [hX]

/-- Two pairs `(A, B)` and `(A, B')` with the same first component are simultaneously similar
if and only if `B'` lies in the `stabilizerSubgroup A`-orbit of `B`. -/
theorem areSimilarPairs_same_fst_iff {N : ℕ} {R : Type*} [Semiring R]
    (A B B' : Matrix (Fin N) (Fin N) R) :
    AreSimilarPairs A B A B' ↔ ∃ X ∈ stabilizerSubgroup A, X.inv * B * X.val = B' := by
  simp [AreSimilarPairs, stabilizerSubgroup]

/-- A pair `(A, B)` of `N × N` matrices is decomposable if it is simultaneously similar to a
non-trivial direct sum `(A₁ ⊕ A₂, B₁ ⊕ B₂)` with `0 < n₁`, `0 < n₂`, and `n₁ + n₂ = N`. -/
@[expose] def IsDecomposablePair {N : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin N) (Fin N) R) : Prop :=
  ∃ (n₁ n₂ : ℕ) (_ : 0 < n₁) (_ : 0 < n₂) (hsum : n₁ + n₂ = N)
    (A₁ B₁ : Matrix (Fin n₁) (Fin n₁) R) (A₂ B₂ : Matrix (Fin n₂) (Fin n₂) R),
    AreSimilarPairs A B
      (Matrix.reindex (finCongr hsum) (finCongr hsum) (directSum A₁ A₂))
      (Matrix.reindex (finCongr hsum) (finCongr hsum) (directSum B₁ B₂))

/-- A pair `(A, B)` of `N × N` matrices is indecomposable if it is not decomposable. -/
@[expose] def IsIndecomposablePair {N : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin N) (Fin N) R) : Prop :=
  ¬ IsDecomposablePair A B

/-- Simultaneous similarity preserves decomposability. -/
theorem AreSimilarPairs.isDecomposablePair_iff {N : ℕ} {R : Type*} [Semiring R]
    {A B C D : Matrix (Fin N) (Fin N) R} (h : AreSimilarPairs A B C D) :
    IsDecomposablePair A B ↔ IsDecomposablePair C D := by
  constructor
  · rintro ⟨n₁, n₂, h₁, h₂, hsum, A₁, B₁, A₂, B₂, hsim⟩
    exact ⟨n₁, n₂, h₁, h₂, hsum, A₁, B₁, A₂, B₂, h.symm.trans hsim⟩
  · rintro ⟨n₁, n₂, h₁, h₂, hsum, A₁, B₁, A₂, B₂, hsim⟩
    exact ⟨n₁, n₂, h₁, h₂, hsum, A₁, B₁, A₂, B₂, h.trans hsim⟩

/-- Simultaneous similarity preserves indecomposability. -/
theorem AreSimilarPairs.isIndecomposablePair_iff {N : ℕ} {R : Type*} [Semiring R]
    {A B C D : Matrix (Fin N) (Fin N) R} (h : AreSimilarPairs A B C D) :
    IsIndecomposablePair A B ↔ IsIndecomposablePair C D :=
  not_congr h.isDecomposablePair_iff

/-- Any block-diagonal pair `(directSum A₁ A₂, directSum B₁ B₂)` with `0 < m` and `0 < n` is
decomposable. -/
theorem isDecomposablePair_directSum {m n : ℕ} {R : Type*} [Semiring R]
    (hm : 0 < m) (hn : 0 < n)
    (A₁ B₁ : Matrix (Fin m) (Fin m) R) (A₂ B₂ : Matrix (Fin n) (Fin n) R) :
    IsDecomposablePair (directSum A₁ A₂) (directSum B₁ B₂) := by
  refine ⟨m, n, hm, hn, rfl, A₁, B₁, A₂, B₂, ?_⟩
  simpa using AreSimilarPairs.refl (directSum A₁ A₂) (directSum B₁ B₂)

/-- The direct sum `J_m ⊕ J_n` of two nilpotent upper Jordan blocks of sizes `m` and `n`. -/
@[expose] def twoJordanBlock (m n : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  directSum (Matrix.upperJordanBlock m 0) (Matrix.upperJordanBlock n 0)

/-- Definitional expansion of `twoJordanBlock`. -/
theorem twoJordanBlock_def (m n : ℕ) (R : Type*) [Semiring R] :
    twoJordanBlock m n R =
      directSum (Matrix.upperJordanBlock m 0) (Matrix.upperJordanBlock n 0) :=
  rfl

/-- `twoJordanBlock m n R` is nilpotent of exponent `max m n` (and in particular `m + n`). -/
theorem twoJordanBlock_pow_eq_zero {m n k : ℕ} {R : Type*} [Semiring R]
    (hm : m ≤ k) (hn : n ≤ k) :
    (twoJordanBlock m n R) ^ k = 0 := by
  have hpow : ∀ t : ℕ, (twoJordanBlock m n R) ^ t =
      directSum ((Matrix.upperJordanBlock m (0 : R)) ^ t)
        ((Matrix.upperJordanBlock n (0 : R)) ^ t) := by
    intro t
    induction t with
    | zero => simp [twoJordanBlock_def]
    | succ d ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, twoJordanBlock_def, directSum_mul]
  have hJm : (Matrix.upperJordanBlock m (0 : R)) ^ k = 0 := by
    ext i j
    rw [Matrix.upperJordanBlock_pow_apply]
    split_ifs with hij
    · have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
      have hj : (j : ℕ) < m := j.isLt
      have hne : k - ((j : ℕ) - (i : ℕ)) ≠ 0 := by omega
      simp [hne]
    · rfl
  have hJn : (Matrix.upperJordanBlock n (0 : R)) ^ k = 0 := by
    ext i j
    rw [Matrix.upperJordanBlock_pow_apply]
    split_ifs with hij
    · have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
      have hj : (j : ℕ) < n := j.isLt
      have hne : k - ((j : ℕ) - (i : ℕ)) ≠ 0 := by omega
      simp [hne]
    · rfl
  rw [hpow k, hJm, hJn, directSum_zero]

end CoreDefinitions

/-! ### 2. Short-form TA block parameterization and polynomial multiplication algebra -/

section ShortFormAlgebra

/-- Truncated Cauchy product of coefficient sequences `p q : ℕ → R`. -/
@[expose] def polyMul {R : Type*} [Semiring R] (p q : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), p i * q (k - i)

/-- Definitional expansion of `polyMul`. -/
theorem polyMul_def {R : Type*} [Semiring R] (p q : ℕ → R) (k : ℕ) :
    polyMul p q k = ∑ i ∈ Finset.range (k + 1), p i * q (k - i) :=
  rfl

/-- Right shift `t^s * p(t)` on coefficient sequences `p : ℕ → R`. -/
@[expose] def polyShift {R : Type*} [Zero R] (s : ℕ) (p : ℕ → R) (k : ℕ) : R :=
  if s ≤ k then p (k - s) else 0

/-- Evaluation of `polyShift`. -/
@[simp, grind =]
theorem polyShift_apply {R : Type*} [Zero R] (s : ℕ) (p : ℕ → R) (k : ℕ) :
    polyShift s p k = if s ≤ k then p (k - s) else 0 :=
  rfl

/-- Construct the `(m + n) × (m + n)` block TA-matrix (for `n ≤ m`, `s = m - n`) from the
four diagonal coefficient sequences `a, b, c, d : ℕ → R` representing rows `0` and `m`
(Equation `(3)` of the paper). -/
@[expose] def shortFormMatrix (m n : ℕ) {R : Type*} [Zero R] (a b c d : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      (Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) ≤ (j : ℕ) then a ((j : ℕ) - (i : ℕ)) else 0)
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) ≤ (j : ℕ) then b ((j : ℕ) - (i : ℕ)) else 0)
      (Matrix.of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) + (m - n) ≤ (j : ℕ) then c ((j : ℕ) - (i : ℕ) - (m - n)) else 0)
      (Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) ≤ (j : ℕ) then d ((j : ℕ) - (i : ℕ)) else 0))

/-- Definitional expansion of `shortFormMatrix`. -/
theorem shortFormMatrix_def (m n : ℕ) {R : Type*} [Zero R] (a b c d : ℕ → R) :
    shortFormMatrix m n a b c d =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (Matrix.of fun (i j : Fin m) ↦ if (i : ℕ) ≤ (j : ℕ) then a ((j : ℕ) - (i : ℕ)) else 0)
          (Matrix.of fun (i : Fin m) (j : Fin n) ↦
            if (i : ℕ) ≤ (j : ℕ) then b ((j : ℕ) - (i : ℕ)) else 0)
          (Matrix.of fun (i : Fin n) (j : Fin m) ↦
            if (i : ℕ) + (m - n) ≤ (j : ℕ) then c ((j : ℕ) - (i : ℕ) - (m - n)) else 0)
          (Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) ≤ (j : ℕ) then d ((j : ℕ) - (i : ℕ)) else 0)) :=
  rfl

/-- Extract the `k`-th upper-left diagonal coefficient `a_k` (`0 ≤ k < m`) of an `(m + n) × (m + n)`
matrix `B`. -/
@[expose] def coeffA {m n : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) : R :=
  if hk : k < m then
    B (finSumFinEquiv (Sum.inl ⟨0, Nat.zero_lt_of_lt hk⟩)) (finSumFinEquiv (Sum.inl ⟨k, hk⟩))
  else 0

/-- Definitional expansion of `coeffA`. -/
theorem coeffA_def {m n : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) :
    coeffA B k =
      if hk : k < m then
        B (finSumFinEquiv (Sum.inl ⟨0, Nat.zero_lt_of_lt hk⟩)) (finSumFinEquiv (Sum.inl ⟨k, hk⟩))
      else 0 :=
  rfl

/-- Extract the `k`-th upper-right diagonal coefficient `b_k` (`0 ≤ k < n`) of an
`(m + n) × (m + n)` matrix `B`. -/
@[expose] def coeffB {m n : ℕ} {R : Type*} [Zero R] (hnm : n ≤ m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) : R :=
  if hk : k < n then
    B (finSumFinEquiv (Sum.inl ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hk) hnm⟩))
      (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
  else 0

/-- Definitional expansion of `coeffB`. -/
theorem coeffB_def {m n : ℕ} {R : Type*} [Zero R] (hnm : n ≤ m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) :
    coeffB hnm B k =
      if hk : k < n then
        B (finSumFinEquiv (Sum.inl ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hk) hnm⟩))
          (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
      else 0 :=
  rfl

/-- Extract the `k`-th lower-left diagonal coefficient `c_k` (`0 ≤ k < n`) of an `(m + n) × (m + n)`
matrix `B` when `n ≤ m`. -/
@[expose] def coeffC {m n : ℕ} {R : Type*} [Zero R] (hnm : n ≤ m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) : R :=
  if hk : k < n then
    B (finSumFinEquiv (Sum.inr ⟨0, Nat.zero_lt_of_lt hk⟩))
      (finSumFinEquiv (Sum.inl ⟨(m - n) + k, by omega⟩))
  else 0

/-- Definitional expansion of `coeffC`. -/
theorem coeffC_def {m n : ℕ} {R : Type*} [Zero R] (hnm : n ≤ m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) :
    coeffC hnm B k =
      if hk : k < n then
        B (finSumFinEquiv (Sum.inr ⟨0, Nat.zero_lt_of_lt hk⟩))
          (finSumFinEquiv (Sum.inl ⟨(m - n) + k, by omega⟩))
      else 0 :=
  rfl

/-- Extract the `k`-th lower-right diagonal coefficient `d_k` (`0 ≤ k < n`) of an
`(m + n) × (m + n)` matrix `B`. -/
@[expose] def coeffD {m n : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) : R :=
  if hk : k < n then
    B (finSumFinEquiv (Sum.inr ⟨0, Nat.zero_lt_of_lt hk⟩)) (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
  else 0

/-- Definitional expansion of `coeffD`. -/
theorem coeffD_def {m n : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) (k : ℕ) :
    coeffD B k =
      if hk : k < n then
        B (finSumFinEquiv (Sum.inr ⟨0, Nat.zero_lt_of_lt hk⟩)) (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
      else 0 :=
  rfl

/-- `coeffA` of `shortFormMatrix m n a b c d` recovers `a k` for `k < m`. -/
@[simp]
theorem coeffA_shortFormMatrix {m n : ℕ} {R : Type*} [Zero R]
    (a b c d : ℕ → R) {k : ℕ} (hk : k < m) :
    coeffA (shortFormMatrix m n a b c d) k = a k := by
  rw [coeffA]
  split_ifs
  rw [shortFormMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

/-- `coeffB` of `shortFormMatrix m n a b c d` recovers `b k` for `k < n` (`n ≤ m`). -/
@[simp]
theorem coeffB_shortFormMatrix {m n : ℕ} {R : Type*} [Zero R] (hnm : n ≤ m)
    (a b c d : ℕ → R) {k : ℕ} (hk : k < n) :
    coeffB hnm (shortFormMatrix m n a b c d) k = b k := by
  rw [coeffB]
  split_ifs
  rw [shortFormMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

/-- `coeffC` of `shortFormMatrix m n a b c d` recovers `c k` for `k < n` (`n ≤ m`). -/
@[simp]
theorem coeffC_shortFormMatrix {m n : ℕ} {R : Type*} [Zero R] (hnm : n ≤ m)
    (a b c d : ℕ → R) {k : ℕ} (hk : k < n) :
    coeffC hnm (shortFormMatrix m n a b c d) k = c k := by
  rw [coeffC]
  split_ifs
  rw [shortFormMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

/-- `coeffD` of `shortFormMatrix m n a b c d` recovers `d k` for `k < n`. -/
@[simp]
theorem coeffD_shortFormMatrix {m n : ℕ} {R : Type*} [Zero R]
    (a b c d : ℕ → R) {k : ℕ} (hk : k < n) :
    coeffD (shortFormMatrix m n a b c d) k = d k := by
  rw [coeffD]
  split_ifs
  rw [shortFormMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

/-- Two `shortFormMatrix` representations with matching coefficients on `< m` (for `a`) and `< n`
(for `b, c, d`) are equal. -/
theorem shortFormMatrix_congr {m n : ℕ} {R : Type*} [Zero R]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ → R}
    (ha : ∀ k < m, a₁ k = a₂ k) (hb : ∀ k < n, b₁ k = b₂ k)
    (hc : ∀ k < n, c₁ k = c₂ k) (hd : ∀ k < n, d₁ k = d₂ k) :
    shortFormMatrix m n a₁ b₁ c₁ d₁ = shortFormMatrix m n a₂ b₂ c₂ d₂ := by
  ext i j
  rw [shortFormMatrix, shortFormMatrix, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    split_ifs with hij
    · exact ha _ (by have := j₁.isLt; omega)
    · rfl
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    split_ifs with hij
    · exact hb _ (by have := j₂.isLt; omega)
    · rfl
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    split_ifs with hij
    · exact hc _ (by have := j₁.isLt; omega)
    · rfl
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    split_ifs with hij
    · exact hd _ (by have := j₂.isLt; omega)
    · rfl

/-- **Commutant characterization for `J_m ⊕ J_n`.** When `n ≤ m`, an `(m + n) × (m + n)` matrix
`B` commutes with `twoJordanBlock m n R` if and only if `B` is in short form
`shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B)`. -/
theorem commute_twoJordanBlock_iff {m n : ℕ} {R : Type*} [Semiring R] (hnm : n ≤ m)
    (B : Matrix (Fin (m + n)) (Fin (m + n)) R) :
    Commute (twoJordanBlock m n R) B ↔
      B = shortFormMatrix m n (coeffA B) (coeffB hnm B) (coeffC hnm B) (coeffD B) := by
  let B₁₁ : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦
    B (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  let B₁₂ : Matrix (Fin m) (Fin n) R := Matrix.of fun i j ↦
    B (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j))
  let B₂₁ : Matrix (Fin n) (Fin m) R := Matrix.of fun i j ↦
    B (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))
  let B₂₂ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
    B (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  have hB_eq : B = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases heq_i : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases heq_j : finSumFinEquiv.symm j with j₁ | j₂
    · have hi : i = finSumFinEquiv (Sum.inl i₁) := finSumFinEquiv.symm_apply_eq.mp heq_i
      have hj : j = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp heq_j
      simp [B₁₁, hi, hj]
    · have hi : i = finSumFinEquiv (Sum.inl i₁) := finSumFinEquiv.symm_apply_eq.mp heq_i
      have hj : j = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp heq_j
      simp [B₁₂, hi, hj]
    · have hi : i = finSumFinEquiv (Sum.inr i₂) := finSumFinEquiv.symm_apply_eq.mp heq_i
      have hj : j = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp heq_j
      simp [B₂₁, hi, hj]
    · have hi : i = finSumFinEquiv (Sum.inr i₂) := finSumFinEquiv.symm_apply_eq.mp heq_i
      have hj : j = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp heq_j
      simp [B₂₂, hi, hj]
  have hreindex_mul (M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
      Matrix.reindex finSumFinEquiv finSumFinEquiv M *
        Matrix.reindex finSumFinEquiv finSumFinEquiv N =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Equiv.sum_comp finSumFinEquiv.symm
      (fun x ↦ M (finSumFinEquiv.symm a) x * N x (finSumFinEquiv.symm b))
  rw [commute_iff_eq]
  constructor
  · intro hcomm
    have hblock :
        Matrix.fromBlocks (upperJordanBlock m (0 : R)) 0 0 (upperJordanBlock n (0 : R)) *
          Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
        Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ *
          Matrix.fromBlocks (upperJordanBlock m (0 : R)) 0 0 (upperJordanBlock n (0 : R)) := by
      have hre := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) hcomm
      rw [twoJordanBlock_def, directSum_def, hB_eq, hreindex_mul, hreindex_mul] at hre
      simpa using hre
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hblock
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hblock
    have hblock_ij := congrFun₂ hblock
    have h₁₁ : B₁₁.IsTAMatrix :=
      (Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix B₁₁).mp
        (by ext i j; simpa using hblock_ij (Sum.inl i) (Sum.inl j))
    have h₁₂ : B₁₂.IsTAMatrix :=
      (Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix B₁₂).mp
        (by ext i j; simpa using hblock_ij (Sum.inl i) (Sum.inr j))
    have h₂₁ : B₂₁.IsTAMatrix :=
      (Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix B₂₁).mp
        (by ext i j; simpa using hblock_ij (Sum.inr i) (Sum.inl j))
    have h₂₂ : B₂₂.IsTAMatrix :=
      (Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix B₂₂).mp
        (by ext i j; simpa using hblock_ij (Sum.inr i) (Sum.inr j))
    nth_rw 1 [hB_eq]
    rw [shortFormMatrix]
    congr 1
    ext (i₁ | i₂) (j₁ | j₂)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, coeffA]
      split_ifs with hij hd
      · change B₁₁ i₁ j₁ = B₁₁ ⟨0, Nat.zero_lt_of_lt hd⟩ ⟨(j₁ : ℕ) - (i₁ : ℕ), hd⟩
        apply h₁₁.eq_of_armLength_eq
        simp only [Matrix.armLength_self]
        omega
      · have hj : (j₁ : ℕ) < m := j₁.isLt
        omega
      · apply h₁₁.eq_zero_of_armLength_lt_zero
        simp only [Matrix.armLength_self]
        omega
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, coeffB]
      split_ifs with hij hd
      · change B₁₂ i₁ j₂ =
          B₁₂ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hd) hnm⟩ ⟨(j₂ : ℕ) - (i₁ : ℕ), hd⟩
        apply h₁₂.eq_of_armLength_eq
        rw [Matrix.armLength_of_ge hnm, Matrix.armLength_of_ge hnm]
        dsimp only
        omega
      · have hj : (j₂ : ℕ) < n := j₂.isLt
        omega
      · apply h₁₂.eq_zero_of_armLength_lt_zero
        rw [Matrix.armLength_of_ge hnm]
        omega
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, coeffC]
      by_cases hmn : n < m
      · split_ifs with hij hd
        · change B₂₁ i₂ j₁ =
            B₂₁ ⟨0, Nat.zero_lt_of_lt hd⟩ ⟨(m - n) + ((j₁ : ℕ) - (i₂ : ℕ) - (m - n)), by omega⟩
          apply h₂₁.eq_of_armLength_eq
          rw [Matrix.armLength_of_lt hmn, Matrix.armLength_of_lt hmn]
          dsimp only
          omega
        · have hj : (j₁ : ℕ) < m := j₁.isLt
          omega
        · apply h₂₁.eq_zero_of_armLength_lt_zero
          rw [Matrix.armLength_of_lt hmn]
          omega
      · have heq : n = m := by omega
        subst heq
        simp only [Nat.sub_self, add_zero, zero_add, Nat.sub_zero]
        split_ifs with hij hd
        · change B₂₁ i₂ j₁ = B₂₁ ⟨0, Nat.zero_lt_of_lt hd⟩ ⟨(j₁ : ℕ) - (i₂ : ℕ), hd⟩
          apply h₂₁.eq_of_armLength_eq
          simp only [Matrix.armLength_self]
          omega
        · have hj : (j₁ : ℕ) < n := j₁.isLt
          omega
        · change B₂₁ i₂ j₁ = 0
          apply h₂₁.eq_zero_of_armLength_lt_zero
          simp only [Matrix.armLength_self]
          omega
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, coeffD]
      split_ifs with hij hd
      · change B₂₂ i₂ j₂ = B₂₂ ⟨0, Nat.zero_lt_of_lt hd⟩ ⟨(j₂ : ℕ) - (i₂ : ℕ), hd⟩
        apply h₂₂.eq_of_armLength_eq
        simp only [Matrix.armLength_self]
        omega
      · have hj : (j₂ : ℕ) < n := j₂.isLt
        omega
      · apply h₂₂.eq_zero_of_armLength_lt_zero
        simp only [Matrix.armLength_self]
        omega
  · intro hsf
    rw [hsf, twoJordanBlock_def, directSum_def, shortFormMatrix, hreindex_mul, hreindex_mul]
    congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix]
      refine ⟨fun i j k l hkl ↦ ?_, fun i j hlt ↦ ?_⟩
      · simp only [Matrix.armLength_self] at hkl
        simp only [Matrix.of_apply]
        split_ifs with hij hkl' hkl' <;> first | rfl | omega | (congr 1; omega)
      · simp only [Matrix.armLength_self] at hlt
        simp only [Matrix.of_apply]
        split_ifs <;> first | rfl | omega
    · rw [Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix]
      refine ⟨fun i j k l hkl ↦ ?_, fun i j hlt ↦ ?_⟩
      · simp only [Matrix.armLength_of_ge hnm] at hkl
        simp only [Matrix.of_apply]
        split_ifs with hij hkl' hkl' <;> first | rfl | omega | (congr 1; omega)
      · simp only [Matrix.armLength_of_ge hnm] at hlt
        simp only [Matrix.of_apply]
        split_ifs <;> first | rfl | omega
    · rw [Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix]
      refine ⟨fun i j k l hkl ↦ ?_, fun i j hlt ↦ ?_⟩
      · by_cases hmn : n < m
        · simp only [Matrix.armLength_of_lt hmn] at hkl
          simp only [Matrix.of_apply]
          split_ifs with hij hkl' hkl' <;> first | rfl | omega | (congr 1; omega)
        · have heq : n = m := by omega
          subst heq
          simp only [Matrix.armLength_self] at hkl
          simp only [Matrix.of_apply, Nat.sub_self, add_zero]
          split_ifs with hij hkl' hkl' <;> first | rfl | omega | (congr 1; omega)
      · by_cases hmn : n < m
        · simp only [Matrix.armLength_of_lt hmn] at hlt
          simp only [Matrix.of_apply]
          split_ifs <;> first | rfl | omega
        · have heq : n = m := by omega
          subst heq
          simp only [Matrix.armLength_self] at hlt
          simp only [Matrix.of_apply, Nat.sub_self, add_zero]
          split_ifs <;> first | rfl | omega
    · rw [Matrix.upperJordanBlock_zero_mul_eq_mul_iff_isTAMatrix]
      refine ⟨fun i j k l hkl ↦ ?_, fun i j hlt ↦ ?_⟩
      · simp only [Matrix.armLength_self] at hkl
        simp only [Matrix.of_apply]
        split_ifs with hij hkl' hkl' <;> first | rfl | omega | (congr 1; omega)
      · simp only [Matrix.armLength_self] at hlt
        simp only [Matrix.of_apply]
        split_ifs <;> first | rfl | omega

/-- The identity matrix `1` in short-form coordinates. -/
theorem shortFormMatrix_one (m n : ℕ) (R : Type*) [Semiring R] :
    shortFormMatrix m n (fun k ↦ if k = 0 then (1 : R) else 0) 0 0
      (fun k ↦ if k = 0 then (1 : R) else 0) = 1 := by
  ext i j
  rw [shortFormMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hi_eq : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases hj_eq : finSumFinEquiv.symm j with j₁ | j₂
  · have hi : i = finSumFinEquiv (Sum.inl i₁) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    split_ifs <;>
      first | rfl | exact absurd (Fin.ext (by omega)) ‹_› | (have := congrArg Fin.val ‹_›; omega)
  · have hi : i = finSumFinEquiv (Sum.inl i₁) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | (have := i₁.isLt; omega)
  · have hi : i = finSumFinEquiv (Sum.inr i₂) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inl j₁) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | (have := j₁.isLt; omega)
  · have hi : i = finSumFinEquiv (Sum.inr i₂) := finSumFinEquiv.symm_apply_eq.mp hi_eq
    have hj : j = finSumFinEquiv (Sum.inr j₂) := finSumFinEquiv.symm_apply_eq.mp hj_eq
    subst hi hj
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
    split_ifs <;>
      first | rfl | exact absurd (Fin.ext (by omega)) ‹_› | (have := congrArg Fin.val ‹_›; omega)

private def shiftedBlock (k₁ k₂ s : ℕ) {R : Type*} [Zero R] (p : ℕ → R) :
    Matrix (Fin k₁) (Fin k₂) R :=
  Matrix.of fun (i : Fin k₁) (j : Fin k₂) ↦
    if (i : ℕ) + s ≤ (j : ℕ) then p ((j : ℕ) - (i : ℕ) - s) else 0

private theorem shiftedBlock_mul_apply {k₁ k₂ k₃ s₁ s₂ : ℕ} {R : Type*} [Semiring R]
    (p q : ℕ → R) (i : Fin k₁) (j : Fin k₃)
    (hbnd : ∀ d : ℕ, (i : ℕ) + s₁ + d + s₂ ≤ (j : ℕ) → (i : ℕ) + s₁ + d < k₂) :
    (shiftedBlock k₁ k₂ s₁ p * shiftedBlock k₂ k₃ s₂ q) i j =
      if (i : ℕ) + (s₁ + s₂) ≤ (j : ℕ) then
        polyMul p q ((j : ℕ) - (i : ℕ) - (s₁ + s₂))
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hij
  · rw [polyMul]
    have hfilt :
        ∑ l : Fin k₂, shiftedBlock k₁ k₂ s₁ p i l * shiftedBlock k₂ k₃ s₂ q l j =
          ∑ l ∈ Finset.univ.filter (fun l : Fin k₂ ↦
              (i : ℕ) + s₁ ≤ (l : ℕ) ∧ (l : ℕ) + s₂ ≤ (j : ℕ)),
            shiftedBlock k₁ k₂ s₁ p i l * shiftedBlock k₂ k₃ s₂ q l j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [shiftedBlock, Matrix.of_apply]
      by_cases h1 : (i : ℕ) + s₁ ≤ (l : ℕ) <;>
        by_cases h2 : (l : ℕ) + s₂ ≤ (j : ℕ) <;> simp [h1, h2]
    rw [hfilt]
    symm
    refine Finset.sum_bij
      (fun (d : ℕ) (hd : d ∈ Finset.range ((j : ℕ) - (i : ℕ) - (s₁ + s₂) + 1)) ↦
        (⟨(i : ℕ) + s₁ + d, hbnd d (by
          have hd' := Finset.mem_range.mp hd
          omega)⟩ : Fin k₂))
      ?_ ?_ ?_ ?_
    · intro d hd
      have hd' := Finset.mem_range.mp hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro d₁ _ d₂ _ h
      have hv := congrArg Fin.val h
      simp only at hv
      omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      refine ⟨(l : ℕ) - ((i : ℕ) + s₁), Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      dsimp only
      omega
    · intro d hd
      have hd' : d ≤ (j : ℕ) - (i : ℕ) - (s₁ + s₂) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have h1 : (i : ℕ) + s₁ ≤ (i : ℕ) + s₁ + d := by omega
      have h2 : (i : ℕ) + s₁ + d + s₂ ≤ (j : ℕ) := by omega
      dsimp only [shiftedBlock, Matrix.of_apply]
      simp only [h1, h2, ↓reduceIte]
      congr 1 <;> congr 1 <;> omega
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    dsimp only [shiftedBlock, Matrix.of_apply]
    split_ifs <;> first | simp | omega

/-- **Exact 2×2 polynomial multiplication law in `Stab(J_m ⊕ J_n)` / `Comm(J_m ⊕ J_n)`.**
For `n ≤ m` and `s = m - n`, multiplying two short-form matrices corresponds to 2×2
truncated polynomial matrix multiplication with off-diagonal coupling `t ^ s`. -/
theorem shortFormMatrix_mul {m n : ℕ} {R : Type*} [Semiring R] (hnm : n ≤ m)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ → R) :
    shortFormMatrix m n a₁ b₁ c₁ d₁ * shortFormMatrix m n a₂ b₂ c₂ d₂ =
      shortFormMatrix m n
        (fun k ↦ polyMul a₁ a₂ k + polyShift (m - n) (polyMul b₁ c₂) k)
        (fun k ↦ polyMul a₁ b₂ k + polyMul b₁ d₂ k)
        (fun k ↦ polyMul c₁ a₂ k + polyMul d₁ c₂ k)
        (fun k ↦ polyShift (m - n) (polyMul c₁ b₂) k + polyMul d₁ d₂ k) := by
  have hsf_eq (a b c d : ℕ → R) :
      shortFormMatrix m n a b c d =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks
            (shiftedBlock m m 0 a) (shiftedBlock m n 0 b)
            (shiftedBlock n m (m - n) c) (shiftedBlock n n 0 d)) := by
    rw [shortFormMatrix]
    congr 1
  have hreindex_mul (M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
      Matrix.reindex finSumFinEquiv finSumFinEquiv M *
        Matrix.reindex finSumFinEquiv finSumFinEquiv N =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Equiv.sum_comp finSumFinEquiv.symm
      (fun x ↦ M (finSumFinEquiv.symm a) x * N x (finSumFinEquiv.symm b))
  rw [hsf_eq a₁ b₁ c₁ d₁, hsf_eq a₂ b₂ c₂ d₂, hsf_eq, hreindex_mul, Matrix.fromBlocks_multiply]
  congr 1
  ext (i₁ | i₂) (j₁ | j₂)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply]
    rw [shiftedBlock_mul_apply a₁ a₂ i₁ j₁ (fun d hd ↦ by have := j₁.isLt; omega),
      shiftedBlock_mul_apply b₁ c₂ i₁ j₁ (fun d hd ↦ by have := j₁.isLt; omega)]
    dsimp only [shiftedBlock, Matrix.of_apply]
    simp only [Nat.add_zero, Nat.zero_add, polyShift_apply]
    by_cases hij : (i₁ : ℕ) ≤ (j₁ : ℕ)
    · by_cases hsl : m - n ≤ (j₁ : ℕ) - (i₁ : ℕ)
      · have hs : (i₁ : ℕ) + (m - n) ≤ (j₁ : ℕ) := by omega
        simp [hij, hsl, hs]
      · have hs : ¬ ((i₁ : ℕ) + (m - n) ≤ (j₁ : ℕ)) := by omega
        simp [hij, hsl, hs]
    · have hs : ¬ ((i₁ : ℕ) + (m - n) ≤ (j₁ : ℕ)) := by omega
      simp [hij, hs]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply]
    rw [shiftedBlock_mul_apply a₁ b₂ i₁ j₂ (fun d hd ↦ by have := j₂.isLt; omega),
      shiftedBlock_mul_apply b₁ d₂ i₁ j₂ (fun d hd ↦ by have := j₂.isLt; omega)]
    dsimp only [shiftedBlock, Matrix.of_apply]
    simp only [Nat.add_zero]
    by_cases hij : (i₁ : ℕ) ≤ (j₂ : ℕ)
    · simp [hij]
    · simp [hij]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply]
    rw [shiftedBlock_mul_apply c₁ a₂ i₂ j₁ (fun d hd ↦ by have := j₁.isLt; omega),
      shiftedBlock_mul_apply d₁ c₂ i₂ j₁ (fun d hd ↦ by have := j₁.isLt; omega)]
    dsimp only [shiftedBlock, Matrix.of_apply]
    simp only [Nat.add_zero, Nat.zero_add]
    by_cases hij : (i₂ : ℕ) + (m - n) ≤ (j₁ : ℕ)
    · simp [hij]
    · simp [hij]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply]
    rw [shiftedBlock_mul_apply c₁ b₂ i₂ j₂ (fun d hd ↦ by have := j₂.isLt; omega),
      shiftedBlock_mul_apply d₁ d₂ i₂ j₂ (fun d hd ↦ by have := j₂.isLt; omega)]
    dsimp only [shiftedBlock, Matrix.of_apply]
    simp only [Nat.add_zero, polyShift_apply]
    by_cases hij : (i₂ : ℕ) ≤ (j₂ : ℕ)
    · by_cases hsl : m - n ≤ (j₂ : ℕ) - (i₂ : ℕ)
      · have hs : (i₂ : ℕ) + (m - n) ≤ (j₂ : ℕ) := by omega
        simp [hij, hsl, hs]
      · have hs : ¬ ((i₂ : ℕ) + (m - n) ≤ (j₂ : ℕ)) := by omega
        simp [hij, hsl, hs]
    · have hs : ¬ ((i₂ : ℕ) + (m - n) ≤ (j₂ : ℕ)) := by omega
      simp [hij, hs]

private theorem polyMul_eq_zero_of_lt {R : Type*} [Semiring R] {p q : ℕ → R} (u v : ℕ) {k : ℕ}
    (hp : ∀ i < u, p i = 0) (hq : ∀ i < v, q i = 0) (hk : k < u + v) :
    polyMul p q k = 0 := by
  rw [polyMul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hiu : i < u
  · rw [hp i hiu, zero_mul]
  · rw [hq (k - i) (by omega), mul_zero]

private theorem shortFormMatrix_pow_two_mul_vanish {m n : ℕ} {R : Type*} [Semiring R]
    (hmn : n < m) {a b c d : ℕ → R} (ha0 : a 0 = 0) (hd0 : d 0 = 0) (t : ℕ) :
    ∃ a' b' c' d' : ℕ → R,
      (shortFormMatrix m n a b c d) ^ (2 * t) = shortFormMatrix m n a' b' c' d' ∧
      ∀ k < t, a' k = 0 ∧ b' k = 0 ∧ c' k = 0 ∧ d' k = 0 := by
  have hs : 1 ≤ m - n := by omega
  have hnm : n ≤ m := Nat.le_of_lt hmn
  induction t with
  | zero =>
    refine ⟨fun k ↦ if k = 0 then 1 else 0, 0, 0, fun k ↦ if k = 0 then 1 else 0, ?_, ?_⟩
    · simp [shortFormMatrix_one]
    · intro k hk
      omega
  | succ t ih =>
    obtain ⟨a₀, b₀, c₀, d₀, hpow, hvan⟩ := ih
    let a₁ : ℕ → R := fun k ↦ polyMul a₀ a k + polyShift (m - n) (polyMul b₀ c) k
    let b₁ : ℕ → R := fun k ↦ polyMul a₀ b k + polyMul b₀ d k
    let c₁ : ℕ → R := fun k ↦ polyMul c₀ a k + polyMul d₀ c k
    let d₁ : ℕ → R := fun k ↦ polyShift (m - n) (polyMul c₀ b) k + polyMul d₀ d k
    let a₂ : ℕ → R := fun k ↦ polyMul a₁ a k + polyShift (m - n) (polyMul b₁ c) k
    let b₂ : ℕ → R := fun k ↦ polyMul a₁ b k + polyMul b₁ d k
    let c₂ : ℕ → R := fun k ↦ polyMul c₁ a k + polyMul d₁ c k
    let d₂ : ℕ → R := fun k ↦ polyShift (m - n) (polyMul c₁ b) k + polyMul d₁ d k
    have ha_lt1 : ∀ k < 1, a k = 0 := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; exact ha0
    have hd_lt1 : ∀ k < 1, d k = 0 := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; exact hd0
    have ha1_van : ∀ k < t + 1, a₁ k = 0 := fun k hk ↦ by
      dsimp only [a₁, polyShift_apply]
      rw [polyMul_eq_zero_of_lt t 1 (fun i hi ↦ (hvan i hi).1) ha_lt1 (by omega), zero_add]
      split_ifs with hsk
      · exact polyMul_eq_zero_of_lt t 0 (fun i hi ↦ (hvan i hi).2.1) (fun _ h ↦ by omega) (by omega)
      · rfl
    have hd1_van : ∀ k < t + 1, d₁ k = 0 := fun k hk ↦ by
      dsimp only [d₁, polyShift_apply]
      rw [polyMul_eq_zero_of_lt t 1 (fun i hi ↦ (hvan i hi).2.2.2) hd_lt1 (by omega), add_zero]
      split_ifs with hsk
      · exact polyMul_eq_zero_of_lt t 0 (fun i hi ↦ (hvan i hi).2.2.1) (fun _ h ↦ by omega)
          (by omega)
      · rfl
    have hb1_van : ∀ k < t, b₁ k = 0 := fun k hk ↦ by
      dsimp only [b₁]
      rw [polyMul_eq_zero_of_lt t 0 (fun i hi ↦ (hvan i hi).1) (fun _ h ↦ by omega) (by omega),
        polyMul_eq_zero_of_lt t 1 (fun i hi ↦ (hvan i hi).2.1) hd_lt1 (by omega), add_zero]
    have hc1_van : ∀ k < t, c₁ k = 0 := fun k hk ↦ by
      dsimp only [c₁]
      rw [polyMul_eq_zero_of_lt t 1 (fun i hi ↦ (hvan i hi).2.2.1) ha_lt1 (by omega),
        polyMul_eq_zero_of_lt t 0 (fun i hi ↦ (hvan i hi).2.2.2) (fun _ h ↦ by omega) (by omega),
        add_zero]
    refine ⟨a₂, b₂, c₂, d₂, ?_, ?_⟩
    · have hexp : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
      rw [hexp, pow_succ, pow_succ, hpow, shortFormMatrix_mul hnm, shortFormMatrix_mul hnm]
    · intro k hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [a₂, polyShift_apply]
        rw [polyMul_eq_zero_of_lt (t + 1) 1 ha1_van ha_lt1 (by omega), zero_add]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_lt t 0 hb1_van (fun _ h ↦ by omega) (by omega)
        · rfl
      · dsimp only [b₂]
        rw [polyMul_eq_zero_of_lt (t + 1) 0 ha1_van (fun _ h ↦ by omega) (by omega),
          polyMul_eq_zero_of_lt t 1 hb1_van hd_lt1 (by omega), add_zero]
      · dsimp only [c₂]
        rw [polyMul_eq_zero_of_lt t 1 hc1_van ha_lt1 (by omega),
          polyMul_eq_zero_of_lt (t + 1) 0 hd1_van (fun _ h ↦ by omega) (by omega), add_zero]
      · dsimp only [d₂, polyShift_apply]
        rw [polyMul_eq_zero_of_lt (t + 1) 1 hd1_van hd_lt1 (by omega), add_zero]
        split_ifs with hsk
        · exact polyMul_eq_zero_of_lt t 0 hc1_van (fun _ h ↦ by omega) (by omega)
        · rfl

private theorem shortFormMatrix_pow_two_m_eq_zero {m n : ℕ} {R : Type*} [Semiring R]
    (hmn : n < m) {a b c d : ℕ → R} (ha0 : a 0 = 0) (hd0 : d 0 = 0) :
    (shortFormMatrix m n a b c d) ^ (2 * m) = 0 := by
  obtain ⟨a', b', c', d', hpow, hvan⟩ := shortFormMatrix_pow_two_mul_vanish hmn ha0 hd0 m
  rw [hpow]
  have h0 : (0 : Matrix (Fin (m + n)) (Fin (m + n)) R) = shortFormMatrix m n 0 0 0 0 := by
    ext i j
    rw [shortFormMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp
  rw [h0]
  exact shortFormMatrix_congr
    (fun k hk ↦ (hvan k hk).1)
    (fun k hk ↦ (hvan k (lt_trans hk hmn)).2.1)
    (fun k hk ↦ (hvan k (lt_trans hk hmn)).2.2.1)
    (fun k hk ↦ (hvan k (lt_trans hk hmn)).2.2.2)

/-- **Nilpotent commutator characterization for `J_m ⊕ J_n`.** When `0 < n < m` over a field `K`,
a matrix `B` lies in `nilpotentCommutator (twoJordanBlock m n K)` if and only if it commutes with
`twoJordanBlock m n K` and has vanishing main diagonals (`coeffA B 0 = 0` and `coeffD B 0 = 0`). -/
theorem mem_nilpotentCommutator_twoJordanBlock_iff {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (B : Matrix (Fin (m + n)) (Fin (m + n)) K) :
    B ∈ nilpotentCommutator (twoJordanBlock m n K) ↔
      Commute (twoJordanBlock m n K) B ∧ coeffA B 0 = 0 ∧ coeffD B 0 = 0 := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := lt_trans hn hmn
  rw [mem_nilpotentCommutator_iff]
  constructor
  · rintro ⟨hpow, hcomm⟩
    have hcomm' : Commute (twoJordanBlock m n K) B := by
      rw [commute_iff_eq]
      exact hcomm
    have hsf := (commute_twoJordanBlock_iff hnm B).mp hcomm'
    have hpow0 : ∀ t : ℕ, ∃ a' b' c' d' : ℕ → K,
        B ^ t = shortFormMatrix m n a' b' c' d' ∧ a' 0 = (coeffA B 0) ^ t ∧
          d' 0 = (coeffD B 0) ^ t := by
      intro t
      induction t with
      | zero =>
        refine ⟨fun k ↦ if k = 0 then 1 else 0, 0, 0, fun k ↦ if k = 0 then 1 else 0, ?_, ?_, ?_⟩
        · simp [shortFormMatrix_one]
        · simp
        · simp
      | succ t ih =>
        obtain ⟨a', b', c', d', hBpow, ha', hd'⟩ := ih
        rw [pow_succ, hBpow]
        nth_rw 1 [hsf]
        rw [shortFormMatrix_mul hnm]
        exact ⟨_, _, _, _, rfl,
          by simp [polyMul, polyShift_apply, show ¬ (m - n ≤ 0) by omega, ha', pow_succ],
          by simp [polyMul, polyShift_apply, show ¬ (m - n ≤ 0) by omega, hd', pow_succ]⟩
    obtain ⟨a', b', c', d', hBpow, ha', hd'⟩ := hpow0 (m + n)
    rw [hpow] at hBpow
    refine ⟨hcomm', ?_, ?_⟩
    · have h0 : coeffA (0 : Matrix (Fin (m + n)) (Fin (m + n)) K) 0 =
          coeffA (shortFormMatrix m n a' b' c' d') 0 := congrArg (fun M ↦ coeffA M 0) hBpow
      rw [coeffA_shortFormMatrix a' b' c' d' hm, ha'] at h0
      have h0' : (coeffA B 0) ^ (m + n) = 0 := by
        simpa [coeffA, hm] using h0.symm
      by_contra hne
      exact pow_ne_zero (m + n) hne h0'
    · have h0 : coeffD (0 : Matrix (Fin (m + n)) (Fin (m + n)) K) 0 =
          coeffD (shortFormMatrix m n a' b' c' d') 0 := congrArg (fun M ↦ coeffD M 0) hBpow
      rw [coeffD_shortFormMatrix a' b' c' d' hn, hd'] at h0
      have h0' : (coeffD B 0) ^ (m + n) = 0 := by
        simpa [coeffD, hn] using h0.symm
      by_contra hne
      exact pow_ne_zero (m + n) hne h0'
  · rintro ⟨hcomm, ha0, hd0⟩
    have hsf := (commute_twoJordanBlock_iff hnm B).mp hcomm
    have h2m : B ^ (2 * m) = 0 := by
      rw [hsf]
      exact shortFormMatrix_pow_two_m_eq_zero hmn ha0 hd0
    let φ : Module.End K (Fin (m + n) → K) := Matrix.toLinAlgEquiv' B
    have hnil_lin : IsNilpotent φ := by
      refine ⟨2 * m, ?_⟩
      dsimp only [φ]
      rw [← map_pow, h2m, map_zero]
    have hchar : φ.charpoly = Polynomial.X ^ (m + n) := by
      rw [hnil_lin.charpoly_eq_X_pow_finrank, Module.finrank_fin_fun]
    have hch := LinearMap.aeval_self_charpoly φ
    rw [hchar, map_pow, Polynomial.aeval_X] at hch
    have hpow_end : φ ^ (m + n) = 0 := hch
    dsimp only [φ] at hpow_end
    rw [← map_pow] at hpow_end
    exact ⟨Matrix.toLinAlgEquiv'.injective (hpow_end.trans (map_zero _).symm), hcomm.eq⟩

/-- **Invertibility criterion in `Stab(J_m ⊕ J_n)`.** When `0 < n < m` over a field `K`, a
short-form matrix `shortFormMatrix m n a b c d` is a unit if and only if `a 0 ≠ 0` and
`d 0 ≠ 0`. -/
theorem isUnit_shortFormMatrix_iff {m n : ℕ} {K : Type*} [Field K] (hn : 0 < n) (hmn : n < m)
    (a b c d : ℕ → K) :
    IsUnit (shortFormMatrix m n a b c d) ↔ a 0 ≠ 0 ∧ d 0 ≠ 0 := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := by omega
  constructor
  · rintro ⟨U, hU⟩
    have hmul : U.val * U.inv = 1 := U.val_inv
    rw [hU] at hmul
    have hcommU : Commute (twoJordanBlock m n K) U.val := by
      rw [hU, commute_twoJordanBlock_iff hnm]
      exact shortFormMatrix_congr (fun _ hk ↦ by simp [hk]) (fun _ hk ↦ by simp [hk])
        (fun _ hk ↦ by simp [hk]) (fun _ hk ↦ by simp [hk])
    have hcommInv : Commute (twoJordanBlock m n K) U.inv := by
      rw [commute_iff_eq]
      calc
        twoJordanBlock m n K * U.inv = (U.inv * U.val) * twoJordanBlock m n K * U.inv := by
          rw [U.inv_val, one_mul]
        _ = U.inv * (U.val * twoJordanBlock m n K) * U.inv := by simp only [mul_assoc]
        _ = U.inv * (twoJordanBlock m n K * U.val) * U.inv := by rw [hcommU.eq]
        _ = (U.inv * twoJordanBlock m n K) * (U.val * U.inv) := by simp only [mul_assoc]
        _ = U.inv * twoJordanBlock m n K := by rw [U.val_inv, mul_one]
    have hinv_sf := (commute_twoJordanBlock_iff hnm U.inv).mp hcommInv
    rw [hinv_sf, shortFormMatrix_mul hnm] at hmul
    have ha1 : coeffA (shortFormMatrix m n _ _ _ _) 0 =
        coeffA (1 : Matrix (Fin (m + n)) (Fin (m + n)) K) 0 :=
      congrArg (fun M ↦ coeffA M 0) hmul
    rw [coeffA_shortFormMatrix _ _ _ _ hm] at ha1
    simp only [polyMul, Nat.zero_add, Finset.sum_range_one, Nat.sub_self, polyShift_apply,
      show ¬ (m - n ≤ 0) by omega, ↓reduceIte, add_zero, coeffA, hm, ↓reduceDIte,
      Matrix.one_apply_eq] at ha1
    have hd1 : coeffD (shortFormMatrix m n _ _ _ _) 0 =
        coeffD (1 : Matrix (Fin (m + n)) (Fin (m + n)) K) 0 :=
      congrArg (fun M ↦ coeffD M 0) hmul
    rw [coeffD_shortFormMatrix _ _ _ _ hn] at hd1
    simp only [polyMul, Finset.sum_range_one, Nat.sub_self, polyShift_apply,
      show ¬ (m - n ≤ 0) by omega, ↓reduceIte, zero_add, coeffD, hn, ↓reduceDIte,
      Matrix.one_apply_eq] at hd1
    exact ⟨left_ne_zero_of_mul_eq_one ha1, left_ne_zero_of_mul_eq_one hd1⟩
  · rintro ⟨ha0, hd0⟩
    let Dinv : Matrix (Fin (m + n)) (Fin (m + n)) K :=
      shortFormMatrix m n (fun k ↦ if k = 0 then (a 0)⁻¹ else 0) 0 0
        (fun k ↦ if k = 0 then (d 0)⁻¹ else 0)
    let D : Matrix (Fin (m + n)) (Fin (m + n)) K :=
      shortFormMatrix m n (fun k ↦ if k = 0 then a 0 else 0) 0 0
        (fun k ↦ if k = 0 then d 0 else 0)
    have hpoly_zero_l (p : ℕ → K) (k : ℕ) : polyMul 0 p k = 0 := by simp [polyMul]
    have hpoly_zero_r (p : ℕ → K) (k : ℕ) : polyMul p 0 k = 0 := by simp [polyMul]
    have hpoly_id (c₁ c₂ : K) (hc : c₁ * c₂ = 1) (k : ℕ) :
        polyMul (fun i ↦ if i = 0 then c₁ else 0) (fun i ↦ if i = 0 then c₂ else 0) k =
          if k = 0 then 1 else 0 := by
      rw [polyMul, Finset.sum_eq_single 0]
      · by_cases hk0 : k = 0
        · subst hk0; simp [hc]
        · simp [hk0]
      · intro i _ hi0
        simp [hi0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
    have hDDinv : D * Dinv = 1 := by
      rw [shortFormMatrix_mul hnm, ← shortFormMatrix_one m n K]
      refine shortFormMatrix_congr ?_ ?_ ?_ ?_
      · intro k _
        simp [polyShift_apply, hpoly_zero_l, hpoly_id (a 0) (a 0)⁻¹ (mul_inv_cancel₀ ha0)]
      · intro k _; simp [hpoly_zero_l, hpoly_zero_r]
      · intro k _; simp [hpoly_zero_l, hpoly_zero_r]
      · intro k _
        simp [polyShift_apply, hpoly_zero_l, hpoly_id (d 0) (d 0)⁻¹ (mul_inv_cancel₀ hd0)]
    have hDinvD : Dinv * D = 1 := by
      rw [shortFormMatrix_mul hnm, ← shortFormMatrix_one m n K]
      refine shortFormMatrix_congr ?_ ?_ ?_ ?_
      · intro k _
        simp [polyShift_apply, hpoly_zero_l, hpoly_id (a 0)⁻¹ (a 0) (inv_mul_cancel₀ ha0)]
      · intro k _; simp [hpoly_zero_l, hpoly_zero_r]
      · intro k _; simp [hpoly_zero_l, hpoly_zero_r]
      · intro k _
        simp [polyShift_apply, hpoly_zero_l, hpoly_id (d 0)⁻¹ (d 0) (inv_mul_cancel₀ hd0)]
    let N : Matrix (Fin (m + n)) (Fin (m + n)) K :=
      shortFormMatrix m n
        (fun k ↦ (if k = 0 then 1 else 0) -
          polyMul (fun j ↦ if j = 0 then (a 0)⁻¹ else 0) a k)
        (fun k ↦ -polyMul (fun j ↦ if j = 0 then (a 0)⁻¹ else 0) b k)
        (fun k ↦ -polyMul (fun j ↦ if j = 0 then (d 0)⁻¹ else 0) c k)
        (fun k ↦ (if k = 0 then 1 else 0) -
          polyMul (fun j ↦ if j = 0 then (d 0)⁻¹ else 0) d k)
    have hDinvX : Dinv * shortFormMatrix m n a b c d = 1 - N := by
      rw [shortFormMatrix_mul hnm, ← shortFormMatrix_one m n K]
      ext i j
      rw [Matrix.sub_apply]
      dsimp only [shortFormMatrix, N]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        by_cases hij : (i₁ : ℕ) ≤ (j₁ : ℕ)
        · simp [hij, polyShift_apply, hpoly_zero_l]
        · simp [hij]
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
        by_cases hij : (i₁ : ℕ) ≤ (j₂ : ℕ)
        · simp [hij, hpoly_zero_l]
        · simp [hij]
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        by_cases hij : (i₂ : ℕ) + (m - n) ≤ (j₁ : ℕ)
        · simp [hij, hpoly_zero_l]
        · simp [hij]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        by_cases hij : (i₂ : ℕ) ≤ (j₂ : ℕ)
        · simp [hij, polyShift_apply, hpoly_zero_l]
        · simp [hij]
    have hNpow : N ^ (2 * m) = 0 :=
      shortFormMatrix_pow_two_m_eq_zero hmn
        (by simp [polyMul, inv_mul_cancel₀ ha0])
        (by simp [polyMul, inv_mul_cancel₀ hd0])
    let S : Matrix (Fin (m + n)) (Fin (m + n)) K :=
      ∑ x ∈ Finset.range (2 * m), N ^ (2 * m - 1 - x)
    have hNS : S * (1 - N) = 1 := by
      have hgeom := Commute.geom_sum₂_mul (Commute.one_left N) (2 * m)
      simp only [one_pow, one_mul] at hgeom
      rw [hNpow, sub_zero] at hgeom
      exact hgeom
    have hSN : (1 - N) * S = 1 := by
      calc
        (1 - N) * S = S * (1 - N) := by
          dsimp [S]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ', ← pow_succ]
        _ = 1 := hNS
    refine ⟨⟨shortFormMatrix m n a b c d, S * Dinv, ?_, ?_⟩, rfl⟩
    · calc
        shortFormMatrix m n a b c d * (S * Dinv) =
            (D * Dinv) * shortFormMatrix m n a b c d * (S * Dinv) := by rw [hDDinv, one_mul]
        _ = D * ((Dinv * shortFormMatrix m n a b c d) * S) * Dinv := by simp [mul_assoc]
        _ = D * ((1 - N) * S) * Dinv := by rw [hDinvX]
        _ = D * 1 * Dinv := by rw [hSN]
        _ = 1 := by rw [mul_one, hDDinv]
    · calc
        (S * Dinv) * shortFormMatrix m n a b c d =
            S * (Dinv * shortFormMatrix m n a b c d) := by simp [mul_assoc]
        _ = S * (1 - N) := by rw [hDinvX]
        _ = 1 := hNS

end ShortFormAlgebra

end Papers.arxiv_2305_00176
