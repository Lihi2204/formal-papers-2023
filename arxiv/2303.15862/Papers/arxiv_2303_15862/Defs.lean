module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Simultaneous Similarity, Decomposability, and Nilpotent Centralizer Action

This module formalizes the foundational definitions and orbit-stabilizer reduction for pairs of
square matrices under simultaneous similarity from Jiuzhao Hua, *Canonical forms for pairs of
commuting nilpotent $4 \times 4$ matrices under simultaneous similarity* (`arXiv:2303.15862v1`).

## Main declarations

- **Simultaneous similarity**:
  - `Papers.arxiv_2303_15862.IsSimSimilarPair`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_def`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_iff_exists_mul_eq`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_refl`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.symm`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.trans`,
    `Papers.arxiv_2303_15862.simSimilarPairSetoid`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_swap_iff`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.exists_conj_fst`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.exists_conj_snd`.
- **Decomposability and indecomposability**:
  - `Papers.arxiv_2303_15862.IsDecomposablePair`,
    `Papers.arxiv_2303_15862.IsIndecomposablePair`,
    `Papers.arxiv_2303_15862.isDecomposablePair_def`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_def`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_iff`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.isDecomposablePair_iff`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.isIndecomposablePair_iff`,
    `Papers.arxiv_2303_15862.isDecomposablePair_swap_iff`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_swap_iff`.
- **Commuting nilpotent pairs, stabilizer, nilpotent centralizer, and conjugation action**:
  - `Papers.arxiv_2303_15862.IsCommNilpotentPair`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_def`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_mk_iff`,
    `Papers.arxiv_2303_15862.isNilpotent_matrix_fin_iff_pow_eq_zero`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_iff_isNilpotent`,
    `Papers.arxiv_2303_15862.IsSimSimilarPair.isCommNilpotentPair_iff`.
  - `Papers.arxiv_2303_15862.matrixStab`, `Papers.arxiv_2303_15862.mem_matrixStab_iff`,
    `Papers.arxiv_2303_15862.mem_matrixStab_iff_mul_eq`, `Papers.arxiv_2303_15862.nilC`,
    `Papers.arxiv_2303_15862.nilC_def`, `Papers.arxiv_2303_15862.mem_nilC_iff`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_iff_mem_nilC`,
    `Papers.arxiv_2303_15862.stabConj_mem_nilC`, `Papers.arxiv_2303_15862.stabConj`,
    `Papers.arxiv_2303_15862.instMulActionMulOppositeMatrixStabNilC`,
    `Papers.arxiv_2303_15862.op_smul_nilC_coe`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_same_fst_iff`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_same_fst_iff_mem_orbit`.

## Source correspondence

- **Section 1** (`arXiv:2303.15862v1`, lines 33–76): simultaneous similarity of matrix pairs,
  block-diagonal decomposability and indecomposability, commuting nilpotent pairs
  ($A^n = 0$, $B^n = 0$, $AB = BA$), the stabilizer $\mathrm{Stab}(A) \le \mathrm{GL}(n, F)$,
  the nilpotent centralizer $\mathrm{NilC}(A)$, and the conjugation action
  $(X, B) \mapsto X^{-1} B X$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

/-! ### Conjugation helpers for `GL` -/

section ConjHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

private lemma gl_conj_eq_iff_mul_eq (X : GL ι R) (M N : Matrix ι ι R) :
    (X⁻¹ : GL ι R) * M * (X : Matrix ι ι R) = N ↔
      M * (X : Matrix ι ι R) = (X : Matrix ι ι R) * N := by
  constructor
  · intro h
    calc
      M * (X : Matrix ι ι R) = (X : Matrix ι ι R) * ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) := by
        simp [← Matrix.mul_assoc]
      _ = (X : Matrix ι ι R) * N := by rw [h]
  · intro h
    calc
      (X⁻¹ : GL ι R) * M * (X : Matrix ι ι R) =
          (X⁻¹ : GL ι R) * (M * (X : Matrix ι ι R)) := by rw [Matrix.mul_assoc]
      _ = (X⁻¹ : GL ι R) * ((X : Matrix ι ι R) * N) := by rw [h]
      _ = N := by simp [← Matrix.mul_assoc]

private lemma gl_conj_mul (X : GL ι R) (M N : Matrix ι ι R) :
    ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) * ((X⁻¹ : GL ι R) * N * (X : Matrix ι ι R)) =
      (X⁻¹ : GL ι R) * (M * N) * (X : Matrix ι ι R) := by
  calc
    ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) * ((X⁻¹ : GL ι R) * N * (X : Matrix ι ι R)) =
        (X⁻¹ : GL ι R) * M * ((X : Matrix ι ι R) * (X⁻¹ : GL ι R)) * N *
          (X : Matrix ι ι R) := by simp only [Matrix.mul_assoc]
    _ = (X⁻¹ : GL ι R) * (M * N) * (X : Matrix ι ι R) := by simp [Matrix.mul_assoc]

private lemma gl_conj_pow (X : GL ι R) (M : Matrix ι ι R) :
    ∀ k : ℕ, ((X⁻¹ : GL ι R) * M * (X : Matrix ι ι R)) ^ k =
      (X⁻¹ : GL ι R) * (M ^ k) * (X : Matrix ι ι R)
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, gl_conj_pow X M k, gl_conj_mul]

end ConjHelpers

/-! ### 1. Simultaneous similarity of matrix pairs -/

section SimSimilarPair

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- Two pairs of square matrices `P` and `Q` are simultaneously similar if there exists an
invertible matrix `X` conjugating both components of `P` to the corresponding components of `Q`. -/
def IsSimSimilarPair (P Q : Matrix ι ι R × Matrix ι ι R) : Prop :=
  ∃ X : GL ι R,
    (X⁻¹ : GL ι R) * P.1 * (X : Matrix ι ι R) = Q.1 ∧
    (X⁻¹ : GL ι R) * P.2 * (X : Matrix ι ι R) = Q.2

/-- Definitional unfolding of `Papers.arxiv_2303_15862.IsSimSimilarPair`. -/
theorem isSimSimilarPair_def (P Q : Matrix ι ι R × Matrix ι ι R) :
    IsSimSimilarPair P Q ↔
      ∃ X : GL ι R,
        (X⁻¹ : GL ι R) * P.1 * (X : Matrix ι ι R) = Q.1 ∧
        (X⁻¹ : GL ι R) * P.2 * (X : Matrix ι ι R) = Q.2 := by rfl

/-- Simultaneous similarity of `P` and `Q` is equivalent to the existence of `X : GL ι R`
satisfying `P.1 * X = X * Q.1` and `P.2 * X = X * Q.2`. -/
theorem isSimSimilarPair_iff_exists_mul_eq {P Q : Matrix ι ι R × Matrix ι ι R} :
    IsSimSimilarPair P Q ↔
      ∃ X : GL ι R,
        P.1 * (X : Matrix ι ι R) = (X : Matrix ι ι R) * Q.1 ∧
        P.2 * (X : Matrix ι ι R) = (X : Matrix ι ι R) * Q.2 :=
  exists_congr fun X ↦ by rw [gl_conj_eq_iff_mul_eq, gl_conj_eq_iff_mul_eq]

/-- Every pair of square matrices is simultaneously similar to itself. -/
@[refl]
theorem isSimSimilarPair_refl (P : Matrix ι ι R × Matrix ι ι R) : IsSimSimilarPair P P :=
  ⟨1, by simp, by simp⟩

/-- Simultaneous similarity of matrix pairs is symmetric. -/
@[symm]
theorem IsSimSimilarPair.symm {P Q : Matrix ι ι R × Matrix ι ι R} (h : IsSimSimilarPair P Q) :
    IsSimSimilarPair Q P := by
  rcases isSimSimilarPair_iff_exists_mul_eq.mp h with ⟨X, h1, h2⟩
  refine isSimSimilarPair_iff_exists_mul_eq.mpr ⟨X⁻¹, ?_, ?_⟩
  · calc
      Q.1 * (X⁻¹ : GL ι R) = (X⁻¹ : GL ι R) * ((X : Matrix ι ι R) * Q.1) * (X⁻¹ : GL ι R) := by
        simp [← Matrix.mul_assoc]
      _ = (X⁻¹ : GL ι R) * (P.1 * (X : Matrix ι ι R)) * (X⁻¹ : GL ι R) := by rw [← h1]
      _ = (X⁻¹ : GL ι R) * P.1 := by simp [Matrix.mul_assoc]
  · calc
      Q.2 * (X⁻¹ : GL ι R) = (X⁻¹ : GL ι R) * ((X : Matrix ι ι R) * Q.2) * (X⁻¹ : GL ι R) := by
        simp [← Matrix.mul_assoc]
      _ = (X⁻¹ : GL ι R) * (P.2 * (X : Matrix ι ι R)) * (X⁻¹ : GL ι R) := by rw [← h2]
      _ = (X⁻¹ : GL ι R) * P.2 := by simp [Matrix.mul_assoc]

/-- Simultaneous similarity of matrix pairs is transitive. -/
theorem IsSimSimilarPair.trans {P Q S : Matrix ι ι R × Matrix ι ι R}
    (hPQ : IsSimSimilarPair P Q) (hQS : IsSimSimilarPair Q S) : IsSimSimilarPair P S := by
  rcases isSimSimilarPair_iff_exists_mul_eq.mp hPQ with ⟨X, hX1, hX2⟩
  rcases isSimSimilarPair_iff_exists_mul_eq.mp hQS with ⟨Y, hY1, hY2⟩
  refine isSimSimilarPair_iff_exists_mul_eq.mpr ⟨X * Y, ?_, ?_⟩
  · simp only [Units.val_mul]
    rw [← Matrix.mul_assoc, hX1, Matrix.mul_assoc, hY1, ← Matrix.mul_assoc]
  · simp only [Units.val_mul]
    rw [← Matrix.mul_assoc, hX2, Matrix.mul_assoc, hY2, ← Matrix.mul_assoc]

variable (ι R) in
/-- The equivalence relation of simultaneous similarity on pairs of `ι × ι` matrices over `R`. -/
def simSimilarPairSetoid : Setoid (Matrix ι ι R × Matrix ι ι R) where
  r := IsSimSimilarPair
  iseqv := ⟨isSimSimilarPair_refl, IsSimSimilarPair.symm, IsSimSimilarPair.trans⟩

@[simp, grind =]
theorem simSimilarPairSetoid_r (P Q : Matrix ι ι R × Matrix ι ι R) :
    (simSimilarPairSetoid ι R).r P Q ↔ IsSimSimilarPair P Q := by rfl

/-- Swapping the two components of both pairs preserves simultaneous similarity. -/
@[simp, grind =]
theorem isSimSimilarPair_swap_iff {P Q : Matrix ι ι R × Matrix ι ι R} :
    IsSimSimilarPair P.swap Q.swap ↔ IsSimSimilarPair P Q :=
  exists_congr fun _ ↦ and_comm

/-- If two pairs are simultaneously similar, their first components are conjugate. -/
theorem IsSimSimilarPair.exists_conj_fst {P Q : Matrix ι ι R × Matrix ι ι R}
    (h : IsSimSimilarPair P Q) :
    ∃ X : GL ι R, (X⁻¹ : GL ι R) * P.1 * (X : Matrix ι ι R) = Q.1 :=
  let ⟨X, h1, _⟩ := h; ⟨X, h1⟩

/-- If two pairs are simultaneously similar, their second components are conjugate. -/
theorem IsSimSimilarPair.exists_conj_snd {P Q : Matrix ι ι R × Matrix ι ι R}
    (h : IsSimSimilarPair P Q) :
    ∃ X : GL ι R, (X⁻¹ : GL ι R) * P.2 * (X : Matrix ι ι R) = Q.2 :=
  let ⟨X, _, h2⟩ := h; ⟨X, h2⟩

end SimSimilarPair

/-! ### 2. Decomposability and indecomposability -/

section DecomposabilityRing

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A pair of `n × n` matrices is decomposable if it is simultaneously similar to a common
nontrivial block-diagonal pair with diagonal square blocks of positive sizes `k` and `m`
summing to `n`. -/
def IsDecomposablePair (P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (k m : ℕ) (_ : 0 < k) (_ : 0 < m) (hkm : k + m = n)
    (A₁ B₁ : Matrix (Fin k) (Fin k) R) (A₂ B₂ : Matrix (Fin m) (Fin m) R),
    let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
    IsSimSimilarPair P
      (Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂),
       Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂))

/-- A pair of `n × n` matrices is indecomposable if it is not decomposable. -/
def IsIndecomposablePair (P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) : Prop :=
  ¬ IsDecomposablePair P

/-- Definitional unfolding of `Papers.arxiv_2303_15862.IsDecomposablePair`. -/
theorem isDecomposablePair_def (P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    IsDecomposablePair P ↔
      ∃ (k m : ℕ) (_ : 0 < k) (_ : 0 < m) (hkm : k + m = n)
        (A₁ B₁ : Matrix (Fin k) (Fin k) R) (A₂ B₂ : Matrix (Fin m) (Fin m) R),
        let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
        IsSimSimilarPair P
          (Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂),
           Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂)) := by rfl

/-- Definitional unfolding of `Papers.arxiv_2303_15862.IsIndecomposablePair`. -/
theorem isIndecomposablePair_def (P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    IsIndecomposablePair P ↔ ¬ IsDecomposablePair P := by rfl

@[simp, grind =]
theorem isIndecomposablePair_iff {P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R} :
    IsIndecomposablePair P ↔ ¬ IsDecomposablePair P := by rfl

/-- Simultaneous similarity preserves decomposability. -/
theorem IsSimSimilarPair.isDecomposablePair_iff
    {P Q : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R} (h : IsSimSimilarPair P Q) :
    IsDecomposablePair P ↔ IsDecomposablePair Q := by
  constructor
  · rintro ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, hsim⟩
    exact ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, h.symm.trans hsim⟩
  · rintro ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, hsim⟩
    exact ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, h.trans hsim⟩

/-- Simultaneous similarity preserves indecomposability. -/
theorem IsSimSimilarPair.isIndecomposablePair_iff
    {P Q : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R} (h : IsSimSimilarPair P Q) :
    IsIndecomposablePair P ↔ IsIndecomposablePair Q := by
  simp [h.isDecomposablePair_iff]

/-- Swapping the two matrices in a pair preserves decomposability. -/
@[simp, grind =]
theorem isDecomposablePair_swap_iff {P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R} :
    IsDecomposablePair P.swap ↔ IsDecomposablePair P := by
  constructor
  · rintro ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, hsim⟩
    exact ⟨k, m, hk, hm, hkm, B₁, A₁, B₂, A₂, isSimSimilarPair_swap_iff.mp hsim⟩
  · rintro ⟨k, m, hk, hm, hkm, A₁, B₁, A₂, B₂, hsim⟩
    exact ⟨k, m, hk, hm, hkm, B₁, A₁, B₂, A₂, isSimSimilarPair_swap_iff.mpr hsim⟩

/-- Swapping the two matrices in a pair preserves indecomposability. -/
theorem isIndecomposablePair_swap_iff {P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R} :
    IsIndecomposablePair P.swap ↔ IsIndecomposablePair P := by simp

end DecomposabilityRing

/-! ### 3. Commuting nilpotent pairs, stabilizer, nilpotent centralizer, and orbit action -/

section CommNilpotentSemiring

variable {n : ℕ} {R : Type*} [Semiring R]

/-- A pair `(A, B)` of `n × n` matrices is a commuting nilpotent pair (of index at most `n`) if
`A ^ n = 0`, `B ^ n = 0`, and `A` commutes with `B`. -/
def IsCommNilpotentPair (P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) : Prop :=
  P.1 ^ n = 0 ∧ P.2 ^ n = 0 ∧ Commute P.1 P.2

/-- Definitional unfolding of `Papers.arxiv_2303_15862.IsCommNilpotentPair`. -/
theorem isCommNilpotentPair_def (P : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :
    IsCommNilpotentPair P ↔ P.1 ^ n = 0 ∧ P.2 ^ n = 0 ∧ Commute P.1 P.2 := by rfl

@[simp, grind =]
theorem isCommNilpotentPair_mk_iff {A B : Matrix (Fin n) (Fin n) R} :
    IsCommNilpotentPair (A, B) ↔ A ^ n = 0 ∧ B ^ n = 0 ∧ A * B = B * A := by
  rw [IsCommNilpotentPair, commute_iff_eq]

/-- The nilpotent centralizer `nilC A` of an `n × n` matrix `A`, consisting of all `n × n`
matrices `B` satisfying `B ^ n = 0` and `A * B = B * A`. -/
def nilC (A : Matrix (Fin n) (Fin n) R) : Set (Matrix (Fin n) (Fin n) R) :=
  {B | B ^ n = 0 ∧ A * B = B * A}

/-- Definitional unfolding of `Papers.arxiv_2303_15862.nilC`. -/
theorem nilC_def (A : Matrix (Fin n) (Fin n) R) :
    nilC A = {B | B ^ n = 0 ∧ A * B = B * A} := by rfl

@[simp, grind =]
theorem mem_nilC_iff {A B : Matrix (Fin n) (Fin n) R} :
    B ∈ nilC A ↔ B ^ n = 0 ∧ A * B = B * A := by rfl

/-- A pair `(A, B)` is a commuting nilpotent pair if and only if `A ^ n = 0` and `B ∈ nilC A`. -/
theorem isCommNilpotentPair_iff_mem_nilC {A B : Matrix (Fin n) (Fin n) R} :
    IsCommNilpotentPair (A, B) ↔ A ^ n = 0 ∧ B ∈ nilC A := by
  rw [isCommNilpotentPair_mk_iff, mem_nilC_iff]

end CommNilpotentSemiring

section CommNilpotentField

variable {n : ℕ} {F : Type*} [Field F]

private lemma pow_card_eq_zero_of_isNilpotent {A : Matrix (Fin n) (Fin n) F}
    (hA : IsNilpotent A) : A ^ n = 0 := by
  have hch : A.charpoly = Polynomial.X ^ n := by
    simpa [sub_eq_zero] using
      IsNilpotent.eq_zero (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA)
  simpa [hch] using Matrix.aeval_self_charpoly A

/-- Over a field, an `n × n` matrix `A` is nilpotent if and only if `A ^ n = 0`. -/
theorem isNilpotent_matrix_fin_iff_pow_eq_zero {A : Matrix (Fin n) (Fin n) F} :
    IsNilpotent A ↔ A ^ n = 0 :=
  ⟨pow_card_eq_zero_of_isNilpotent, fun h ↦ ⟨n, h⟩⟩

/-- Over a field, a pair `P` of `n × n` matrices satisfies `IsCommNilpotentPair P` if and only if
both components are nilpotent and commute. -/
theorem isCommNilpotentPair_iff_isNilpotent
    {P : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F} :
    IsCommNilpotentPair P ↔ IsNilpotent P.1 ∧ IsNilpotent P.2 ∧ Commute P.1 P.2 := by
  rw [isCommNilpotentPair_def, isNilpotent_matrix_fin_iff_pow_eq_zero,
    isNilpotent_matrix_fin_iff_pow_eq_zero]

end CommNilpotentField

section StabAndAction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Simultaneous similarity preserves commuting nilpotent pairs. -/
theorem IsSimSimilarPair.isCommNilpotentPair_iff
    {P Q : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R} (h : IsSimSimilarPair P Q) :
    IsCommNilpotentPair P ↔ IsCommNilpotentPair Q := by
  suffices ∀ {U V : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R},
      IsSimSimilarPair U V → IsCommNilpotentPair U → IsCommNilpotentPair V from
    ⟨this h, this h.symm⟩
  rintro ⟨A, B⟩ ⟨C, D⟩ ⟨X, rfl, rfl⟩ ⟨hA, hB, hAB⟩
  rw [commute_iff_eq] at hAB
  rw [isCommNilpotentPair_mk_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [gl_conj_pow, hA]; simp
  · rw [gl_conj_pow, hB]; simp
  · rw [gl_conj_mul, gl_conj_mul, hAB]

/-- The conjugation stabilizer subgroup `{X ∈ GL (Fin n) R | X⁻¹ * A * X = A}` of an `n × n`
matrix `A`. -/
def matrixStab (A : Matrix (Fin n) (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {X | (X⁻¹ : GL (Fin n) R) * A * (X : Matrix (Fin n) (Fin n) R) = A}
  one_mem' := by simp
  mul_mem' {X Y} hX hY := by
    have hinv : (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := _root_.mul_inv_rev X Y
    change ((X * Y)⁻¹ : GL (Fin n) R) * A *
      ((X * Y : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = A
    rw [hinv, Units.val_mul, Units.val_mul]
    calc
      (Y⁻¹ : GL (Fin n) R) * (X⁻¹ : GL (Fin n) R) * A *
          ((X : Matrix (Fin n) (Fin n) R) * (Y : Matrix (Fin n) (Fin n) R)) =
          (Y⁻¹ : GL (Fin n) R) * ((X⁻¹ : GL (Fin n) R) * A * (X : Matrix (Fin n) (Fin n) R)) *
            (Y : Matrix (Fin n) (Fin n) R) := by simp only [Matrix.mul_assoc]
      _ = (Y⁻¹ : GL (Fin n) R) * A * (Y : Matrix (Fin n) (Fin n) R) := by rw [hX]
      _ = A := hY
  inv_mem' {X} hX := by
    have hcomm : A * (X : Matrix (Fin n) (Fin n) R) = (X : Matrix (Fin n) (Fin n) R) * A :=
      (gl_conj_eq_iff_mul_eq X A A).mp hX
    refine (gl_conj_eq_iff_mul_eq X⁻¹ A A).mpr ?_
    calc
      A * (X⁻¹ : GL (Fin n) R) =
          (X⁻¹ : GL (Fin n) R) * ((X : Matrix (Fin n) (Fin n) R) * A) * (X⁻¹ : GL (Fin n) R) := by
        simp [← Matrix.mul_assoc]
      _ = (X⁻¹ : GL (Fin n) R) * (A * (X : Matrix (Fin n) (Fin n) R)) * (X⁻¹ : GL (Fin n) R) := by
        rw [← hcomm]
      _ = (X⁻¹ : GL (Fin n) R) * A := by simp [Matrix.mul_assoc]

@[simp, grind =]
theorem mem_matrixStab_iff {A : Matrix (Fin n) (Fin n) R} {X : GL (Fin n) R} :
    X ∈ matrixStab A ↔ (X⁻¹ : GL (Fin n) R) * A * (X : Matrix (Fin n) (Fin n) R) = A := by rfl

/-- An invertible matrix `X` lies in `matrixStab A` if and only if `A * X = X * A`. -/
theorem mem_matrixStab_iff_mul_eq {A : Matrix (Fin n) (Fin n) R} {X : GL (Fin n) R} :
    X ∈ matrixStab A ↔ A * (X : Matrix (Fin n) (Fin n) R) = (X : Matrix (Fin n) (Fin n) R) * A :=
  gl_conj_eq_iff_mul_eq X A A

/-- Conjugation by an element of `matrixStab A` preserves the nilpotent centralizer `nilC A`. -/
theorem stabConj_mem_nilC {A B : Matrix (Fin n) (Fin n) R} {X : GL (Fin n) R}
    (hX : X ∈ matrixStab A) (hB : B ∈ nilC A) :
    (X⁻¹ : GL (Fin n) R) * B * (X : Matrix (Fin n) (Fin n) R) ∈ nilC A := by
  rcases hB with ⟨hBn, hAB⟩
  rw [mem_matrixStab_iff] at hX
  refine ⟨by rw [gl_conj_pow, hBn]; simp, ?_⟩
  calc
    A * ((X⁻¹ : GL (Fin n) R) * B * (X : Matrix (Fin n) (Fin n) R)) =
        ((X⁻¹ : GL (Fin n) R) * A * (X : Matrix (Fin n) (Fin n) R)) *
          ((X⁻¹ : GL (Fin n) R) * B * (X : Matrix (Fin n) (Fin n) R)) := by rw [hX]
    _ = (X⁻¹ : GL (Fin n) R) * (A * B) * (X : Matrix (Fin n) (Fin n) R) := gl_conj_mul X A B
    _ = (X⁻¹ : GL (Fin n) R) * (B * A) * (X : Matrix (Fin n) (Fin n) R) := by rw [hAB]
    _ = ((X⁻¹ : GL (Fin n) R) * B * (X : Matrix (Fin n) (Fin n) R)) *
          ((X⁻¹ : GL (Fin n) R) * A * (X : Matrix (Fin n) (Fin n) R)) := (gl_conj_mul X B A).symm
    _ = ((X⁻¹ : GL (Fin n) R) * B * (X : Matrix (Fin n) (Fin n) R)) * A := by rw [hX]

/-- Conjugation `B ↦ X⁻¹ * B * X` on the nilpotent centralizer `nilC A` by `X : matrixStab A`. -/
def stabConj {A : Matrix (Fin n) (Fin n) R} (X : matrixStab A) (B : nilC A) : nilC A :=
  ⟨(X.1⁻¹ : GL (Fin n) R) * B.1 * (X.1 : Matrix (Fin n) (Fin n) R), stabConj_mem_nilC X.2 B.2⟩

theorem stabConj_def {A : Matrix (Fin n) (Fin n) R} (X : matrixStab A) (B : nilC A) :
    stabConj X B =
      ⟨(X.1⁻¹ : GL (Fin n) R) * B.1 * (X.1 : Matrix (Fin n) (Fin n) R),
        stabConj_mem_nilC X.2 B.2⟩ := by rfl

@[simp, grind =]
theorem stabConj_coe {A : Matrix (Fin n) (Fin n) R} (X : matrixStab A) (B : nilC A) :
    (stabConj X B : Matrix (Fin n) (Fin n) R) =
      (X.1⁻¹ : GL (Fin n) R) * B.1 * (X.1 : Matrix (Fin n) (Fin n) R) := by rfl

/-- Scalar multiplication of `(matrixStab A)ᵐᵒᵖ` on `nilC A` by right conjugation. -/
instance instSMulMulOppositeMatrixStabNilC (A : Matrix (Fin n) (Fin n) R) :
    SMul (matrixStab A)ᵐᵒᵖ (nilC A) where
  smul g B := stabConj (MulOpposite.unop g) B

@[simp, grind =]
theorem op_smul_nilC_coe {A : Matrix (Fin n) (Fin n) R} (X : matrixStab A) (B : nilC A) :
    ((MulOpposite.op X • B : nilC A) : Matrix (Fin n) (Fin n) R) =
      (X.1⁻¹ : GL (Fin n) R) * B.1 * (X.1 : Matrix (Fin n) (Fin n) R) := by rfl

/-- Right conjugation `(X, B) ↦ X⁻¹ * B * X` by `matrixStab A` packaged as a left `MulAction`
of `(matrixStab A)ᵐᵒᵖ` on `nilC A`. -/
instance instMulActionMulOppositeMatrixStabNilC (A : Matrix (Fin n) (Fin n) R) :
    MulAction (matrixStab A)ᵐᵒᵖ (nilC A) where
  one_smul B := by
    ext : 1
    change (stabConj (MulOpposite.unop 1) B : Matrix (Fin n) (Fin n) R) = B.1
    simp [stabConj_coe]
  mul_smul g₁ g₂ B := by
    ext : 1
    let X : GL (Fin n) R := (MulOpposite.unop g₁).1
    let Y : GL (Fin n) R := (MulOpposite.unop g₂).1
    have hinv : (Y * X)⁻¹ = X⁻¹ * Y⁻¹ := _root_.mul_inv_rev Y X
    change ((Y * X)⁻¹ : GL (Fin n) R) * B.1 * ((Y * X : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (X⁻¹ : GL (Fin n) R) * ((Y⁻¹ : GL (Fin n) R) * B.1 * (Y : Matrix (Fin n) (Fin n) R)) *
        (X : Matrix (Fin n) (Fin n) R)
    rw [hinv, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]

/-- Two pairs `(A, B₁)` and `(A, B₂)` with the same first matrix `A` are simultaneously similar if
and only if `B₁` is conjugate to `B₂` by an element of `matrixStab A`. -/
theorem isSimSimilarPair_same_fst_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) R} :
    IsSimSimilarPair (A, B₁) (A, B₂) ↔
      ∃ X ∈ matrixStab A, (X⁻¹ : GL (Fin n) R) * B₁ * (X : Matrix (Fin n) (Fin n) R) = B₂ :=
  ⟨fun ⟨X, hA, hB⟩ ↦ ⟨X, hA, hB⟩, fun ⟨X, hA, hB⟩ ↦ ⟨X, hA, hB⟩⟩

/-- For `B₁, B₂ : nilC A`, the pairs `(A, B₁)` and `(A, B₂)` are simultaneously similar if and
only if `B₂` lies in the `(matrixStab A)ᵐᵒᵖ`-orbit of `B₁`. -/
theorem isSimSimilarPair_same_fst_iff_mem_orbit {A : Matrix (Fin n) (Fin n) R}
    {B₁ B₂ : nilC A} :
    IsSimSimilarPair (A, B₁.1) (A, B₂.1) ↔ B₂ ∈ MulAction.orbit (matrixStab A)ᵐᵒᵖ B₁ := by
  rw [isSimSimilarPair_same_fst_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨X, hX, hB⟩
    refine ⟨MulOpposite.op ⟨X, hX⟩, Subtype.ext ?_⟩
    simpa [op_smul_nilC_coe] using hB
  · rintro ⟨g, hg⟩
    refine ⟨(MulOpposite.unop g).1, (MulOpposite.unop g).2, ?_⟩
    have hg' := congr_arg Subtype.val hg
    rw [← MulOpposite.op_unop g, op_smul_nilC_coe] at hg'
    exact hg'

end StabAndAction

end Papers.arxiv_2303_15862
