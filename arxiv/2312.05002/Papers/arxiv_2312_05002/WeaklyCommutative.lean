module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rounak Biswas, Falguni Roy, "Additive and
   multiplicative properties of Drazin inverse under new weakly commutativity condition",
   arXiv:2312.05002, https://arxiv.org/abs/2312.05002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Tactic.FinCases

/-!
# Weakly Commutative Elements, Nilpotency Engines, and Block Triangular Drazin Inverses

This module formalizes Section 1 of Biswas and Roy (2023), together with the shared ring-level
nilpotency, unit-perturbation, Cline shift, and lower-triangular $2 \times 2$ block operator
infrastructure used across the subsequent sections.

## Main declarations

* Weak commutativity relations (`IsLeftWeaklyCommutative`, `IsRightWeaklyCommutative`,
  `IsWeaklyCommutativePair`) with `_def`/`_iff` lemmas, symmetry, commutation of squares
  (`IsLeftWeaklyCommutative.sq_mul_eq`, `IsLeftWeaklyCommutative.commute_sq_left`,
  `IsRightWeaklyCommutative.commute_sq_right`), and idempotent commutation
  (`IsLeftWeaklyCommutative.commute_of_isIdempotentElem`).
* Non-inclusion and asymmetry witnesses (`example17A`, `example17B`, `example17C` on
  $M_2(\mathbb{C})$ and `example17OpA`, `example17OpB`, `example17OpC` on
  `EuclideanSpace ℂ (Fin 2)`): $a, b$ are $a$-weakly commutative, $a^2 b = b a^2 \ne a b a$,
  $b \notin \{\lambda a^2 b = \lambda' b a^2 = a b a\}$, and $a, b$ are not $b$-weakly commutative.
* Shared algebraic engines: Cline's formula in any monoid (`IsDrazinInverseOf.cline`,
  `isDrazinInvertible_mul_comm_iff`, `drazinInverse_mul_comm`), nilpotency of sums and products
  (`isNilpotent_add_of_mul_eq_zero`, `IsLeftWeaklyCommutative.isNilpotent_mul_of_left`,
  `IsRightWeaklyCommutative.isNilpotent_mul_of_right`, `IsRightWeaklyCommutative.isNilpotent_add`,
  `not_isNilpotent_add_of_isRightWeaklyCommutative_of_isNilpotent_right`), unit perturbations
  (`isUnit_add_of_isRightWeaklyCommutative_of_commute_sq`,
  `IsWeaklyCommutativePair.isUnit_add_of_isUnit_of_isNilpotent`), and the Barraa et al.
  invertible-intertwining Drazin invertibility lemma
  (`isDrazinInvertible_mul_of_eq_mul_of_isUnit`).
* Lower-triangular $2 \times 2$ block operators (`lowerTriangularBlockCLM`,
  `lowerTriangularDrazinCorner`, `isDrazinInvertible_lowerTriangularBlockCLM`,
  `drazinInverse_lowerTriangularBlockCLM`, `IsDrazinInvertible.lowerTriangularBlockCLM_right`,
  `IsDrazinInvertible.lowerTriangularBlockCLM_left`, `isDrazinInvertible_prodMap_iff`,
  `drazinInverse_prodMap`).

## Source correspondence

* `FIL-template.tex`:
  - Section 1 (`\label{defn_weak}`, Remark 1.2, Definition 1.3,
    Lemma 1.5, Remark 1.6, Remark 1.8): `IsLeftWeaklyCommutative`,
    `IsRightWeaklyCommutative`, `IsWeaklyCommutativePair`,
    `isLeftWeaklyCommutative_of_eq_mul_of_mul_eq`, `IsLeftWeaklyCommutative.commute_sq_left`,
    `IsLeftWeaklyCommutative.commute_of_isIdempotentElem`, `example17A`, `example17B`,
    `example17C`, `isLeftWeaklyCommutative_example17`, `example17_sq_mul_eq_and_ne`,
    `example17_not_mem_chenSheibaniFamily`, `not_isRightWeaklyCommutative_example17`, and their
    operator counterparts `example17OpA`, `example17OpB`, `example17OpC`.
  - Section 2 algebraic foundations: `isNilpotent_add_of_mul_eq_zero`,
    `isDrazinInvertible_lowerTriangularBlockCLM`, `drazinInverse_lowerTriangularBlockCLM`,
    `IsDrazinInvertible.lowerTriangularBlockCLM_right`,
    `IsDrazinInvertible.lowerTriangularBlockCLM_left`,
    `IsLeftWeaklyCommutative.isNilpotent_mul_of_left`, `IsRightWeaklyCommutative.isNilpotent_add`,
    `not_isNilpotent_add_of_isRightWeaklyCommutative_of_isNilpotent_right`,
    `isUnit_add_of_isRightWeaklyCommutative_of_commute_sq`,
    `IsWeaklyCommutativePair.isUnit_add_of_isUnit_of_isNilpotent`.

## Formalization Notes

* In Section 2, the second sentence of the printed statement omits
  $A \in \mathcal{B}(X)^{\mathrm{nil}}$, although its proof introduces the nilpotency index
  $k_1$ of $A$. Without nilpotency of $A$, the standalone statement fails even for nonzero,
  non-commuting $\{A, B\}$-weakly commutative operators on $\mathbb{C}^2$
  (`not_isNilpotent_add_of_isRightWeaklyCommutative_of_isNilpotent_right`). Restoring
  `IsNilpotent a` yields the sharp theorem `IsRightWeaklyCommutative.isNilpotent_add`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05002

/-! ### 1. Weakly Commutative Elements -/

section WeaklyCommutativeMul

variable {A : Type*} [Mul A]

/-- Two elements $a, b \in A$ are *$a$-weakly commutative* if there exists $c \in A$ such that
$a b = c a$ and $b a = a c$. -/
def IsLeftWeaklyCommutative (a b : A) : Prop :=
  ∃ c : A, a * b = c * a ∧ b * a = a * c

/-- Definitional unfolding of `IsLeftWeaklyCommutative`. -/
theorem isLeftWeaklyCommutative_def (a b : A) :
    IsLeftWeaklyCommutative a b ↔ ∃ c : A, a * b = c * a ∧ b * a = a * c := Iff.rfl

/-- Characterization of `IsLeftWeaklyCommutative`. -/
@[simp, grind =] theorem isLeftWeaklyCommutative_iff {a b : A} :
    IsLeftWeaklyCommutative a b ↔ ∃ c : A, a * b = c * a ∧ b * a = a * c := Iff.rfl

/-- Two elements $a, b \in A$ are *$b$-weakly commutative* if there exists $c \in A$ such that
$a b = b c$ and $b a = c b$. -/
def IsRightWeaklyCommutative (a b : A) : Prop :=
  ∃ c : A, a * b = b * c ∧ b * a = c * b

/-- Definitional unfolding of `IsRightWeaklyCommutative`. -/
theorem isRightWeaklyCommutative_def (a b : A) :
    IsRightWeaklyCommutative a b ↔ ∃ c : A, a * b = b * c ∧ b * a = c * b := Iff.rfl

/-- Characterization of `IsRightWeaklyCommutative`. -/
@[simp, grind =] theorem isRightWeaklyCommutative_iff {a b : A} :
    IsRightWeaklyCommutative a b ↔ ∃ c : A, a * b = b * c ∧ b * a = c * b := Iff.rfl

/-- Two elements $a, b \in A$ are *$\{a, b\}$-weakly commutative* if they are both $a$-weakly
commutative and $b$-weakly commutative. -/
def IsWeaklyCommutativePair (a b : A) : Prop :=
  IsLeftWeaklyCommutative a b ∧ IsRightWeaklyCommutative a b

/-- Definitional unfolding of `IsWeaklyCommutativePair`. -/
theorem isWeaklyCommutativePair_def (a b : A) :
    IsWeaklyCommutativePair a b ↔
      IsLeftWeaklyCommutative a b ∧ IsRightWeaklyCommutative a b := Iff.rfl

/-- Characterization of `IsWeaklyCommutativePair`. -/
@[simp, grind =] theorem isWeaklyCommutativePair_iff {a b : A} :
    IsWeaklyCommutativePair a b ↔
      IsLeftWeaklyCommutative a b ∧ IsRightWeaklyCommutative a b := Iff.rfl

/-- Being $b$-weakly commutative for $(a, b)$ is equivalent to being $b$-weakly commutative for
$(b, a)$. -/
theorem isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap (a b : A) :
    IsRightWeaklyCommutative a b ↔ IsLeftWeaklyCommutative b a := by
  simp only [isRightWeaklyCommutative_iff, isLeftWeaklyCommutative_iff, and_comm]

/-- Symmetry of $\{a, b\}$-weak commutativity. -/
theorem IsWeaklyCommutativePair.symm {a b : A} (h : IsWeaklyCommutativePair a b) :
    IsWeaklyCommutativePair b a :=
  ⟨(isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp h.2,
    (isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap b a).mpr h.1⟩

/-- Equivalence form of symmetry of $\{a, b\}$-weak commutativity. -/
theorem isWeaklyCommutativePair_comm (a b : A) :
    IsWeaklyCommutativePair a b ↔ IsWeaklyCommutativePair b a :=
  ⟨IsWeaklyCommutativePair.symm, IsWeaklyCommutativePair.symm⟩

/-- Commutativity implies $a$-weak commutativity (witnessed by $c = b$). -/
theorem Commute.isLeftWeaklyCommutative {a b : A} (h : Commute a b) :
    IsLeftWeaklyCommutative a b :=
  ⟨b, h.eq, h.symm.eq⟩

/-- Commutativity implies $b$-weak commutativity (witnessed by $c = a$). -/
theorem Commute.isRightWeaklyCommutative {a b : A} (h : Commute a b) :
    IsRightWeaklyCommutative a b :=
  ⟨a, h.eq, h.symm.eq⟩

/-- Commutativity implies $\{a, b\}$-weak commutativity. -/
theorem Commute.isWeaklyCommutativePair {a b : A} (h : Commute a b) :
    IsWeaklyCommutativePair a b :=
  ⟨Commute.isLeftWeaklyCommutative h, Commute.isRightWeaklyCommutative h⟩

/-- If $a b = c a$ and $b a = a c$, then $a, c$ are also $a$-weakly commutative (witnessed by
$b$). -/
theorem isLeftWeaklyCommutative_of_eq_mul_of_mul_eq {a b c : A}
    (hab : a * b = c * a) (hba : b * a = a * c) : IsLeftWeaklyCommutative a c :=
  ⟨b, hba.symm, hab.symm⟩

end WeaklyCommutativeMul

section WeaklyCommutativeSemigroup

variable {A : Type*} [Semigroup A]

/-- If $a, b$ are $a$-weakly commutative in a semigroup $A$, then $(a a) b = b (a a)$. -/
theorem IsLeftWeaklyCommutative.mul_self_mul_eq {a b : A}
    (h : IsLeftWeaklyCommutative a b) : a * a * b = b * (a * a) := by
  rcases h with ⟨c, h1, h2⟩
  calc a * a * b = a * (a * b) := mul_assoc a a b
    _ = a * (c * a) := by rw [h1]
    _ = (a * c) * a := (mul_assoc a c a).symm
    _ = (b * a) * a := by rw [h2]
    _ = b * (a * a) := mul_assoc b a a

end WeaklyCommutativeSemigroup

section WeaklyCommutativeMonoid

variable {A : Type*} [Monoid A]

/-- If $a, b$ are $a$-weakly commutative in a monoid $A$, then $a^2 b = b a^2$. -/
theorem IsLeftWeaklyCommutative.sq_mul_eq {a b : A} (h : IsLeftWeaklyCommutative a b) :
    a ^ 2 * b = b * a ^ 2 := by
  simpa only [sq] using h.mul_self_mul_eq

/-- If $a, b$ are $a$-weakly commutative in a monoid $A$, then $a^2$ and $b$ commute. -/
theorem IsLeftWeaklyCommutative.commute_sq_left {a b : A} (h : IsLeftWeaklyCommutative a b) :
    Commute (a ^ 2) b :=
  h.sq_mul_eq

/-- If $a, b$ are $b$-weakly commutative in a monoid $A$, then $a$ and $b^2$ commute. -/
theorem IsRightWeaklyCommutative.commute_sq_right {a b : A} (h : IsRightWeaklyCommutative a b) :
    Commute a (b ^ 2) :=
  ((isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp h).commute_sq_left.symm

/-- If $a, b$ are $a$-weakly commutative and $a$ is idempotent, then $a$ and $b$ commute. -/
theorem IsLeftWeaklyCommutative.commute_of_isIdempotentElem {a b : A}
    (h : IsLeftWeaklyCommutative a b) (ha : IsIdempotentElem a) : Commute a b := by
  simpa only [sq, ha.eq] using h.commute_sq_left

/-- If $a, b$ are $b$-weakly commutative and $b$ is idempotent, then $a$ and $b$ commute. -/
theorem IsRightWeaklyCommutative.commute_of_isIdempotentElem {a b : A}
    (h : IsRightWeaklyCommutative a b) (hb : IsIdempotentElem b) : Commute a b :=
  (((isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp
    h).commute_of_isIdempotentElem hb).symm

/-- Inclusion of $a$-weakly commutative elements into elements commuting with $a^2$. -/
theorem leftWeaklyCommutative_setOf_subset_commute_sq (a : A) :
    {b : A | IsLeftWeaklyCommutative a b} ⊆ {b : A | a ^ 2 * b = b * a ^ 2} :=
  fun _ h ↦ h.sq_mul_eq

end WeaklyCommutativeMonoid

/-! ### 2. Concrete $2 \times 2$ Matrix and Operator Witnesses -/

section Example17

/-- The involution $a = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix} \in M_2(\mathbb{C})$. -/
def example17A : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- The nilpotent matrix $b = \begin{bmatrix} 0 & -1 \\ 0 & 0 \end{bmatrix} \in M_2(\mathbb{C})$. -/
def example17B : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -1], ![0, 0]]

/-- The witness matrix $c = \begin{bmatrix} 0 & 0 \\ -1 & 0 \end{bmatrix} \in M_2(\mathbb{C})$
satisfying $a b = c a$ and $b a = a c$. -/
def example17C : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![-1, 0]]

/-- Definitional unfolding of `example17A`. -/
theorem example17A_def : example17A = Matrix.of ![![0, 1], ![1, 0]] := rfl

/-- Definitional unfolding of `example17B`. -/
theorem example17B_def : example17B = Matrix.of ![![0, -1], ![0, 0]] := rfl

/-- Definitional unfolding of `example17C`. -/
theorem example17C_def : example17C = Matrix.of ![![0, 0], ![-1, 0]] := rfl

private lemma example17A_mul_B : example17A * example17B = example17C * example17A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example17A, example17B, example17C, Matrix.mul_apply, Fin.sum_univ_two]

private lemma example17B_mul_A : example17B * example17A = example17A * example17C := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example17A, example17B, example17C, Matrix.mul_apply, Fin.sum_univ_two]

/-- `example17A` and `example17B` are `example17A`-weakly commutative. -/
theorem isLeftWeaklyCommutative_example17 :
    IsLeftWeaklyCommutative example17A example17B :=
  ⟨example17C, example17A_mul_B, example17B_mul_A⟩

/-- `example17A ^ 2 * example17B = example17B * example17A ^ 2` and
`example17A ^ 2 * example17B ≠ example17A * example17B * example17A`. -/
theorem example17_sq_mul_eq_and_ne :
    example17A ^ 2 * example17B = example17B * example17A ^ 2 ∧
      example17A ^ 2 * example17B ≠ example17A * example17B * example17A := by
  refine ⟨isLeftWeaklyCommutative_example17.sq_mul_eq, ?_⟩
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
  simp [example17A, example17B, sq, Matrix.mul_apply, Fin.sum_univ_two] at h10

/-- `example17B` does not belong to the two-parameter family
$\{\lambda_1 a^2 b = \lambda_2 b a^2 = a b a\}$ for any $\lambda_1, \lambda_2 \in \mathbb{C}$. -/
theorem example17_not_mem_chenSheibaniFamily (k₁ k₂ : ℂ) :
    ¬ (k₁ • (example17A ^ 2 * example17B) = example17A * example17B * example17A ∧
      k₂ • (example17B * example17A ^ 2) = example17A * example17B * example17A) := by
  rintro ⟨h, -⟩
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
  simp [example17A, example17B, sq, Matrix.mul_apply, Fin.sum_univ_two] at h10

/-- Non-inclusion of $a$-weakly commutative elements in the two-parameter family
$\{\lambda_1 a^2 b = \lambda_2 b a^2 = a b a\}$ for `example17A`. -/
theorem not_leftWeaklyCommutative_subset_chenSheibaniFamily (k₁ k₂ : ℂ) :
    ¬ ({b : Matrix (Fin 2) (Fin 2) ℂ | IsLeftWeaklyCommutative example17A b} ⊆
      {b : Matrix (Fin 2) (Fin 2) ℂ |
        k₁ • (example17A ^ 2 * b) = example17A * b * example17A ∧
          k₂ • (b * example17A ^ 2) = example17A * b * example17A}) :=
  fun hsub ↦ example17_not_mem_chenSheibaniFamily k₁ k₂ (hsub isLeftWeaklyCommutative_example17)

/-- `example17A` and `example17B` are not `example17B`-weakly commutative. -/
theorem not_isRightWeaklyCommutative_example17 :
    ¬ IsRightWeaklyCommutative example17A example17B := by
  rintro ⟨d, hd, -⟩
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hd
  simp [example17A, example17B, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example17A`. -/
noncomputable def example17OpA : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example17A

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example17B`. -/
noncomputable def example17OpB : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example17B

/-- Bounded operator on `EuclideanSpace ℂ (Fin 2)` corresponding to `example17C`. -/
noncomputable def example17OpC : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example17C

/-- Definitional unfolding of `example17OpA`. -/
theorem example17OpA_def :
    example17OpA = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example17A := rfl

/-- Definitional unfolding of `example17OpB`. -/
theorem example17OpB_def :
    example17OpB = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example17B := rfl

/-- Definitional unfolding of `example17OpC`. -/
theorem example17OpC_def :
    example17OpC = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) example17C := rfl

/-- `example17OpA` and `example17OpB` are `example17OpA`-weakly commutative in
$\mathcal{B}(\mathbb{C}^2)$. -/
theorem isLeftWeaklyCommutative_example17Op :
    IsLeftWeaklyCommutative example17OpA example17OpB :=
  ⟨example17OpC,
    by
      rw [example17OpA, example17OpB, example17OpC, ← map_mul, ← map_mul, example17A_mul_B],
    by
      rw [example17OpA, example17OpB, example17OpC, ← map_mul, ← map_mul, example17B_mul_A]⟩

/-- Operator form of $a^2 b = b a^2 \ne a b a$ in $\mathcal{B}(\mathbb{C}^2)$. -/
theorem example17Op_sq_mul_eq_and_ne :
    example17OpA ^ 2 * example17OpB = example17OpB * example17OpA ^ 2 ∧
      example17OpA ^ 2 * example17OpB ≠ example17OpA * example17OpB * example17OpA := by
  refine ⟨isLeftWeaklyCommutative_example17Op.sq_mul_eq, fun h ↦ ?_⟩
  apply example17_sq_mul_eq_and_ne.2
  apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
  rw [example17OpA, example17OpB, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at h
  exact h

/-- Operator form of the non-inclusion witness in $\mathcal{B}(\mathbb{C}^2)$. -/
theorem example17Op_not_mem_chenSheibaniFamily (k₁ k₂ : ℂ) :
    ¬ (k₁ • (example17OpA ^ 2 * example17OpB) = example17OpA * example17OpB * example17OpA ∧
      k₂ • (example17OpB * example17OpA ^ 2) = example17OpA * example17OpB * example17OpA) := by
  rintro ⟨h₁, h₂⟩
  refine example17_not_mem_chenSheibaniFamily k₁ k₂ ⟨?_, ?_⟩
  · apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    rw [example17OpA, example17OpB, ← map_pow, ← map_mul, ← map_smul, ← map_mul, ← map_mul] at h₁
    exact h₁
  · apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    rw [example17OpA, example17OpB, ← map_pow, ← map_mul, ← map_smul, ← map_mul, ← map_mul] at h₂
    exact h₂

/-- `example17OpA` and `example17OpB` are not `example17OpB`-weakly commutative in
$\mathcal{B}(\mathbb{C}^2)$. -/
theorem not_isRightWeaklyCommutative_example17Op :
    ¬ IsRightWeaklyCommutative example17OpA example17OpB := by
  rintro ⟨D, h₁, h₂⟩
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  refine not_isRightWeaklyCommutative_example17 ⟨e.symm D, ?_, ?_⟩
  · apply e.injective
    have h1' : e (example17A * example17B) = e (example17B * e.symm D) := by
      simpa [e, example17OpA, example17OpB] using h₁
    exact h1'
  · apply e.injective
    have h2' : e (example17B * example17A) = e (e.symm D * example17B) := by
      simpa [e, example17OpA, example17OpB] using h₂
    exact h2'

end Example17

/-! ### 3. Cline's Formula and Invertible Intertwining -/

section ClineMonoid

variable {A : Type*} [Monoid A]

private lemma mul_pow_succ_eq {a b : A} (k : ℕ) :
    (a * b) ^ (k + 1) = a * (b * a) ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (a * b) ^ (k + 2) = (a * b) ^ (k + 1) * (a * b) := pow_succ _ _
      _ = (a * (b * a) ^ k * b) * (a * b) := by rw [ih]
      _ = a * ((b * a) ^ k * (b * a)) * b := by simp only [mul_assoc]
      _ = a * (b * a) ^ (k + 1) * b := by rw [← pow_succ]

/-- **Cline's formula**: if $y$ is an index-$k$ Drazin inverse of $b a$ in a monoid $A$, then
$a y^2 b$ is an index-$(k + 1)$ Drazin inverse of $a b$. -/
theorem IsDrazinInverseOf.cline {a b y : A} {k : ℕ} (hy : IsDrazinInverseOf (b * a) y k) :
    IsDrazinInverseOf (a * b) (a * y ^ 2 * b) (k + 1) := by
  have hy2_left : b * a * y ^ 2 = y := by
    rw [sq, ← mul_assoc, hy.1.eq, hy.2.1]
  have hy2_right : y ^ 2 * (b * a) = y := by
    rw [sq, mul_assoc, ← hy.1.eq, ← mul_assoc y (b * a) y, hy.2.1]
  have h1 : (a * b) * (a * y ^ 2 * b) = a * y * b := by
    calc (a * b) * (a * y ^ 2 * b) = a * (b * a * y ^ 2) * b := by simp only [mul_assoc]
      _ = a * y * b := by rw [hy2_left]
  have h2 : (a * y ^ 2 * b) * (a * b) = a * y * b := by
    calc (a * y ^ 2 * b) * (a * b) = a * (y ^ 2 * (b * a)) * b := by simp only [mul_assoc]
      _ = a * y * b := by rw [hy2_right]
  refine ⟨h1.trans h2.symm, ?_, ?_⟩
  · calc (a * y ^ 2 * b) * (a * b) * (a * y ^ 2 * b) = (a * y * b) * (a * y ^ 2 * b) := by
          rw [h2]
      _ = a * ((y * (b * a) * y) * y) * b := by rw [sq]; simp only [mul_assoc]
      _ = a * y ^ 2 * b := by rw [hy.2.1, ← sq]
  · calc (a * b) ^ (k + 1) * (a * y ^ 2 * b) * (a * b) = (a * b) ^ (k + 1) * (a * y * b) := by
          rw [mul_assoc ((a * b) ^ (k + 1)), h2]
      _ = (a * (b * a) ^ k * b) * (a * y * b) := by rw [mul_pow_succ_eq]
      _ = a * ((b * a) ^ k * ((b * a) * y)) * b := by simp only [mul_assoc]
      _ = a * ((b * a) ^ k * (y * (b * a))) * b := by rw [hy.1.eq]
      _ = a * (((b * a) ^ k * y * (b * a))) * b := by simp only [mul_assoc]
      _ = a * (b * a) ^ k * b := by rw [hy.2.2, mul_assoc]
      _ = (a * b) ^ (k + 1) := (mul_pow_succ_eq k).symm

/-- **Cline's symmetry**: in any monoid $A$, $a b$ is Drazin invertible if and only if $b a$ is
Drazin invertible. -/
theorem isDrazinInvertible_mul_comm_iff (a b : A) :
    IsDrazinInvertible (a * b) ↔ IsDrazinInvertible (b * a) :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨b * y ^ 2 * a, k + 1, IsDrazinInverseOf.cline hy⟩,
    fun ⟨y, k, hy⟩ ↦ ⟨a * y ^ 2 * b, k + 1, IsDrazinInverseOf.cline hy⟩⟩

/-- If $a$ is Drazin invertible, $b, c$ are units, $a b = c a$, and $b a = a c$, then $a b$ is
Drazin invertible. -/
theorem isDrazinInvertible_mul_of_eq_mul_of_isUnit {a b c : A} (ha : IsDrazinInvertible a)
    (hb : IsUnit b) (hc : IsUnit c) (hab : a * b = c * a) (hba : b * a = a * c) :
    IsDrazinInvertible (a * b) := by
  have ha2b : Commute (a ^ 2) b :=
    IsLeftWeaklyCommutative.commute_sq_left ⟨c, hab, hba⟩
  have ha2c : Commute (a ^ 2) c :=
    (isLeftWeaklyCommutative_of_eq_mul_of_mul_eq hab hba).commute_sq_left
  have hsq : (a * b) ^ 2 = a ^ 2 * (c * b) := by
    calc (a * b) ^ 2 = a * (b * a) * b := by rw [sq]; simp only [mul_assoc]
      _ = a * (a * c) * b := by rw [hba]
      _ = a ^ 2 * (c * b) := by rw [sq]; simp only [mul_assoc]
  exact (isDrazinInvertible_pow_iff (by omega : 1 ≤ 2)).mp
    (hsq ▸ (ha.pow 2).mul_of_commute (hc.mul hb).isDrazinInvertible (ha2c.mul_right ha2b))

/-- If $a$ is Drazin invertible, $b, c$ are units, $a b = c a$, and $b a = a c$, then $b a$ is
Drazin invertible. -/
theorem isDrazinInvertible_mul_left_of_eq_mul_of_isUnit {a b c : A} (ha : IsDrazinInvertible a)
    (hb : IsUnit b) (hc : IsUnit c) (hab : a * b = c * a) (hba : b * a = a * c) :
    IsDrazinInvertible (b * a) :=
  (isDrazinInvertible_mul_comm_iff a b).mp
    (isDrazinInvertible_mul_of_eq_mul_of_isUnit ha hb hc hab hba)

end ClineMonoid

/-- Unconditional **Cline's Drazin-inverse formula**: $(a b)^d = a (b a)^d{}^2 b$ in any monoid
with zero. -/
theorem drazinInverse_mul_comm {A : Type*} [MonoidWithZero A] (a b : A) :
    drazinInverse (a * b) = a * drazinInverse (b * a) ^ 2 * b := by
  by_cases h : IsDrazinInvertible (b * a)
  · exact (IsDrazinInverseOf.cline h.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have h' : ¬ IsDrazinInvertible (a * b) :=
      mt (isDrazinInvertible_mul_comm_iff a b).mp h
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible h',
      drazinInverse_eq_zero_of_not_isDrazinInvertible h, zero_pow (by decide), mul_zero, zero_mul]

/-! ### 4. Nilpotency and Unit-Perturbation Engines -/

section NilpotencyEngines

private lemma pow_eq_zero_of_le {A : Type*} [MonoidWithZero A] {a : A} {k n : ℕ}
    (hk : a ^ k = 0) (hkn : k ≤ n) : a ^ n = 0 := by
  rw [← Nat.add_sub_of_le hkn, pow_add, hk, zero_mul]

/-- If $a, b$ are nilpotent in a semiring $A$ and $a b = 0$, then $a + b$ is nilpotent. -/
theorem isNilpotent_add_of_mul_eq_zero {A : Type*} [Semiring A] {a b : A}
    (ha : IsNilpotent a) (hb : IsNilpotent b) (hab : a * b = 0) : IsNilpotent (a + b) := by
  have hexp : ∀ n : ℕ, (a + b) ^ n = ∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
      have hfirst : (∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j) * a) =
          ∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n + 1 - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc, ← pow_succ, Nat.sub_add_comm hjn]
      have hsecond : (∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j) * b) =
          b ^ (n + 1) * a ^ 0 := by
        rw [Finset.sum_range_succ]
        have hhead : (∑ j ∈ Finset.range n, b ^ j * a ^ (n - j) * b) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hjn)
          rw [mul_assoc, hd, pow_succ, mul_assoc (a ^ d), hab, mul_zero, mul_zero]
        rw [hhead, zero_add, Nat.sub_self, pow_zero, mul_one, ← pow_succ, mul_one]
      rw [hfirst, hsecond]
      conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self]
  rcases ha with ⟨k₁, hk₁⟩
  rcases hb with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂, ?_⟩
  rw [hexp]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : k₂ ≤ j
  · rw [pow_eq_zero_of_le hk₂ hjk, zero_mul]
  · have hle : k₁ ≤ k₁ + k₂ - j := by omega
    rw [pow_eq_zero_of_le hk₁ hle, mul_zero]

/-- If $a, b$ are $a$-weakly commutative in a monoid with zero $A$ and $a$ is nilpotent, then
$a b$ is nilpotent. -/
theorem IsLeftWeaklyCommutative.isNilpotent_mul_of_left {A : Type*} [MonoidWithZero A]
    {a b : A} (h : IsLeftWeaklyCommutative a b) (ha : IsNilpotent a) : IsNilpotent (a * b) := by
  rcases h with ⟨c, h1, h2⟩
  have hshift : ∀ k : ℕ, ∃ t : A, (t = b ∨ t = c) ∧ b * a ^ k = a ^ k * t := by
    intro k
    induction k with
    | zero => exact ⟨b, Or.inl rfl, by simp⟩
    | succ k ih =>
      rcases ih with ⟨t, rfl | rfl, heq⟩
      · exact ⟨c, Or.inr rfl, by
          rw [pow_succ, ← mul_assoc, heq, mul_assoc, h2, ← mul_assoc, ← pow_succ]⟩
      · exact ⟨b, Or.inl rfl, by
          rw [pow_succ, ← mul_assoc, heq, mul_assoc, ← h1, ← mul_assoc, ← pow_succ]⟩
  have hpow : ∀ k : ℕ, ∃ d : A, (a * b) ^ k = a ^ k * d := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      rcases ih with ⟨d, hd⟩
      rcases hshift k with ⟨t, _, ht⟩
      refine ⟨t * d, ?_⟩
      calc (a * b) ^ (k + 1) = (a * b) * (a * b) ^ k := pow_succ' (a * b) k
        _ = a * (b * a ^ k) * d := by rw [hd]; simp only [mul_assoc]
        _ = a * (a ^ k * t) * d := by rw [ht]
        _ = a ^ (k + 1) * (t * d) := by rw [pow_succ']; simp only [mul_assoc]
  rcases ha with ⟨k, hk⟩
  rcases hpow k with ⟨d, hd⟩
  exact ⟨k, by rw [hd, hk, zero_mul]⟩

/-- If $a, b$ are $b$-weakly commutative in a monoid with zero $A$ and $b$ is nilpotent, then
$a b$ is nilpotent. -/
theorem IsRightWeaklyCommutative.isNilpotent_mul_of_right {A : Type*} [MonoidWithZero A]
    {a b : A} (h : IsRightWeaklyCommutative a b) (hb : IsNilpotent b) : IsNilpotent (a * b) := by
  have hba : IsLeftWeaklyCommutative b a :=
    (isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp h
  rcases hba.isNilpotent_mul_of_left hb with ⟨k, hk⟩
  exact ⟨k + 1, by rw [mul_pow_succ_eq, hk, mul_zero, zero_mul]⟩

/-- If $a, b$ are nilpotent and $b$-weakly commutative in a semiring $A$, then $a + b$ is
nilpotent. -/
theorem IsRightWeaklyCommutative.isNilpotent_add {A : Type*} [Semiring A] {a b : A}
    (h : IsRightWeaklyCommutative a b) (ha : IsNilpotent a) (hb : IsNilpotent b) :
    IsNilpotent (a + b) := by
  rcases h with ⟨c, h1, h2⟩
  rcases ha with ⟨k₁, hk₁⟩
  rcases hb with ⟨k₂, hk₂⟩
  rcases eq_or_ne k₁ 0 with rfl | hk₁_ne
  · refine ⟨1, ?_⟩
    have h10 : (1 : A) = 0 := by simpa using hk₁
    rw [pow_one, ← mul_one (a + b), h10, mul_zero]
  have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero hk₁_ne
  let S : Submonoid A := Submonoid.closure {a, c}
  have hS_comm : ∀ u ∈ S, ∃ u' ∈ S, u * b = b * u' := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨c, Submonoid.subset_closure (by simp), h1⟩
      · exact ⟨a, Submonoid.subset_closure (by simp), h2.symm⟩
    | one => exact ⟨1, S.one_mem, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨x', hx', hxb⟩
      rcases ihy with ⟨y', hy', hyb⟩
      exact ⟨x' * y', S.mul_mem hx' hy', by rw [mul_assoc, hyb, ← mul_assoc, hxb, mul_assoc]⟩
  let W : ℕ → AddSubmonoid A := fun m ↦ AddSubmonoid.closure
    {x : A | ∃ q r : ℕ, ∃ u ∈ S, r < k₁ ∧ m ≤ k₁ * q + r ∧ x = b ^ q * u * a ^ r}
  have haS : a ∈ S := Submonoid.subset_closure (by simp)
  have hW_step : ∀ m : ℕ, ∀ x ∈ W m, x * (a + b) ∈ W (m + 1) := by
    intro m x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨q, r, u, hu, hr, hm, rfl⟩
      rw [mul_add]
      refine AddSubmonoid.add_mem _ ?_ ?_
      · by_cases hr' : r + 1 = k₁
        · have hz : b ^ q * u * a ^ r * a = 0 := by
            rw [mul_assoc, ← pow_succ, hr', hk₁, mul_zero]
          rw [hz]
          exact (W (m + 1)).zero_mem
        · refine AddSubmonoid.subset_closure ⟨q, r + 1, u, hu, by omega, by omega, ?_⟩
          rw [mul_assoc, ← pow_succ]
      · obtain ⟨u', hu', hub⟩ := hS_comm (u * a ^ r) (S.mul_mem hu (S.pow_mem haS r))
        have hle : m + 1 ≤ k₁ * (q + 1) + 0 := by nlinarith
        refine AddSubmonoid.subset_closure ⟨q + 1, 0, u', hu', hk₁_pos, hle, ?_⟩
        calc b ^ q * u * a ^ r * b = b ^ q * (u * a ^ r * b) := by simp only [mul_assoc]
          _ = b ^ q * (b * u') := by rw [hub]
          _ = b ^ (q + 1) * u' * a ^ 0 := by rw [pow_succ, pow_zero, mul_one, mul_assoc]
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul]; exact (W (m + 1)).add_mem ihx ihy
  have hpow_mem : ∀ m : ℕ, (a + b) ^ m ∈ W m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact AddSubmonoid.subset_closure ⟨0, 0, 1, S.one_mem, hk₁_pos, le_rfl, by simp⟩
    | succ m ih =>
      rw [pow_succ]
      exact hW_step m _ ih
  have hW_zero : ∀ z ∈ W (k₁ * k₂), z = 0 := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem _ hx =>
      rcases hx with ⟨q, r, u, _, hr, hge, rfl⟩
      have hq : k₂ ≤ q := by
        by_contra! hq_lt
        have hlt : k₁ * q + r < k₁ * k₂ := by
          calc k₁ * q + r < k₁ * q + k₁ := by omega
            _ = k₁ * (q + 1) := by ring
            _ ≤ k₁ * k₂ := Nat.mul_le_mul_left k₁ hq_lt
        omega
      rw [pow_eq_zero_of_le hk₂ hq, zero_mul, zero_mul]
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
  exact ⟨k₁ * k₂, hW_zero _ (hpow_mem (k₁ * k₂))⟩

/-- If $a, b$ are nilpotent and $\{a, b\}$-weakly commutative in a semiring $A$, then $a + b$ is
nilpotent. -/
theorem IsWeaklyCommutativePair.isNilpotent_add {A : Type*} [Semiring A] {a b : A}
    (h : IsWeaklyCommutativePair a b) (ha : IsNilpotent a) (hb : IsNilpotent b) :
    IsNilpotent (a + b) :=
  h.2.isNilpotent_add ha hb

/-- Nonzero, non-commuting operator counterexample in $\mathcal{B}(\mathbb{C}^2)$ showing that
omitting nilpotency of $A$ renders sum nilpotency false even under $\{A, B\}$-weak commutativity:
$A = \mathrm{diag}(1, -1)$ and $B = E_{01}$ satisfy $A B = -B A$ and $B^2 = 0$, while
$(A + B)^2 = I$. -/
theorem not_isNilpotent_add_of_isRightWeaklyCommutative_of_isNilpotent_right :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ B ≠ 0 ∧ A * B ≠ B * A ∧ IsWeaklyCommutativePair A B ∧
        IsNilpotent B ∧ ¬ IsNilpotent (A + B) := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let MA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
  let MB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  have hMA_mul_MB : MA * MB = -(MB * MA) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MA, MB, Matrix.mul_apply, Fin.sum_univ_two]
  have hMB_sq : MB ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MB, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsum_sq : (MA + MB) ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MA, MB, sq, Matrix.mul_apply, Fin.sum_univ_two]
  let A := e MA
  let B := e MB
  have hAB_neg : A * B = -(B * A) := by
    calc A * B = e (MA * MB) := (map_mul e MA MB).symm
      _ = e (-(MB * MA)) := congrArg e hMA_mul_MB
      _ = -(B * A) := by rw [map_neg, map_mul]
  refine ⟨A, B, ?_, ?_, ?_, isWeaklyCommutativePair_iff.mpr
      ⟨⟨-B, by rw [neg_mul, hAB_neg], by rw [mul_neg, hAB_neg, neg_neg]⟩,
        ⟨-A, by rw [mul_neg, ← hAB_neg], by rw [neg_mul, hAB_neg, neg_neg]⟩⟩,
    ⟨2, by simpa [B, ← map_pow] using congrArg e hMB_sq⟩, ?_⟩
  · intro hA0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
      (e.injective (hA0.trans (map_zero e).symm))
    simp [MA] at h00
  · intro hB0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (e.injective (hB0.trans (map_zero e).symm))
    simp [MB] at h01
  · intro hcomm
    have hmat : MA * MB = MB * MA := e.injective (by simpa [A, B, ← map_mul] using hcomm)
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
    simp [MA, MB, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · rintro ⟨k, hk⟩
    have hkmat : (MA + MB) ^ k = 0 := e.injective (by
      simpa [A, B, ← map_add, ← map_pow] using hk.trans (map_zero e).symm)
    cases k with
    | zero =>
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hkmat
      simp at h00
    | succ m =>
      have hpow1 : (MA + MB) ^ (2 * (m + 1)) = 1 := by rw [pow_mul, hsum_sq, one_pow]
      have hpow0 : (MA + MB) ^ (2 * (m + 1)) = 0 := by
        rw [mul_comm, pow_mul, hkmat, zero_pow (by decide)]
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hpow1.symm.trans hpow0)
      simp at h00

/-- If $a \in A^\times$, $b$ is nilpotent, $a, b$ are $b$-weakly commutative, and $a^2 b = b a^2$,
then $a + b \in A^\times$. -/
theorem isUnit_add_of_isRightWeaklyCommutative_of_commute_sq {A : Type*} [Ring A] {a b : A}
    (ha : IsUnit a) (hb : IsNilpotent b) (hbc : IsRightWeaklyCommutative a b)
    (ha2 : Commute (a ^ 2) b) : IsUnit (a + b) := by
  have hab_nil : IsNilpotent (a * b) := hbc.isNilpotent_mul_of_right hb
  have hau_comm : Commute ((↑ha.unit⁻¹ : A) ^ 2) (a * b) := by
    have ha_comm_u : Commute (↑ha.unit⁻¹ : A) a :=
      Commute.units_inv_left (Commute.refl a).symm
    have h2 : Commute ((↑ha.unit⁻¹ : A) ^ 2) b := by
      have hsq_u : (↑(ha.unit ^ 2)⁻¹ : A) = (↑ha.unit⁻¹ : A) ^ 2 := by
        rw [← inv_pow, Units.val_pow_eq_pow_val]
      rw [← hsq_u]
      refine Commute.units_inv_left ?_
      rw [Units.val_pow_eq_pow_val, ha.unit_spec]
      exact ha2
    exact (ha_comm_u.pow_left 2).mul_right h2
  have hterm : IsNilpotent ((↑ha.unit⁻¹ : A) ^ 2 * (a * b)) :=
    hau_comm.isNilpotent_mul_left hab_nil
  have hunit_fac : IsUnit (1 + (↑ha.unit⁻¹ : A) ^ 2 * (a * b)) := hterm.isUnit_one_add
  have heq : a * (1 + (↑ha.unit⁻¹ : A) ^ 2 * (a * b)) = a + b := by
    calc a * (1 + (↑ha.unit⁻¹ : A) ^ 2 * (a * b))
        = a + a * ((↑ha.unit⁻¹ : A) * (↑ha.unit⁻¹ : A) * (a * b)) := by
          rw [mul_add, mul_one, sq]
      _ = a + (a * (↑ha.unit⁻¹ : A)) * ((↑ha.unit⁻¹ : A) * a) * b := by
          simp only [mul_assoc]
      _ = a + b := by
          rw [ha.mul_val_inv, one_mul, ha.val_inv_mul, one_mul]
  rw [← heq]
  exact ha.mul hunit_fac

/-- If $a \in A^\times$, $b$ is nilpotent, and $a, b$ are $\{a, b\}$-weakly commutative, then
$a + b \in A^\times$. -/
theorem IsWeaklyCommutativePair.isUnit_add_of_isUnit_of_isNilpotent {A : Type*} [Ring A]
    {a b : A} (h : IsWeaklyCommutativePair a b) (ha : IsUnit a) (hb : IsNilpotent b) :
    IsUnit (a + b) :=
  isUnit_add_of_isRightWeaklyCommutative_of_commute_sq ha hb h.2 h.1.commute_sq_left

end NilpotencyEngines

/-! ### 5. Lower Triangular $2 \times 2$ Block Bounded Linear Operators -/

section LowerTriangularBlock

variable {𝕜 X₁ X₂ : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]

/-- Lower-triangular $2 \times 2$ block bounded linear operator
$\begin{bmatrix} A_1 & 0 \\ A_3 & A_2 \end{bmatrix}$ on $X_1 \times X_2$. -/
def lowerTriangularBlockCLM (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂) (A₂ : X₂ →L[𝕜] X₂) :
    (X₁ × X₂) →L[𝕜] (X₁ × X₂) :=
  (A₁.comp (ContinuousLinearMap.fst 𝕜 X₁ X₂)).prod
    (A₃.comp (ContinuousLinearMap.fst 𝕜 X₁ X₂) + A₂.comp (ContinuousLinearMap.snd 𝕜 X₁ X₂))

/-- Definitional unfolding of `lowerTriangularBlockCLM`. -/
theorem lowerTriangularBlockCLM_def (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) :
    lowerTriangularBlockCLM A₁ A₃ A₂ =
      (A₁.comp (ContinuousLinearMap.fst 𝕜 X₁ X₂)).prod
        (A₃.comp (ContinuousLinearMap.fst 𝕜 X₁ X₂) +
          A₂.comp (ContinuousLinearMap.snd 𝕜 X₁ X₂)) := rfl

/-- Pointwise evaluation of `lowerTriangularBlockCLM`. -/
@[simp, grind =] theorem lowerTriangularBlockCLM_apply (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) (p : X₁ × X₂) :
    lowerTriangularBlockCLM A₁ A₃ A₂ p = (A₁ p.1, A₃ p.1 + A₂ p.2) := rfl

/-- Zero as a lower-triangular block operator. -/
theorem lowerTriangularBlockCLM_zero :
    lowerTriangularBlockCLM (0 : X₁ →L[𝕜] X₁) (0 : X₁ →L[𝕜] X₂) (0 : X₂ →L[𝕜] X₂) = 0 := by
  ext p <;> simp

/-- Identity as a lower-triangular block operator. -/
theorem lowerTriangularBlockCLM_one :
    lowerTriangularBlockCLM (1 : X₁ →L[𝕜] X₁) (0 : X₁ →L[𝕜] X₂) (1 : X₂ →L[𝕜] X₂) = 1 := by
  ext p <;> simp

/-- Diagonal lower-triangular block operator equals `ContinuousLinearMap.prodMap`. -/
theorem lowerTriangularBlockCLM_zero_eq_prodMap (A₁ : X₁ →L[𝕜] X₁) (A₂ : X₂ →L[𝕜] X₂) :
    lowerTriangularBlockCLM A₁ 0 A₂ = A₁.prodMap A₂ := by
  ext p <;> simp

/-- Multiplication law for lower-triangular $2 \times 2$ block operators. -/
@[simp] theorem lowerTriangularBlockCLM_mul (A₁ B₁ : X₁ →L[𝕜] X₁) (A₃ B₃ : X₁ →L[𝕜] X₂)
    (A₂ B₂ : X₂ →L[𝕜] X₂) :
    lowerTriangularBlockCLM A₁ A₃ A₂ * lowerTriangularBlockCLM B₁ B₃ B₂ =
      lowerTriangularBlockCLM (A₁ * B₁) (A₃.comp B₁ + A₂.comp B₃) (A₂ * B₂) := by
  apply ContinuousLinearMap.ext
  intro p
  ext
  · simp [mul_apply_eq_comp]
  · simp [mul_apply_eq_comp, map_add, add_assoc]

/-- Subtraction law for lower-triangular $2 \times 2$ block operators. -/
@[simp] theorem lowerTriangularBlockCLM_sub (A₁ B₁ : X₁ →L[𝕜] X₁) (A₃ B₃ : X₁ →L[𝕜] X₂)
    (A₂ B₂ : X₂ →L[𝕜] X₂) :
    lowerTriangularBlockCLM A₁ A₃ A₂ - lowerTriangularBlockCLM B₁ B₃ B₂ =
      lowerTriangularBlockCLM (A₁ - B₁) (A₃ - B₃) (A₂ - B₂) := by
  apply ContinuousLinearMap.ext
  intro p
  ext
  · simp
  · simp; abel

private lemma lowerTriangularBlockCLM_pow_exists (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) (n : ℕ) :
    ∃ M₃ : X₁ →L[𝕜] X₂,
      (lowerTriangularBlockCLM A₁ A₃ A₂) ^ n = lowerTriangularBlockCLM (A₁ ^ n) M₃ (A₂ ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero, pow_zero, pow_zero, lowerTriangularBlockCLM_one]⟩
  | succ n ih =>
    rcases ih with ⟨M₃, hM₃⟩
    refine ⟨M₃.comp A₁ + (A₂ ^ n).comp A₃, ?_⟩
    rw [pow_succ, hM₃, lowerTriangularBlockCLM_mul, ← pow_succ, ← pow_succ]

private lemma isNilpotent_lowerTriangularBlockCLM {N₁ : X₁ →L[𝕜] X₁} {N₃ : X₁ →L[𝕜] X₂}
    {N₂ : X₂ →L[𝕜] X₂} (h₁ : IsNilpotent N₁) (h₂ : IsNilpotent N₂) :
    IsNilpotent (lowerTriangularBlockCLM N₁ N₃ N₂) := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  obtain ⟨U, hU⟩ := lowerTriangularBlockCLM_pow_exists N₁ N₃ N₂ k₁
  obtain ⟨V, hV⟩ := lowerTriangularBlockCLM_pow_exists N₁ N₃ N₂ k₂
  refine ⟨k₂ + k₁, ?_⟩
  rw [pow_add, hV, hU, hk₁, hk₂, lowerTriangularBlockCLM_mul, mul_zero, zero_mul]
  ext p <;> simp

/-- The $(2, 1)$ corner block $C$ in the Drazin inverse of a lower-triangular $2 \times 2$ block
operator $\begin{bmatrix} A_1 & 0 \\ A_3 & A_2 \end{bmatrix}$. -/
noncomputable def lowerTriangularDrazinCorner
    (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂) (A₂ : X₂ →L[𝕜] X₂) : X₁ →L[𝕜] X₂ :=
  (∑ n ∈ Finset.range (drazinIndex A₁),
      (drazinInverse A₂ ^ (n + 2)).comp (A₃.comp (A₁ ^ n * drazinSpectralIdempotent A₁))) +
    (∑ n ∈ Finset.range (drazinIndex A₂),
      (drazinSpectralIdempotent A₂ * A₂ ^ n).comp (A₃.comp (drazinInverse A₁ ^ (n + 2)))) -
    (drazinInverse A₂).comp (A₃.comp (drazinInverse A₁))

/-- Definitional unfolding of `lowerTriangularDrazinCorner`. -/
theorem lowerTriangularDrazinCorner_def
    (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂) (A₂ : X₂ →L[𝕜] X₂) :
    lowerTriangularDrazinCorner A₁ A₃ A₂ =
      (∑ n ∈ Finset.range (drazinIndex A₁),
          (drazinInverse A₂ ^ (n + 2)).comp (A₃.comp (A₁ ^ n * drazinSpectralIdempotent A₁))) +
        (∑ n ∈ Finset.range (drazinIndex A₂),
          (drazinSpectralIdempotent A₂ * A₂ ^ n).comp (A₃.comp (drazinInverse A₁ ^ (n + 2)))) -
        (drazinInverse A₂).comp (A₃.comp (drazinInverse A₁)) := rfl

/-- Explicit expression of `lowerTriangularDrazinCorner` using $I - A_1 A_1^D$ and
$I - A_2 A_2^D$. -/
theorem lowerTriangularDrazinCorner_eq (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) :
    lowerTriangularDrazinCorner A₁ A₃ A₂ =
      (∑ n ∈ Finset.range (drazinIndex A₁),
          (drazinInverse A₂ ^ (n + 2)).comp
            (A₃.comp (A₁ ^ n * (1 - A₁ * drazinInverse A₁)))) +
        (∑ n ∈ Finset.range (drazinIndex A₂),
          ((1 - A₂ * drazinInverse A₂) * A₂ ^ n).comp
            (A₃.comp (drazinInverse A₁ ^ (n + 2)))) -
        (drazinInverse A₂).comp (A₃.comp (drazinInverse A₁)) := by
  simp only [lowerTriangularDrazinCorner, drazinSpectralIdempotent_def]

private lemma comp_sum_finset {R M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁]
    [Module R M₁] [TopologicalSpace M₁] [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]
    [ContinuousAdd M₂] [AddCommMonoid M₃] [Module R M₃] [TopologicalSpace M₃] [ContinuousAdd M₃]
    {ι : Type*} (f : M₂ →L[R] M₃) (s : Finset ι) (g : ι → M₁ →L[R] M₂) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih]

private lemma sum_finset_comp {R M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁]
    [Module R M₁] [TopologicalSpace M₁] [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]
    [AddCommMonoid M₃] [Module R M₃] [TopologicalSpace M₃] [ContinuousAdd M₃]
    {ι : Type*} (s : Finset ι) (f : ι → M₂ →L[R] M₃) (g : M₁ →L[R] M₂) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih]

private lemma pow_drazinIndex_mul_drazinSpectralIdempotent {R : Type*} [Ring R] {a : R}
    (ha : IsDrazinInvertible a) :
    a ^ drazinIndex a * drazinSpectralIdempotent a = 0 := by
  have h := ha.isDrazinInverseOf_drazinInverse.pow_mul_self
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse a).eq,
    ← mul_assoc, h, sub_self]

private lemma drazinSpectralIdempotent_mul_pow_drazinIndex {R : Type*} [Ring R] {a : R}
    (ha : IsDrazinInvertible a) :
    drazinSpectralIdempotent a * a ^ drazinIndex a = 0 := by
  rw [(commute_drazinSpectralIdempotent a).symm.pow_right (drazinIndex a),
    pow_drazinIndex_mul_drazinSpectralIdempotent ha]

private lemma drazinInverse_pow_mul_drazinInverse_mul {R : Type*} [Ring R] (a : R) (n : ℕ) :
    drazinInverse a ^ (n + 1) * (drazinInverse a * a) = drazinInverse a ^ (n + 1) := by
  rw [pow_succ, mul_assoc, ← (commute_drazinInverse a).eq,
    ← mul_assoc (drazinInverse a), drazinInverse_mul_self]

private lemma isDrazinInverseOf_lowerTriangularBlockCLM
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (h₁ : IsDrazinInvertible A₁) (h₂ : IsDrazinInvertible A₂) :
    IsDrazinInvertible (lowerTriangularBlockCLM A₁ A₃ A₂) ∧
      drazinInverse (lowerTriangularBlockCLM A₁ A₃ A₂) =
        lowerTriangularBlockCLM (drazinInverse A₁)
          (lowerTriangularDrazinCorner A₁ A₃ A₂) (drazinInverse A₂) := by
  let D₁ := drazinInverse A₁
  let D₂ := drazinInverse A₂
  let P₁ := drazinSpectralIdempotent A₁
  let P₂ := drazinSpectralIdempotent A₂
  let k₁ := drazinIndex A₁
  let k₂ := drazinIndex A₂
  let S₁ : X₁ →L[𝕜] X₂ :=
    ∑ n ∈ Finset.range k₁, (D₂ ^ (n + 2)).comp (A₃.comp (A₁ ^ n * P₁))
  let S₂ : X₁ →L[𝕜] X₂ :=
    ∑ n ∈ Finset.range k₂, (P₂ * A₂ ^ n).comp (A₃.comp (D₁ ^ (n + 2)))
  let T : X₁ →L[𝕜] X₂ := D₂.comp (A₃.comp D₁)
  let C := lowerTriangularDrazinCorner A₁ A₃ A₂
  have hC_def : C = S₁ + S₂ - T := rfl
  let M := lowerTriangularBlockCLM A₁ A₃ A₂
  let X := lowerTriangularBlockCLM D₁ C D₂
  have hS₁_diff : A₂.comp S₁ - S₁.comp A₁ = D₂.comp (A₃.comp P₁) := by
    let f₁ : ℕ → X₁ →L[𝕜] X₂ := fun n ↦ (D₂ ^ (n + 1)).comp (A₃.comp (A₁ ^ n * P₁))
    have hA₂S₁ : A₂.comp S₁ = ∑ n ∈ Finset.range k₁, f₁ n := by
      rw [comp_sum_finset]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← ContinuousLinearMap.comp_assoc, show A₂.comp (D₂ ^ (n + 2)) = A₂ * D₂ ^ (n + 2)
        from rfl, pow_succ' D₂ (n + 1), ← mul_assoc,
        ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse A₂, sub_mul, one_mul]
      have hP₂D : P₂ * D₂ ^ (n + 1) = 0 := by
        rw [pow_succ', ← mul_assoc, drazinSpectralIdempotent_mul_drazinInverse, zero_mul]
      rw [hP₂D, sub_zero]
    have hS₁A₁ : S₁.comp A₁ = ∑ n ∈ Finset.range k₁, f₁ (n + 1) := by
      rw [sum_finset_comp]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [f₁, ContinuousLinearMap.comp_assoc]
      congr 2
      ext x
      simp only [ContinuousLinearMap.comp_apply]
      have hmul : A₁ ^ n * P₁ * A₁ = A₁ ^ (n + 1) * P₁ := by
        rw [mul_assoc, ← (commute_drazinSpectralIdempotent A₁).eq, ← mul_assoc, ← pow_succ]
      change (A₁ ^ n * P₁ * A₁) x = (A₁ ^ (n + 1) * P₁) x
      rw [hmul]
    rw [hA₂S₁, hS₁A₁]
    have htele := Finset.sum_range_sub' f₁ k₁
    rw [Finset.sum_sub_distrib] at htele
    rw [htele]
    have hk₁_zero : f₁ k₁ = 0 := by
      simp only [f₁, P₁, k₁, pow_drazinIndex_mul_drazinSpectralIdempotent h₁]
      ext x; simp
    rw [hk₁_zero, sub_zero]
    simp [f₁]
  have hS₂_diff : A₂.comp S₂ - S₂.comp A₁ = -P₂.comp (A₃.comp D₁) := by
    let f₂ : ℕ → X₁ →L[𝕜] X₂ := fun n ↦ (P₂ * A₂ ^ n).comp (A₃.comp (D₁ ^ (n + 1)))
    have hA₂S₂ : A₂.comp S₂ = ∑ n ∈ Finset.range k₂, f₂ (n + 1) := by
      rw [comp_sum_finset]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← ContinuousLinearMap.comp_assoc]
      have hmul : A₂ * (P₂ * A₂ ^ n) = P₂ * A₂ ^ (n + 1) := by
        rw [← mul_assoc, (commute_drazinSpectralIdempotent A₂).eq, mul_assoc, ← pow_succ']
      change (A₂ * (P₂ * A₂ ^ n)).comp (A₃.comp (D₁ ^ (n + 2))) = f₂ (n + 1)
      rw [hmul]
    have hS₂A₁ : S₂.comp A₁ = ∑ n ∈ Finset.range k₂, f₂ n := by
      rw [sum_finset_comp]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [f₂, ContinuousLinearMap.comp_assoc]
      congr 2
      ext x
      simp only [ContinuousLinearMap.comp_apply]
      have hmul : drazinInverse A₁ ^ (n + 2) * A₁ = drazinInverse A₁ ^ (n + 1) := by
        rw [pow_succ (drazinInverse A₁) (n + 1), mul_assoc,
          drazinInverse_pow_mul_drazinInverse_mul]
      change (D₁ ^ (n + 2) * A₁) x = (D₁ ^ (n + 1)) x
      rw [show D₁ ^ (n + 2) * A₁ = drazinInverse A₁ ^ (n + 2) * A₁ from rfl, hmul]
    rw [hA₂S₂, hS₂A₁]
    have htele := Finset.sum_range_sub f₂ k₂
    rw [Finset.sum_sub_distrib] at htele
    rw [htele]
    have hk₂_zero : f₂ k₂ = 0 := by
      simp only [f₂, P₂, k₂, drazinSpectralIdempotent_mul_pow_drazinIndex h₂]
      ext x; simp
    rw [hk₂_zero, zero_sub]
    simp [f₂]
  have hT_diff : A₂.comp T - T.comp A₁ =
      A₃.comp D₁ - P₂.comp (A₃.comp D₁) - D₂.comp A₃ + D₂.comp (A₃.comp P₁) := by
    have h1 : A₂.comp T = A₃.comp D₁ - P₂.comp (A₃.comp D₁) := by
      ext x
      simp only [T, sub_apply, ContinuousLinearMap.comp_apply]
      have hA₂D₂ : A₂ * D₂ = 1 - P₂ :=
        (one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse A₂).symm
      calc A₂ (D₂ (A₃ (D₁ x))) = (A₂ * D₂) (A₃ (D₁ x)) := rfl
        _ = (1 - P₂) (A₃ (D₁ x)) := by rw [hA₂D₂]
        _ = A₃ (D₁ x) - P₂ (A₃ (D₁ x)) := by simp
    have h2 : T.comp A₁ = D₂.comp A₃ - D₂.comp (A₃.comp P₁) := by
      ext x
      simp only [T, sub_apply, ContinuousLinearMap.comp_apply]
      have hD₁A₁ : D₁ * A₁ = 1 - P₁ := by
        rw [← (commute_drazinInverse A₁).eq,
          ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse A₁]
      calc D₂ (A₃ (D₁ (A₁ x))) = D₂ (A₃ ((D₁ * A₁) x)) := rfl
        _ = D₂ (A₃ ((1 - P₁) x)) := by rw [hD₁A₁]
        _ = D₂ (A₃ (x - P₁ x)) := by simp
        _ = D₂ (A₃ x) - D₂ (A₃ (P₁ x)) := by rw [map_sub, map_sub]
    rw [h1, h2]
    abel
  have hcomm_21 : A₃.comp D₁ + A₂.comp C = C.comp A₁ + D₂.comp A₃ := by
    have hC_diff : A₂.comp C - C.comp A₁ = D₂.comp A₃ - A₃.comp D₁ := by
      rw [hC_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp]
      calc A₂.comp S₁ + A₂.comp S₂ - A₂.comp T - (S₁.comp A₁ + S₂.comp A₁ - T.comp A₁)
          = (A₂.comp S₁ - S₁.comp A₁) + (A₂.comp S₂ - S₂.comp A₁) - (A₂.comp T - T.comp A₁) := by
            abel
        _ = D₂.comp A₃ - A₃.comp D₁ := by rw [hS₁_diff, hS₂_diff, hT_diff]; abel
    rw [sub_eq_sub_iff_add_eq_add] at hC_diff
    calc A₃.comp D₁ + A₂.comp C = A₂.comp C + A₃.comp D₁ := add_comm _ _
      _ = D₂.comp A₃ + C.comp A₁ := hC_diff
      _ = C.comp A₁ + D₂.comp A₃ := add_comm _ _
  have hcomm : Commute M X := by
    rw [Commute, SemiconjBy]
    simp only [M, X, lowerTriangularBlockCLM_mul, hcomm_21]
    rw [show A₁ * D₁ = D₁ * A₁ from (commute_drazinInverse A₁).eq,
      show A₂ * D₂ = D₂ * A₂ from (commute_drazinInverse A₂).eq]
  have hS₁P₁ : S₁.comp P₁ = S₁ := by
    rw [sum_finset_comp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [ContinuousLinearMap.comp_assoc]
    congr 2
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    have hmul : A₁ ^ n * P₁ * P₁ = A₁ ^ n * P₁ := by
      rw [mul_assoc, (isIdempotentElem_drazinSpectralIdempotent A₁).eq]
    change (A₁ ^ n * P₁ * P₁) x = (A₁ ^ n * P₁) x
    rw [hmul]
  have hS₂P₁ : S₂.comp P₁ = 0 := by
    rw [sum_finset_comp]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    ext x
    have h0 : D₁ ^ (n + 2) * P₁ = 0 := by
      rw [pow_succ D₁ (n + 1), mul_assoc, drazinInverse_mul_drazinSpectralIdempotent, mul_zero]
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    rw [show (D₁ ^ (n + 2)) (P₁ x) = (D₁ ^ (n + 2) * P₁) x from rfl, h0, zero_apply, map_zero,
      map_zero]
  have hTP₁ : T.comp P₁ = 0 := by
    ext x
    simp only [T, ContinuousLinearMap.comp_apply, zero_apply]
    rw [show D₁ (P₁ x) = (D₁ * P₁) x from rfl, drazinInverse_mul_drazinSpectralIdempotent,
      zero_apply, map_zero, map_zero]
  have hCP₁ : C.comp P₁ = S₁ := by
    rw [hC_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, hS₁P₁, hS₂P₁, hTP₁,
      add_zero, sub_zero]
  have hP₂S₁ : P₂.comp S₁ = 0 := by
    rw [comp_sum_finset]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    ext x
    have h0 : P₂ * D₂ ^ (n + 2) = 0 := by
      rw [pow_succ' D₂ (n + 1), ← mul_assoc, drazinSpectralIdempotent_mul_drazinInverse, zero_mul]
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    change (P₂ * D₂ ^ (n + 2)) (A₃ ((A₁ ^ n * P₁) x)) = 0
    rw [h0, zero_apply]
  have hP₂S₂ : P₂.comp S₂ = S₂ := by
    rw [comp_sum_finset]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← ContinuousLinearMap.comp_assoc]
    have hmul : P₂ * (P₂ * A₂ ^ n) = P₂ * A₂ ^ n := by
      rw [← mul_assoc, (isIdempotentElem_drazinSpectralIdempotent A₂).eq]
    change (P₂ * (P₂ * A₂ ^ n)).comp (A₃.comp (D₁ ^ (n + 2))) =
      (P₂ * A₂ ^ n).comp (A₃.comp (D₁ ^ (n + 2)))
    rw [hmul]
  have hP₂T : P₂.comp T = 0 := by
    ext x
    simp only [T, ContinuousLinearMap.comp_apply, zero_apply]
    change (P₂ * D₂) (A₃ (D₁ x)) = 0
    rw [drazinSpectralIdempotent_mul_drazinInverse, zero_apply]
  have hP₂C : P₂.comp C = S₂ := by
    rw [hC_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add, hP₂S₁, hP₂S₂, hP₂T,
      zero_add, sub_zero]
  have hXMX : X * M * X = X := by
    have h21 : (C.comp A₁ + D₂.comp A₃).comp D₁ + (D₂ * A₂).comp C = C := by
      have hCA₁D₁ : (C.comp A₁).comp D₁ = C - S₁ := by
        rw [ContinuousLinearMap.comp_assoc,
          show A₁.comp D₁ = 1 - P₁ from (one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse
            A₁).symm]
        ext x
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
        rw [map_sub, ← ContinuousLinearMap.comp_apply C P₁ x, hCP₁]
      have hD₂A₂C : (D₂ * A₂).comp C = C - S₂ := by
        rw [← (commute_drazinInverse A₂).eq,
          ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse A₂]
        ext x
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
        rw [← ContinuousLinearMap.comp_apply P₂ C x, hP₂C]
      rw [ContinuousLinearMap.add_comp, hCA₁D₁, hD₂A₂C]
      change C - S₁ + T + (C - S₂) = C
      rw [hC_def]
      abel
    simp only [M, X, lowerTriangularBlockCLM_mul, h21]
    rw [show D₁ * A₁ * D₁ = D₁ from drazinInverse_mul_self A₁,
      show D₂ * A₂ * D₂ = D₂ from drazinInverse_mul_self A₂]
  have hnil : IsNilpotent (M - M ^ 2 * X) := by
    have hsub : M - M ^ 2 * X =
        lowerTriangularBlockCLM (A₁ - A₁ ^ 2 * D₁)
          (A₃ - (A₃.comp A₁ + A₂.comp A₃).comp D₁ - (A₂ ^ 2).comp C) (A₂ - A₂ ^ 2 * D₂) := by
      simp only [M, X, sq, lowerTriangularBlockCLM_mul, lowerTriangularBlockCLM_sub]
      congr 1
      ext x
      simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, mul_apply_eq_comp]
      abel
    rw [hsub]
    exact isNilpotent_lowerTriangularBlockCLM
      h₁.isDrazinInverseOf_drazinInverse.isNilpotent_sub_sq_mul
      h₂.isDrazinInverseOf_drazinInverse.isNilpotent_sub_sq_mul
  have hdraz : IsDrazinInvertible M :=
    isDrazinInvertible_iff_exists_isNilpotent.mpr ⟨X, hcomm, hXMX, hnil⟩
  refine ⟨hdraz, ?_⟩
  rcases hnil with ⟨n, hn⟩
  have hX' : IsDrazinInverseOf M X (n + 1) :=
    (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos n)).mpr
      ⟨hcomm, hXMX, by rw [pow_succ, hn, zero_mul]⟩
  exact hX'.eq_drazinInverse.symm

/-- If $A_1$ and $A_2$ are Drazin invertible, then the lower-triangular block operator
$\begin{bmatrix} A_1 & 0 \\ A_3 & A_2 \end{bmatrix}$ is Drazin invertible. -/
theorem isDrazinInvertible_lowerTriangularBlockCLM
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (h₁ : IsDrazinInvertible A₁) (h₂ : IsDrazinInvertible A₂) :
    IsDrazinInvertible (lowerTriangularBlockCLM A₁ A₃ A₂) :=
  (isDrazinInverseOf_lowerTriangularBlockCLM h₁ h₂).1

/-- Explicit Drazin inverse formula for a lower-triangular $2 \times 2$ block operator with
Drazin-invertible diagonal blocks. -/
theorem drazinInverse_lowerTriangularBlockCLM
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (h₁ : IsDrazinInvertible A₁) (h₂ : IsDrazinInvertible A₂) :
    drazinInverse (lowerTriangularBlockCLM A₁ A₃ A₂) =
      lowerTriangularBlockCLM (drazinInverse A₁)
        (lowerTriangularDrazinCorner A₁ A₃ A₂) (drazinInverse A₂) :=
  (isDrazinInverseOf_lowerTriangularBlockCLM h₁ h₂).2

private def block11 (Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) : X₁ →L[𝕜] X₁ :=
  (ContinuousLinearMap.fst 𝕜 X₁ X₂).comp (Y.comp (ContinuousLinearMap.inl 𝕜 X₁ X₂))

private def block12 (Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) : X₂ →L[𝕜] X₁ :=
  (ContinuousLinearMap.fst 𝕜 X₁ X₂).comp (Y.comp (ContinuousLinearMap.inr 𝕜 X₁ X₂))

private def block22 (Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) : X₂ →L[𝕜] X₂ :=
  (ContinuousLinearMap.snd 𝕜 X₁ X₂).comp (Y.comp (ContinuousLinearMap.inr 𝕜 X₁ X₂))

private lemma block12_lowerTriangular (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) : block12 (lowerTriangularBlockCLM A₁ A₃ A₂) = 0 := by
  ext x; simp [block12]

private lemma block11_lowerTriangular (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) : block11 (lowerTriangularBlockCLM A₁ A₃ A₂) = A₁ := by
  ext x; simp [block11]

private lemma block22_lowerTriangular (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) : block22 (lowerTriangularBlockCLM A₁ A₃ A₂) = A₂ := by
  ext x; simp [block22]

private lemma block12_mul_right_lower (Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂))
    (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂) (A₂ : X₂ →L[𝕜] X₂) :
    block12 (Y * lowerTriangularBlockCLM A₁ A₃ A₂) = (block12 Y).comp A₂ := by
  ext x; simp [block12, mul_apply_eq_comp]

private lemma block12_mul_left_lower (A₁ : X₁ →L[𝕜] X₁) (A₃ : X₁ →L[𝕜] X₂)
    (A₂ : X₂ →L[𝕜] X₂) (Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) :
    block12 (lowerTriangularBlockCLM A₁ A₃ A₂ * Y) = A₁.comp (block12 Y) := by
  ext x; simp [block12, mul_apply_eq_comp]

private lemma block11_mul_of_block12_left_zero {Y Z : (X₁ × X₂) →L[𝕜] (X₁ × X₂)}
    (hY : block12 Y = 0) : block11 (Y * Z) = block11 Y * block11 Z := by
  ext x
  have hY0 : ∀ v : X₂, (Y (0, v)).1 = 0 := fun v ↦ by
    have := congrArg (fun f : X₂ →L[𝕜] X₁ ↦ f v) hY
    simpa [block12] using this
  have hsplit : Z (x, 0) = ((Z (x, 0)).1, 0) + (0, (Z (x, 0)).2) := by ext <;> simp
  simp only [block11, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coe_fst', mul_apply_eq_comp]
  conv_lhs => rw [hsplit, map_add]
  simp [hY0]

private lemma block22_mul_of_block12_right_zero {Y Z : (X₁ × X₂) →L[𝕜] (X₁ × X₂)}
    (hZ : block12 Z = 0) : block22 (Y * Z) = block22 Y * block22 Z := by
  ext x
  have hZ0 : (Z (0, x)).1 = 0 := by
    have := congrArg (fun f : X₂ →L[𝕜] X₁ ↦ f x) hZ
    simpa [block12] using this
  have hsplit : Z (0, x) = (0, (Z (0, x)).2) := by ext <;> simp [hZ0]
  simp only [block22, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_snd', mul_apply_eq_comp]
  rw [hsplit]

private lemma block22_mul_of_block12_left_zero {Y Z : (X₁ × X₂) →L[𝕜] (X₁ × X₂)}
    (A₃ : X₁ →L[𝕜] X₂) (A₂ : X₂ →L[𝕜] X₂)
    (hY_lt : ∃ A₁, Y = lowerTriangularBlockCLM A₁ A₃ A₂) :
    block22 (Y * Z) = A₃.comp (block12 Z) + A₂ * block22 Z := by
  rcases hY_lt with ⟨A₁, rfl⟩
  ext x
  simp [block22, block12]

private lemma block12_eq_zero_of_commute_lower_right {M Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂)}
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (hM : M = lowerTriangularBlockCLM A₁ A₃ A₂) (k : ℕ) (hMY : IsDrazinInverseOf M Y k)
    (h₁ : IsDrazinInvertible A₁) : block12 Y = 0 := by
  subst hM
  let M := lowerTriangularBlockCLM A₁ A₃ A₂
  obtain ⟨M₃, hMk⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ (k + 1)
  have hpow0 : (A₁ ^ (k + 1)).comp (block12 Y) = 0 := by
    have hpow_eq := hMY.pow_succ_mul_eq_pow le_rfl
    obtain ⟨N₃, hMk'⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ k
    have hb12 := congrArg block12 hpow_eq
    rw [hMk, hMk', block12_mul_left_lower, block12_lowerTriangular] at hb12
    exact hb12
  have hD₁ : (A₁ * drazinInverse A₁).comp (block12 Y) = 0 := by
    have hpow := pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse A₁)
      (drazinInverse_mul_self A₁) (Nat.succ_pos k)
    have hpow' : drazinInverse A₁ ^ (k + 1) * A₁ ^ (k + 1) = A₁ * drazinInverse A₁ := by
      rw [← ((commute_drazinInverse A₁).pow_pow (k + 1) (k + 1)).eq]
      exact hpow
    calc (A₁ * drazinInverse A₁).comp (block12 Y)
        = (drazinInverse A₁ ^ (k + 1) * A₁ ^ (k + 1)).comp (block12 Y) := by rw [hpow']
      _ = (drazinInverse A₁ ^ (k + 1)).comp ((A₁ ^ (k + 1)).comp (block12 Y)) := rfl
      _ = 0 := by rw [hpow0, ContinuousLinearMap.comp_zero]
  let r := drazinIndex A₁
  have hY_pow : Y = M ^ (r + 1) * Y ^ (r + 2) :=
    eq_pow_mul_pow_succ_of_commute_of_mul_self hMY.1 hMY.2.1 (r + 1)
  obtain ⟨R₃, hMr⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ (r + 1)
  have hb12_Y : block12 Y = (A₁ ^ (r + 1)).comp (block12 (Y ^ (r + 2))) := by
    have := congrArg block12 hY_pow
    rw [hMr, block12_mul_left_lower] at this
    exact this
  have habsorb : A₁ * drazinInverse A₁ * A₁ ^ (r + 1) = A₁ ^ (r + 1) := by
    have hr1 : A₁ ^ (r + 1) = A₁ * A₁ ^ r := pow_succ' A₁ r
    have hd : drazinInverse A₁ * A₁ ^ (r + 1) = A₁ ^ r :=
      h₁.isDrazinInverseOf_drazinInverse.mul_pow_succ_eq_pow le_rfl
    rw [mul_assoc, hd, ← hr1]
  calc block12 Y = (A₁ ^ (r + 1)).comp (block12 (Y ^ (r + 2))) := hb12_Y
    _ = (A₁ * drazinInverse A₁ * A₁ ^ (r + 1)).comp (block12 (Y ^ (r + 2))) := by rw [habsorb]
    _ = (A₁ * drazinInverse A₁).comp ((A₁ ^ (r + 1)).comp (block12 (Y ^ (r + 2)))) := rfl
    _ = (A₁ * drazinInverse A₁).comp (block12 Y) := by rw [← hb12_Y]
    _ = 0 := hD₁

private lemma block12_eq_zero_of_commute_lower_left {M Y : (X₁ × X₂) →L[𝕜] (X₁ × X₂)}
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (hM : M = lowerTriangularBlockCLM A₁ A₃ A₂) (k : ℕ) (hMY : IsDrazinInverseOf M Y k)
    (h₂ : IsDrazinInvertible A₂) : block12 Y = 0 := by
  subst hM
  let M := lowerTriangularBlockCLM A₁ A₃ A₂
  obtain ⟨M₃, hMk⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ (k + 1)
  have hpow0 : (block12 Y).comp (A₂ ^ (k + 1)) = 0 := by
    have hpow_eq := hMY.mul_pow_succ_eq_pow le_rfl
    obtain ⟨N₃, hMk'⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ k
    have hb12 := congrArg block12 hpow_eq
    rw [hMk, hMk', block12_mul_right_lower, block12_lowerTriangular] at hb12
    exact hb12
  have hD₂ : (block12 Y).comp (A₂ * drazinInverse A₂) = 0 := by
    have hpow := pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse A₂)
      (drazinInverse_mul_self A₂) (Nat.succ_pos k)
    calc (block12 Y).comp (A₂ * drazinInverse A₂)
        = (block12 Y).comp (A₂ ^ (k + 1) * drazinInverse A₂ ^ (k + 1)) := by rw [hpow]
      _ = ((block12 Y).comp (A₂ ^ (k + 1))).comp (drazinInverse A₂ ^ (k + 1)) := rfl
      _ = 0 := by rw [hpow0, ContinuousLinearMap.zero_comp]
  let r := drazinIndex A₂
  have hY_pow : Y = Y ^ (r + 2) * M ^ (r + 1) :=
    eq_pow_succ_mul_pow_of_commute_of_mul_self hMY.1 hMY.2.1 (r + 1)
  obtain ⟨R₃, hMr⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ (r + 1)
  have hb12_Y : block12 Y = (block12 (Y ^ (r + 2))).comp (A₂ ^ (r + 1)) := by
    have := congrArg block12 hY_pow
    rw [hMr, block12_mul_right_lower] at this
    exact this
  have habsorb : A₂ ^ (r + 1) * (A₂ * drazinInverse A₂) = A₂ ^ (r + 1) := by
    have hd : A₂ ^ (r + 1 + 1) * drazinInverse A₂ = A₂ ^ (r + 1) :=
      h₂.isDrazinInverseOf_drazinInverse.pow_succ_mul_eq_pow (Nat.le_succ r)
    rw [← mul_assoc, ← pow_succ, hd]
  calc block12 Y = (block12 (Y ^ (r + 2))).comp (A₂ ^ (r + 1)) := hb12_Y
    _ = (block12 (Y ^ (r + 2))).comp (A₂ ^ (r + 1) * (A₂ * drazinInverse A₂)) := by rw [habsorb]
    _ = ((block12 (Y ^ (r + 2))).comp (A₂ ^ (r + 1))).comp (A₂ * drazinInverse A₂) := rfl
    _ = (block12 Y).comp (A₂ * drazinInverse A₂) := by rw [← hb12_Y]
    _ = 0 := hD₂

/-- If both $\begin{bmatrix} A_1 & 0 \\ A_3 & A_2 \end{bmatrix}$ and $A_1$ are Drazin invertible,
then $A_2$ is Drazin invertible. -/
theorem IsDrazinInvertible.lowerTriangularBlockCLM_right
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (hM : IsDrazinInvertible (lowerTriangularBlockCLM A₁ A₃ A₂))
    (h₁ : IsDrazinInvertible A₁) : IsDrazinInvertible A₂ := by
  rcases hM with ⟨Y, k, hMY⟩
  have h12 : block12 Y = 0 := block12_eq_zero_of_commute_lower_right rfl k hMY h₁
  refine ⟨block22 Y, k, isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨?_, ?_, ?_⟩⟩
  · have hb22 := congrArg block22 hMY.1.eq
    rw [block22_mul_of_block12_left_zero A₃ A₂ ⟨A₁, rfl⟩,
      h12, ContinuousLinearMap.comp_zero, zero_add,
      block22_mul_of_block12_right_zero (block12_lowerTriangular A₁ A₃ A₂),
      block22_lowerTriangular] at hb22
    exact hb22
  · have hb22 := congrArg block22 hMY.2.1
    rw [block22_mul_of_block12_right_zero h12,
      block22_mul_of_block12_right_zero (block12_lowerTriangular A₁ A₃ A₂),
      block22_lowerTriangular] at hb22
    exact hb22
  · have hpow := hMY.pow_succ_mul_eq_pow le_rfl
    obtain ⟨M₃₁, hMk₁⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ (k + 1)
    obtain ⟨M₃₀, hMk₀⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ k
    have hb22 := congrArg block22 hpow
    rw [hMk₁, hMk₀, block22_mul_of_block12_left_zero M₃₁ _ ⟨A₁ ^ (k + 1), rfl⟩,
      h12, ContinuousLinearMap.comp_zero, zero_add, block22_lowerTriangular] at hb22
    exact hb22

/-- If both $\begin{bmatrix} A_1 & 0 \\ A_3 & A_2 \end{bmatrix}$ and $A_2$ are Drazin invertible,
then $A_1$ is Drazin invertible. -/
theorem IsDrazinInvertible.lowerTriangularBlockCLM_left
    {A₁ : X₁ →L[𝕜] X₁} {A₃ : X₁ →L[𝕜] X₂} {A₂ : X₂ →L[𝕜] X₂}
    (hM : IsDrazinInvertible (lowerTriangularBlockCLM A₁ A₃ A₂))
    (h₂ : IsDrazinInvertible A₂) : IsDrazinInvertible A₁ := by
  rcases hM with ⟨Y, k, hMY⟩
  have h12 : block12 Y = 0 := block12_eq_zero_of_commute_lower_left rfl k hMY h₂
  refine ⟨block11 Y, k, isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨?_, ?_, ?_⟩⟩
  · have hb11 := congrArg block11 hMY.1.eq
    rw [block11_mul_of_block12_left_zero (block12_lowerTriangular A₁ A₃ A₂),
      block11_mul_of_block12_left_zero h12, block11_lowerTriangular] at hb11
    exact hb11
  · have hb11 := congrArg block11 hMY.2.1
    have h12_YM : block12 (Y * lowerTriangularBlockCLM A₁ A₃ A₂) = 0 := by
      rw [block12_mul_right_lower, h12, ContinuousLinearMap.zero_comp]
    rw [block11_mul_of_block12_left_zero h12_YM, block11_mul_of_block12_left_zero h12,
      block11_lowerTriangular] at hb11
    exact hb11
  · have hpow := hMY.pow_succ_mul_eq_pow le_rfl
    obtain ⟨M₃₁, hMk₁⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ (k + 1)
    obtain ⟨M₃₀, hMk₀⟩ := lowerTriangularBlockCLM_pow_exists A₁ A₃ A₂ k
    have hb11 := congrArg block11 hpow
    rw [hMk₁, hMk₀, block11_mul_of_block12_left_zero (block12_lowerTriangular _ _ _),
      block11_lowerTriangular, block11_lowerTriangular] at hb11
    exact hb11

/-- A block-diagonal continuous linear map `A₁.prodMap A₂` is Drazin invertible if and only if
both `A₁` and `A₂` are Drazin invertible. -/
theorem isDrazinInvertible_prodMap_iff (A₁ : X₁ →L[𝕜] X₁) (A₂ : X₂ →L[𝕜] X₂) :
    IsDrazinInvertible (A₁.prodMap A₂) ↔ IsDrazinInvertible A₁ ∧ IsDrazinInvertible A₂ := by
  constructor
  · intro hM
    rcases hM with ⟨Y, k, hMY⟩
    let E₁ : (X₁ × X₂) →L[𝕜] (X₁ × X₂) := (1 : X₁ →L[𝕜] X₁).prodMap (0 : X₂ →L[𝕜] X₂)
    have hME₁ : Commute (A₁.prodMap A₂) E₁ := by ext p <;> simp [E₁]
    have hYE₁ : Commute E₁ Y := (hMY.commute_of_commute hME₁).symm
    have h12 : block12 Y = 0 := by
      ext x
      have hcomm_x := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (0, x)).1) hYE₁.eq
      have h0 : Y (0, 0) = 0 := map_zero Y
      simpa [E₁, block12, mul_apply_eq_comp, show ((0 : X₁), (0 : X₂)) = 0 from rfl, h0] using
        hcomm_x
    have hY_diag : Y = (block11 Y).prodMap (block22 Y) := by
      apply ContinuousLinearMap.ext
      intro p
      have h0 : (Y (0, p.2)).1 = 0 := by
        simpa [block12] using congrArg (fun f : X₂ →L[𝕜] X₁ ↦ f p.2) h12
      have h21 : (Y (p.1, 0)).2 = 0 := by
        have hcomm_x := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (p.1, 0)).2) hYE₁.eq
        have hy0 : Y (0, 0) = 0 := map_zero Y
        simpa [E₁, mul_apply_eq_comp, show ((0 : X₁), (0 : X₂)) = 0 from rfl, hy0] using
          hcomm_x.symm
      have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
      ext
      · conv_lhs => rw [hp, map_add]
        simp [block11, h0]
      · conv_lhs => rw [hp, map_add]
        simp [block22, h21]
    have hprod_pow : ∀ n : ℕ, (A₁.prodMap A₂) ^ n = (A₁ ^ n).prodMap (A₂ ^ n) := by
      intro n
      induction n with
      | zero => ext p <;> simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, pow_succ]
        ext p <;> simp [mul_apply_eq_comp]
    refine ⟨⟨block11 Y, k, ?_⟩, ⟨block22 Y, k, ?_⟩⟩
    · refine ⟨?_, ?_, ?_⟩
      · ext x
        have h := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (x, 0)).1) hMY.1.eq
        rw [hY_diag] at h
        simpa [mul_apply_eq_comp] using h
      · ext x
        have h := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (x, 0)).1) hMY.2.1
        rw [hY_diag] at h
        simpa [mul_apply_eq_comp] using h
      · ext x
        have h := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (x, 0)).1) hMY.2.2
        rw [hY_diag, hprod_pow] at h
        simpa [mul_apply_eq_comp] using h
    · refine ⟨?_, ?_, ?_⟩
      · ext x
        have h := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (0, x)).2) hMY.1.eq
        rw [hY_diag] at h
        simpa [mul_apply_eq_comp] using h
      · ext x
        have h := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (0, x)).2) hMY.2.1
        rw [hY_diag] at h
        simpa [mul_apply_eq_comp] using h
      · ext x
        have h := congrArg (fun T : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (T (0, x)).2) hMY.2.2
        rw [hY_diag, hprod_pow] at h
        simpa [mul_apply_eq_comp] using h
  · rintro ⟨h₁, h₂⟩
    rw [← lowerTriangularBlockCLM_zero_eq_prodMap]
    exact isDrazinInvertible_lowerTriangularBlockCLM h₁ h₂

/-- Explicit Drazin inverse of a block-diagonal continuous linear map `A₁.prodMap A₂`. -/
theorem drazinInverse_prodMap {A₁ : X₁ →L[𝕜] X₁} {A₂ : X₂ →L[𝕜] X₂}
    (h₁ : IsDrazinInvertible A₁) (h₂ : IsDrazinInvertible A₂) :
    drazinInverse (A₁.prodMap A₂) = (drazinInverse A₁).prodMap (drazinInverse A₂) := by
  rw [← lowerTriangularBlockCLM_zero_eq_prodMap, drazinInverse_lowerTriangularBlockCLM h₁ h₂]
  have hc : lowerTriangularDrazinCorner A₁ (0 : X₁ →L[𝕜] X₂) A₂ = 0 := by
    simp [lowerTriangularDrazinCorner]
  rw [hc, lowerTriangularBlockCLM_zero_eq_prodMap]

end LowerTriangularBlock

end Papers.arxiv_2312_05002
