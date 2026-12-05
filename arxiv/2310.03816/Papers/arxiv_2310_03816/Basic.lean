module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarmo Hietarinta, Paul Martin, Eric C.
   Rowell, "Solutions to the constant Yang-Baxter equation: additive charge conservation in
   three dimensions", arXiv:2310.03816, https://arxiv.org/abs/2310.03816, DOI:
   https://doi.org/10.1098/rspa.2023.0810. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Additive Charge-Conserving Yang–Baxter Setup, Symmetries, and Block Factorization

Formalization of Sections 1–2.2 and the six-case support reduction of Section 3 of
Hietarinta–Martin–Rowell (*Solutions to the constant Yang-Baxter equation: additive charge
conservation in three dimensions*, `arXiv:2310.03816`). Covers `IsACC`, `IsStrictCC`,
`flipMatrix`, `R1`/`R2`/`R12`/`R13`/`R23`, `braidAnomaly`, `ybe_iff_braidAnomaly`, `AccParams`,
`grlex` block factorization (`det_accMatrix`, `isUnit_accMatrix_iff`, `charpoly_accMatrix`), the
exact `(ℤ/2ℤ)³` symmetry group `accSymGroup` (erratum at `maincleanYB3.tex:489`), and the six-case
support reduction (`exists_klein_inSixCases`, `exists_sym_inSixCases`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

open scoped Matrix

section PredicatesAndBraid
variable {K : Type*}
/-- Additive charge conservation (ACC): `M (i, j) (k, l) = 0` whenever `i + j ≠ k + l` in `ℕ`. -/
def IsACC [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) : Prop :=
  ∀ i j k l : Fin 3, (i : ℕ) + j ≠ k + l → M (i, j) (k, l) = 0
theorem isACC_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsACC M ↔ ∀ i j k l : Fin 3, (i : ℕ) + j ≠ k + l → M (i, j) (k, l) = 0 := Iff.rfl
/-- Strict charge conservation (SCC): `M (i, j) (k, l) = 0` whenever `{i, j} ≠ {k, l}`. -/
def IsStrictCC [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) : Prop :=
  ∀ i j k l : Fin 3, ({i, j} : Finset (Fin 3)) ≠ {k, l} → M (i, j) (k, l) = 0
theorem isStrictCC_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsStrictCC M ↔
      ∀ i j k l : Fin 3, ({i, j} : Finset (Fin 3)) ≠ {k, l} → M (i, j) (k, l) = 0 := Iff.rfl
private lemma pair_finset_eq_iff {α : Type*} [DecidableEq α] (i j k l : α) :
    ({i, j} : Finset α) = {k, l} ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rw [Finset.Subset.antisymm_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
/-- Strict charge conservation implies additive charge conservation. -/
theorem IsStrictCC.isACC [Zero K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (h : IsStrictCC M) : IsACC M := by
  intro i j k l hne; apply h i j k l; intro hset
  rw [pair_finset_eq_iff] at hset; rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
/-- Swap operator `P` on `V ⊗ V` with entries `P (i, j) (k, l) = δ_{i,l} δ_{j,k}`. -/
def flipMatrix (K : Type*) [Zero K] [One K] : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦ if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0
@[simp] theorem flipMatrix_apply (K : Type*) [Zero K] [One K] (i j k l : Fin 3) :
    flipMatrix K (i, j) (k, l) = if i = l ∧ j = k then 1 else 0 := by rfl
@[simp] theorem flipMatrix_mul_self (K : Type*) [Semiring K] :
    flipMatrix K * flipMatrix K = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [flipMatrix_apply, ite_mul, one_mul, zero_mul, Prod.ext_iff]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three]
@[simp] theorem flipMatrix_mul_apply [Semiring K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i j k l : Fin 3) :
    (flipMatrix K * R) (i, j) (k, l) = R (j, i) (k, l) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [flipMatrix_apply, ite_mul, one_mul, zero_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp
@[simp] theorem mul_flipMatrix_apply [Semiring K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i j k l : Fin 3) :
    (R * flipMatrix K) (i, j) (k, l) = R (i, j) (l, k) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [flipMatrix_apply, mul_ite, mul_one, mul_zero, Fin.sum_univ_three]
  fin_cases k <;> fin_cases l <;> simp
/-- Embedding `M ↦ M ⊗ 1` on `V ⊗ V ⊗ V`. -/
def R1 [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦ if a.2.2 = b.2.2 then M (a.1, a.2.1) (b.1, b.2.1) else 0
@[simp] theorem R1_apply [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    R1 M (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₃ = j₃ then M (i₁, i₂) (j₁, j₂) else 0 := by rfl
@[simp] theorem R1_smul [Semiring K] (c : K) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R1 (c • M) = c • R1 M := by ext ⟨_, _, i₃⟩ ⟨_, _, j₃⟩; by_cases h : i₃ = j₃ <;> simp [h]
@[simp] theorem R1_transpose [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R1 Mᵀ = (R1 M)ᵀ := by ext ⟨_, _, i₃⟩ ⟨_, _, j₃⟩; by_cases h : i₃ = j₃ <;> simp [h, eq_comm]
@[simp] theorem R1_one (K : Type*) [Semiring K] :
    R1 (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) = 1 := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [R1_apply, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all
private lemma sum_if_const {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : Prop) [Decidable p] (f : α → M) :
    (∑ x : α, if p then f x else 0) = if p then ∑ x : α, f x else 0 := by split_ifs <;> simp
@[simp] theorem R1_mul [Semiring K] (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R1 (A * B) = R1 A * R1 B := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩; rw [R1_apply]; symm; rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, R1_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i₃ = j₃
  · subst h; simp [Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [h]
/-- Embedding `M ↦ 1 ⊗ M` on `V ⊗ V ⊗ V`. -/
def R2 [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦ if a.1 = b.1 then M (a.2.1, a.2.2) (b.2.1, b.2.2) else 0
@[simp] theorem R2_apply [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    R2 M (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₁ = j₁ then M (i₂, i₃) (j₂, j₃) else 0 := by rfl
@[simp] theorem R2_smul [Semiring K] (c : K) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R2 (c • M) = c • R2 M := by ext ⟨i₁, _, _⟩ ⟨j₁, _, _⟩; by_cases h : i₁ = j₁ <;> simp [h]
@[simp] theorem R2_transpose [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R2 Mᵀ = (R2 M)ᵀ := by ext ⟨i₁, _, _⟩ ⟨j₁, _, _⟩; by_cases h : i₁ = j₁ <;> simp [h, eq_comm]
@[simp] theorem R2_one (K : Type*) [Semiring K] :
    R2 (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) = 1 := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [R2_apply, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all
@[simp] theorem R2_mul [Semiring K] (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R2 (A * B) = R2 A * R2 B := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩; rw [R2_apply]; symm; rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, R2_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_if_const, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i₁ = j₁
  · subst h; simp [Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [h]
/-- Operator `R₁₂ = R ⊗ 1` in the standard Yang–Baxter equation. -/
def R12 [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K := R1 R
@[simp] theorem R12_apply [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    R12 R (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₃ = j₃ then R (i₁, i₂) (j₁, j₂) else 0 := by rfl
theorem R12_eq_R1 [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R12 R = R1 R := by rfl
/-- Operator `R₁₃` acting on the first and third tensor factors of `V ⊗ V ⊗ V`. -/
def R13 [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦ if a.2.1 = b.2.1 then R (a.1, a.2.2) (b.1, b.2.2) else 0
@[simp] theorem R13_apply [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    R13 R (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₂ = j₂ then R (i₁, i₃) (j₁, j₃) else 0 := by rfl
/-- Operator `R₂₃ = 1 ⊗ R` in the standard Yang–Baxter equation. -/
def R23 [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K := R2 R
@[simp] theorem R23_apply [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    R23 R (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₁ = j₁ then R (i₂, i₃) (j₂, j₃) else 0 := by rfl
theorem R23_eq_R2 [Zero K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R23 R = R2 R := by rfl
/-- Braid Yang–Baxter anomaly `A_R := R₁ R₂ R₁ - R₂ R₁ R₂` (equation `eq:AR`). -/
def braidAnomaly [Ring K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K :=
  R1 R * R2 R * R1 R - R2 R * R1 R * R2 R
theorem braidAnomaly_def [Ring K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly R = R1 R * R2 R * R1 R - R2 R * R1 R * R2 R := by rfl
theorem braidAnomaly_apply [Ring K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (a b : Fin 3 × Fin 3 × Fin 3) :
    braidAnomaly R a b = (R1 R * R2 R * R1 R) a b - (R2 R * R1 R * R2 R) a b := by rfl
theorem braidAnomaly_eq_zero_iff [Ring K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly R = 0 ↔ R1 R * R2 R * R1 R = R2 R * R1 R * R2 R := by
  rw [braidAnomaly_def, sub_eq_zero]
private lemma mul3_triple_apply [NonUnitalNonAssocSemiring K]
    (A B C : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K)
    (i j : Fin 3 × Fin 3 × Fin 3) :
    (A * B * C) i j =
      ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₁ : Fin 3, ∑ b₂ : Fin 3, ∑ b₃ : Fin 3,
        A i (a₁, a₂, a₃) * B (a₁, a₂, a₃) (b₁, b₂, b₃) * C (b₁, b₂, b₃) j := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
private lemma braid_lhs_flip_apply [Ring K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    (R1 (flipMatrix K * R) * R2 (flipMatrix K * R) * R1 (flipMatrix K * R))
        (i₁, i₂, i₃) (j₁, j₂, j₃) =
      (R23 R * R13 R * R12 R) (i₃, i₂, i₁) (j₁, j₂, j₃) := by
  rw [mul3_triple_apply, mul3_triple_apply]
  simp only [R1_apply, R2_apply, R12_apply, R13_apply, R23_apply, flipMatrix_mul_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, sum_if_const, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
private lemma braid_rhs_flip_apply [Ring K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    (R2 (flipMatrix K * R) * R1 (flipMatrix K * R) * R2 (flipMatrix K * R))
        (i₁, i₂, i₃) (j₁, j₂, j₃) =
      (R12 R * R13 R * R23 R) (i₃, i₂, i₁) (j₁, j₂, j₃) := by
  rw [mul3_triple_apply, mul3_triple_apply]
  simp only [R1_apply, R2_apply, R12_apply, R13_apply, R23_apply, flipMatrix_mul_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, sum_if_const, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
/-- Equivalence between the constant Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`
and the braid equation `braidAnomaly (P * R) = 0`. -/
theorem ybe_iff_braidAnomaly [Ring K] (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    R12 R * R13 R * R23 R = R23 R * R13 R * R12 R ↔
      braidAnomaly (flipMatrix K * R) = 0 := by
  rw [braidAnomaly_eq_zero_iff]; constructor
  · intro h; ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    rw [braid_lhs_flip_apply, braid_rhs_flip_apply,
      congrFun (congrFun h (i₃, i₂, i₁)) (j₁, j₂, j₃)]
  · intro h; ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    have hij := congrFun (congrFun h (i₃, i₂, i₁)) (j₁, j₂, j₃)
    rw [braid_lhs_flip_apply, braid_rhs_flip_apply] at hij; exact hij.symm
end PredicatesAndBraid

section AccParameterization
/-- The 19 scalar parameters of a 3-dimensional additive charge-conserving matrix `\check{R}`
(equation `eq:Rcheck`). -/
@[ext]
structure AccParams (K : Type*) where
  /-- Entry `(0,0),(0,0)` in the charge-0 sector. -/
  a1 : K
  /-- Entry `(0,1),(0,1)` in the charge-1 sector. -/
  a12 : K
  /-- Entry `(0,1),(1,0)` in the charge-1 sector. -/
  b12 : K
  /-- Entry `(1,0),(0,1)` in the charge-1 sector. -/
  c12 : K
  /-- Entry `(1,0),(1,0)` in the charge-1 sector. -/
  d12 : K
  /-- Entry `(0,2),(0,2)` in the charge-2 sector. -/
  a13 : K
  /-- Entry `(0,2),(1,1)` in the charge-2 sector. -/
  x1 : K
  /-- Entry `(0,2),(2,0)` in the charge-2 sector. -/
  b13 : K
  /-- Entry `(1,1),(0,2)` in the charge-2 sector. -/
  x2 : K
  /-- Entry `(1,1),(1,1)` in the charge-2 sector. -/
  a2 : K
  /-- Entry `(1,1),(2,0)` in the charge-2 sector. -/
  x3 : K
  /-- Entry `(2,0),(0,2)` in the charge-2 sector. -/
  c13 : K
  /-- Entry `(2,0),(1,1)` in the charge-2 sector. -/
  x4 : K
  /-- Entry `(2,0),(2,0)` in the charge-2 sector. -/
  d13 : K
  /-- Entry `(1,2),(1,2)` in the charge-3 sector. -/
  a23 : K
  /-- Entry `(1,2),(2,1)` in the charge-3 sector. -/
  b23 : K
  /-- Entry `(2,1),(1,2)` in the charge-3 sector. -/
  c23 : K
  /-- Entry `(2,1),(2,1)` in the charge-3 sector. -/
  d23 : K
  /-- Entry `(2,2),(2,2)` in the charge-4 sector. -/
  a3 : K

variable {K : Type*}
/-- Realize `AccParams K` as a `9 × 9` matrix on `Fin 3 × Fin 3` in lexicographical order. -/
def AccParams.toMatrix [Zero K] (p : AccParams K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦
    match a.1, a.2, b.1, b.2 with
    | 0, 0, 0, 0 => p.a1 | 0, 1, 0, 1 => p.a12 | 0, 1, 1, 0 => p.b12 | 1, 0, 0, 1 => p.c12
    | 1, 0, 1, 0 => p.d12 | 0, 2, 0, 2 => p.a13 | 0, 2, 1, 1 => p.x1 | 0, 2, 2, 0 => p.b13
    | 1, 1, 0, 2 => p.x2 | 1, 1, 1, 1 => p.a2 | 1, 1, 2, 0 => p.x3 | 2, 0, 0, 2 => p.c13
    | 2, 0, 1, 1 => p.x4 | 2, 0, 2, 0 => p.d13 | 1, 2, 1, 2 => p.a23 | 1, 2, 2, 1 => p.b23
    | 2, 1, 1, 2 => p.c23 | 2, 1, 2, 1 => p.d23 | 2, 2, 2, 2 => p.a3 | _, _, _, _ => 0
@[simp] theorem AccParams.toMatrix_apply [Zero K] (p : AccParams K) (i j k l : Fin 3) :
    p.toMatrix (i, j) (k, l) =
      match i, j, k, l with
      | 0, 0, 0, 0 => p.a1 | 0, 1, 0, 1 => p.a12 | 0, 1, 1, 0 => p.b12 | 1, 0, 0, 1 => p.c12
      | 1, 0, 1, 0 => p.d12 | 0, 2, 0, 2 => p.a13 | 0, 2, 1, 1 => p.x1 | 0, 2, 2, 0 => p.b13
      | 1, 1, 0, 2 => p.x2 | 1, 1, 1, 1 => p.a2 | 1, 1, 2, 0 => p.x3 | 2, 0, 0, 2 => p.c13
      | 2, 0, 1, 1 => p.x4 | 2, 0, 2, 0 => p.d13 | 1, 2, 1, 2 => p.a23 | 1, 2, 2, 1 => p.b23
      | 2, 1, 1, 2 => p.c23 | 2, 1, 2, 1 => p.d23 | 2, 2, 2, 2 => p.a3 | _, _, _, _ => 0 := by
  rfl
/-- Extract the 19 ACC parameters from an arbitrary `9 × 9` matrix. -/
def AccParams.ofMatrix (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) : AccParams K :=
  ⟨M (0, 0) (0, 0), M (0, 1) (0, 1), M (0, 1) (1, 0), M (1, 0) (0, 1), M (1, 0) (1, 0),
    M (0, 2) (0, 2), M (0, 2) (1, 1), M (0, 2) (2, 0), M (1, 1) (0, 2), M (1, 1) (1, 1),
    M (1, 1) (2, 0), M (2, 0) (0, 2), M (2, 0) (1, 1), M (2, 0) (2, 0), M (1, 2) (1, 2),
    M (1, 2) (2, 1), M (2, 1) (1, 2), M (2, 1) (2, 1), M (2, 2) (2, 2)⟩
namespace AccParams
section
variable (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
@[simp] theorem ofMatrix_a1 : (ofMatrix M).a1 = M (0, 0) (0, 0) := by rfl
@[simp] theorem ofMatrix_a12 : (ofMatrix M).a12 = M (0, 1) (0, 1) := by rfl
@[simp] theorem ofMatrix_b12 : (ofMatrix M).b12 = M (0, 1) (1, 0) := by rfl
@[simp] theorem ofMatrix_c12 : (ofMatrix M).c12 = M (1, 0) (0, 1) := by rfl
@[simp] theorem ofMatrix_d12 : (ofMatrix M).d12 = M (1, 0) (1, 0) := by rfl
@[simp] theorem ofMatrix_a13 : (ofMatrix M).a13 = M (0, 2) (0, 2) := by rfl
@[simp] theorem ofMatrix_x1 : (ofMatrix M).x1 = M (0, 2) (1, 1) := by rfl
@[simp] theorem ofMatrix_b13 : (ofMatrix M).b13 = M (0, 2) (2, 0) := by rfl
@[simp] theorem ofMatrix_x2 : (ofMatrix M).x2 = M (1, 1) (0, 2) := by rfl
@[simp] theorem ofMatrix_a2 : (ofMatrix M).a2 = M (1, 1) (1, 1) := by rfl
@[simp] theorem ofMatrix_x3 : (ofMatrix M).x3 = M (1, 1) (2, 0) := by rfl
@[simp] theorem ofMatrix_c13 : (ofMatrix M).c13 = M (2, 0) (0, 2) := by rfl
@[simp] theorem ofMatrix_x4 : (ofMatrix M).x4 = M (2, 0) (1, 1) := by rfl
@[simp] theorem ofMatrix_d13 : (ofMatrix M).d13 = M (2, 0) (2, 0) := by rfl
@[simp] theorem ofMatrix_a23 : (ofMatrix M).a23 = M (1, 2) (1, 2) := by rfl
@[simp] theorem ofMatrix_b23 : (ofMatrix M).b23 = M (1, 2) (2, 1) := by rfl
@[simp] theorem ofMatrix_c23 : (ofMatrix M).c23 = M (2, 1) (1, 2) := by rfl
@[simp] theorem ofMatrix_d23 : (ofMatrix M).d23 = M (2, 1) (2, 1) := by rfl
@[simp] theorem ofMatrix_a3 : (ofMatrix M).a3 = M (2, 2) (2, 2) := by rfl
end
end AccParams
theorem isACC_toMatrix [Zero K] (p : AccParams K) : IsACC p.toMatrix := by
  intro i j k l hne; dsimp only [AccParams.toMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | rfl | exact absurd rfl hne
@[simp] theorem AccParams.ofMatrix_toMatrix [Zero K] (p : AccParams K) :
    AccParams.ofMatrix p.toMatrix = p := by cases p; rfl
theorem AccParams.toMatrix_ofMatrix [Zero K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (h : IsACC M) : (AccParams.ofMatrix M).toMatrix = M := by
  ext ⟨i, j⟩ ⟨k, l⟩; dsimp only [AccParams.toMatrix, AccParams.ofMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | rfl | (refine (h _ _ _ _ ?_).symm; decide)
/-- Equivalence between ACC matrices and `AccParams K`. -/
def accParamsEquiv (K : Type*) [Zero K] :
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K // IsACC M} ≃ AccParams K where
  toFun M := AccParams.ofMatrix M.1
  invFun p := ⟨p.toMatrix, isACC_toMatrix p⟩
  left_inv M := Subtype.ext (AccParams.toMatrix_ofMatrix M.2)
  right_inv p := AccParams.ofMatrix_toMatrix p
@[simp] theorem accParamsEquiv_apply [Zero K]
    (M : {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K // IsACC M}) :
    accParamsEquiv K M = AccParams.ofMatrix M.1 := by rfl
@[simp] theorem accParamsEquiv_symm_apply [Zero K] (p : AccParams K) :
    ((accParamsEquiv K).symm p).1 = p.toMatrix := by rfl
theorem isStrictCC_toMatrix_iff [Zero K] (p : AccParams K) :
    IsStrictCC p.toMatrix ↔ p.x1 = 0 ∧ p.x2 = 0 ∧ p.x3 = 0 ∧ p.x4 = 0 := by
  constructor
  · intro h; refine ⟨h 0 2 1 1 (by decide), h 1 1 0 2 (by decide),
      h 1 1 2 0 (by decide), h 2 0 1 1 (by decide)⟩
  · rintro ⟨hx1, hx2, hx3, hx4⟩ i j k l hne; dsimp only [AccParams.toMatrix, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | rfl | exact absurd (by decide) hne | assumption
theorem not_isStrictCC_iff_of_isACC [Zero K] (p : AccParams K) :
    ¬ IsStrictCC p.toMatrix ↔ p.x1 ≠ 0 ∨ p.x2 ≠ 0 ∨ p.x3 ≠ 0 ∨ p.x4 ≠ 0 := by
  rw [isStrictCC_toMatrix_iff]; tauto
end AccParameterization

section BlockFactorization
variable {K : Type*}
/-- Charge-1 `2 × 2` block of `AccParams`. -/
def block12 (p : AccParams K) : Matrix (Fin 2) (Fin 2) K := !![p.a12, p.b12; p.c12, p.d12]
theorem block12_def (p : AccParams K) : block12 p = !![p.a12, p.b12; p.c12, p.d12] := by rfl
@[simp] theorem block12_00 (p : AccParams K) : block12 p 0 0 = p.a12 := by rfl
@[simp] theorem block12_01 (p : AccParams K) : block12 p 0 1 = p.b12 := by rfl
@[simp] theorem block12_10 (p : AccParams K) : block12 p 1 0 = p.c12 := by rfl
@[simp] theorem block12_11 (p : AccParams K) : block12 p 1 1 = p.d12 := by rfl
@[simp] theorem det_block12 [CommRing K] (p : AccParams K) :
    (block12 p).det = p.a12 * p.d12 - p.b12 * p.c12 := by rw [block12_def, Matrix.det_fin_two_of]
/-- Charge-2 `3 × 3` mixing block of `AccParams`. -/
def block13 (p : AccParams K) : Matrix (Fin 3) (Fin 3) K :=
  !![p.a13, p.x1, p.b13; p.x2, p.a2, p.x3; p.c13, p.x4, p.d13]
theorem block13_def (p : AccParams K) :
    block13 p = !![p.a13, p.x1, p.b13; p.x2, p.a2, p.x3; p.c13, p.x4, p.d13] := by rfl
@[simp] theorem block13_00 (p : AccParams K) : block13 p 0 0 = p.a13 := by rfl
@[simp] theorem block13_01 (p : AccParams K) : block13 p 0 1 = p.x1 := by rfl
@[simp] theorem block13_02 (p : AccParams K) : block13 p 0 2 = p.b13 := by rfl
@[simp] theorem block13_10 (p : AccParams K) : block13 p 1 0 = p.x2 := by rfl
@[simp] theorem block13_11 (p : AccParams K) : block13 p 1 1 = p.a2 := by rfl
@[simp] theorem block13_12 (p : AccParams K) : block13 p 1 2 = p.x3 := by rfl
@[simp] theorem block13_20 (p : AccParams K) : block13 p 2 0 = p.c13 := by rfl
@[simp] theorem block13_21 (p : AccParams K) : block13 p 2 1 = p.x4 := by rfl
@[simp] theorem block13_22 (p : AccParams K) : block13 p 2 2 = p.d13 := by rfl
/-- Charge-3 `2 × 2` block of `AccParams`. -/
def block23 (p : AccParams K) : Matrix (Fin 2) (Fin 2) K := !![p.a23, p.b23; p.c23, p.d23]
theorem block23_def (p : AccParams K) : block23 p = !![p.a23, p.b23; p.c23, p.d23] := by rfl
@[simp] theorem block23_00 (p : AccParams K) : block23 p 0 0 = p.a23 := by rfl
@[simp] theorem block23_01 (p : AccParams K) : block23 p 0 1 = p.b23 := by rfl
@[simp] theorem block23_10 (p : AccParams K) : block23 p 1 0 = p.c23 := by rfl
@[simp] theorem block23_11 (p : AccParams K) : block23 p 1 1 = p.d23 := by rfl
@[simp] theorem det_block23 [CommRing K] (p : AccParams K) :
    (block23 p).det = p.a23 * p.d23 - p.b23 * p.c23 := by rw [block23_def, Matrix.det_fin_two_of]
/-- Charge-graded block index type `1 ⊕ 2 ⊕ 3 ⊕ 2 ⊕ 1`. -/
abbrev GrlexIdx : Type := Fin 1 ⊕ (Fin 2 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ Fin 1)))
/-- Explicit permutation between lex basis `Fin 3 × Fin 3` and charge-graded block index
`GrlexIdx` realizing equation `eq:blocsh`. -/
def grlexEquiv : (Fin 3 × Fin 3) ≃ GrlexIdx where
  toFun
    | (0, 0) => .inl 0 | (0, 1) => .inr (.inl 0) | (1, 0) => .inr (.inl 1)
    | (0, 2) => .inr (.inr (.inl 0)) | (1, 1) => .inr (.inr (.inl 1))
    | (2, 0) => .inr (.inr (.inl 2)) | (1, 2) => .inr (.inr (.inr (.inl 0)))
    | (2, 1) => .inr (.inr (.inr (.inl 1))) | (2, 2) => .inr (.inr (.inr (.inr 0)))
  invFun
    | .inl _ => (0, 0) | .inr (.inl 0) => (0, 1) | .inr (.inl 1) => (1, 0)
    | .inr (.inr (.inl 0)) => (0, 2) | .inr (.inr (.inl 1)) => (1, 1)
    | .inr (.inr (.inl 2)) => (2, 0) | .inr (.inr (.inr (.inl 0))) => (1, 2)
    | .inr (.inr (.inr (.inl 1))) => (2, 1) | .inr (.inr (.inr (.inr _))) => (2, 2)
  left_inv a := by rcases a with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv x := by rcases x with x | x | x | x | x <;> fin_cases x <;> rfl
/-- Block-diagonal matrix `[a₁] ⊕ block12 ⊕ block13 ⊕ block23 ⊕ [a₃]`. -/
def blockMatrix [Zero K] (p : AccParams K) : Matrix GrlexIdx GrlexIdx K :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ p.a1) 0 0 (Matrix.fromBlocks (block12 p) 0 0
    (Matrix.fromBlocks (block13 p) 0 0 (Matrix.fromBlocks (block23 p) 0 0
      (Matrix.of fun _ _ ↦ p.a3))))
/-- Reindexing `p.toMatrix` by `grlexEquiv` yields the block-diagonal `blockMatrix p`. -/
theorem reindex_grlexEquiv_toMatrix [Zero K] (p : AccParams K) :
    p.toMatrix.reindex grlexEquiv grlexEquiv = blockMatrix p := by
  ext x y; dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, grlexEquiv,
    Equiv.coe_fn_symm_mk, blockMatrix, AccParams.toMatrix, block12, block13, block23]
  rcases x with x | x | x | x | x <;> rcases y with y | y | y | y | y <;>
    fin_cases x <;> fin_cases y <;> rfl
/-- Determinant factorization of `AccParams.toMatrix` along its charge-graded blocks. -/
theorem det_accMatrix [CommRing K] (p : AccParams K) :
    p.toMatrix.det = p.a1 * (block12 p).det * (block13 p).det * (block23 p).det * p.a3 := by
  rw [← Matrix.det_reindex_self grlexEquiv p.toMatrix, reindex_grlexEquiv_toMatrix]
  simp only [blockMatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, Matrix.of_apply]; ring
theorem isUnit_accMatrix_iff_isUnit [CommRing K] (p : AccParams K) :
    IsUnit p.toMatrix ↔ IsUnit p.a1 ∧ IsUnit (block12 p).det ∧ IsUnit (block13 p).det ∧
        IsUnit (block23 p).det ∧ IsUnit p.a3 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_accMatrix]; simp only [IsUnit.mul_iff, and_assoc]
/-- Invertibility criterion for `AccParams.toMatrix` over a field. -/
theorem isUnit_accMatrix_iff [Field K] (p : AccParams K) :
    IsUnit p.toMatrix ↔
      p.a1 ≠ 0 ∧ (block12 p).det ≠ 0 ∧ (block13 p).det ≠ 0 ∧ (block23 p).det ≠ 0 ∧ p.a3 ≠ 0 := by
  rw [isUnit_accMatrix_iff_isUnit]; simp only [isUnit_iff_ne_zero]
private lemma charpoly_fin_one [CommRing K] (a : K) :
    (Matrix.of fun (_ _ : Fin 1) ↦ a).charpoly = Polynomial.X - Polynomial.C a := by
  simp [Matrix.charpoly]
/-- Characteristic polynomial factorization of `AccParams.toMatrix` along charge blocks. -/
theorem charpoly_accMatrix [CommRing K] (p : AccParams K) :
    p.toMatrix.charpoly =
      (Polynomial.X - Polynomial.C p.a1) * (block12 p).charpoly *
        (block13 p).charpoly * (block23 p).charpoly * (Polynomial.X - Polynomial.C p.a3) := by
  rw [← Matrix.charpoly_reindex grlexEquiv p.toMatrix, reindex_grlexEquiv_toMatrix]
  simp only [blockMatrix, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_fin_one]; ring
end BlockFactorization

section SymmetriesAndGroup
variable {K : Type*}

/-- Scaling symmetry `M ↦ c • M`. -/
def scaleMatrix [SMul K K] (c : K) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K := c • M
@[simp] theorem scaleMatrix_apply [SMul K K] (c : K)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (a b : Fin 3 × Fin 3) :
    scaleMatrix c M a b = c • M a b := by rfl
/-- Transpose symmetry `M ↦ Mᵀ`. -/
def transposeMatrix (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K := Mᵀ
@[simp] theorem transposeMatrix_apply (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (a b : Fin 3 × Fin 3) : transposeMatrix M a b = M b a := by rfl
/-- Left-right tensor-factor flip symmetry `LR(M) (i, j) (k, l) = M (j, i) (l, k)`. -/
def lrSymMatrix (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K := Matrix.of fun a b ↦ M a.swap b.swap
@[simp] theorem lrSymMatrix_apply (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i j k l : Fin 3) : lrSymMatrix M (i, j) (k, l) = M (j, i) (l, k) := by rfl
/-- Basis reversal `|0⟩ ↔ |2⟩` symmetry `Z(M) (i, j) (k, l) = M (2-i, 2-j) (2-k, 2-l)`. -/
def rev02Matrix (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦ M (Fin.rev a.1, Fin.rev a.2) (Fin.rev b.1, Fin.rev b.2)
@[simp] theorem rev02Matrix_apply (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i j k l : Fin 3) :
    rev02Matrix M (i, j) (k, l) = M (Fin.rev i, Fin.rev j) (Fin.rev k, Fin.rev l) := by rfl

/-- Scaling action on `AccParams`. -/
def scaleParams [Mul K] (c : K) (p : AccParams K) : AccParams K :=
  ⟨c * p.a1, c * p.a12, c * p.b12, c * p.c12, c * p.d12, c * p.a13, c * p.x1, c * p.b13,
    c * p.x2, c * p.a2, c * p.x3, c * p.c13, c * p.x4, c * p.d13, c * p.a23, c * p.b23,
    c * p.c23, c * p.d23, c * p.a3⟩
theorem scaleParams_def [Mul K] (c : K) (p : AccParams K) :
    scaleParams c p = ⟨c * p.a1, c * p.a12, c * p.b12, c * p.c12, c * p.d12, c * p.a13,
      c * p.x1, c * p.b13, c * p.x2, c * p.a2, c * p.x3, c * p.c13, c * p.x4, c * p.d13,
      c * p.a23, c * p.b23, c * p.c23, c * p.d23, c * p.a3⟩ := by cases p; rfl
/-- Transpose action on `AccParams` (`bᵢⱼ ↔ cᵢⱼ`, `x₁ ↔ x₂`, `x₃ ↔ x₄`). -/
def transposeParams (p : AccParams K) : AccParams K :=
  ⟨p.a1, p.a12, p.c12, p.b12, p.d12, p.a13, p.x2, p.c13, p.x1, p.a2,
    p.x4, p.b13, p.x3, p.d13, p.a23, p.c23, p.b23, p.d23, p.a3⟩
theorem transposeParams_def (p : AccParams K) :
    transposeParams p = ⟨p.a1, p.a12, p.c12, p.b12, p.d12, p.a13, p.x2, p.c13, p.x1, p.a2,
      p.x4, p.b13, p.x3, p.d13, p.a23, p.c23, p.b23, p.d23, p.a3⟩ := by cases p; rfl
/-- Left-right symmetry action on `AccParams` (`aᵢⱼ ↔ dᵢⱼ`, `bᵢⱼ ↔ cᵢⱼ`, `x₁ ↔ x₄`, `x₂ ↔ x₃`). -/
def lrParams (p : AccParams K) : AccParams K :=
  ⟨p.a1, p.d12, p.c12, p.b12, p.a12, p.d13, p.x4, p.c13, p.x3, p.a2,
    p.x2, p.b13, p.x1, p.a13, p.d23, p.c23, p.b23, p.a23, p.a3⟩
theorem lrParams_def (p : AccParams K) :
    lrParams p = ⟨p.a1, p.d12, p.c12, p.b12, p.a12, p.d13, p.x4, p.c13, p.x3, p.a2,
      p.x2, p.b13, p.x1, p.a13, p.d23, p.c23, p.b23, p.a23, p.a3⟩ := by cases p; rfl
/-- `02`-symmetry action on `AccParams`. -/
def rev02Params (p : AccParams K) : AccParams K :=
  ⟨p.a3, p.d23, p.c23, p.b23, p.a23, p.d13, p.x4, p.c13, p.x3, p.a2,
    p.x2, p.b13, p.x1, p.a13, p.d12, p.c12, p.b12, p.a12, p.a1⟩
theorem rev02Params_def (p : AccParams K) :
    rev02Params p = ⟨p.a3, p.d23, p.c23, p.b23, p.a23, p.d13, p.x4, p.c13, p.x3, p.a2,
      p.x2, p.b13, p.x1, p.a13, p.d12, p.c12, p.b12, p.a12, p.a1⟩ := by cases p; rfl
@[simp] theorem scaleParams_x1 [Mul K] (c : K) (p : AccParams K) :
    (scaleParams c p).x1 = c * p.x1 := by rfl
@[simp] theorem scaleParams_x2 [Mul K] (c : K) (p : AccParams K) :
    (scaleParams c p).x2 = c * p.x2 := by rfl
@[simp] theorem scaleParams_x3 [Mul K] (c : K) (p : AccParams K) :
    (scaleParams c p).x3 = c * p.x3 := by rfl
@[simp] theorem scaleParams_x4 [Mul K] (c : K) (p : AccParams K) :
    (scaleParams c p).x4 = c * p.x4 := by rfl
@[simp] theorem transposeParams_x1 (p : AccParams K) : (transposeParams p).x1 = p.x2 := by rfl
@[simp] theorem transposeParams_x2 (p : AccParams K) : (transposeParams p).x2 = p.x1 := by rfl
@[simp] theorem transposeParams_x3 (p : AccParams K) : (transposeParams p).x3 = p.x4 := by rfl
@[simp] theorem transposeParams_x4 (p : AccParams K) : (transposeParams p).x4 = p.x3 := by rfl
@[simp] theorem lrParams_x1 (p : AccParams K) : (lrParams p).x1 = p.x4 := by rfl
@[simp] theorem lrParams_x2 (p : AccParams K) : (lrParams p).x2 = p.x3 := by rfl
@[simp] theorem lrParams_x3 (p : AccParams K) : (lrParams p).x3 = p.x2 := by rfl
@[simp] theorem lrParams_x4 (p : AccParams K) : (lrParams p).x4 = p.x1 := by rfl
@[simp] theorem rev02Params_x1 (p : AccParams K) : (rev02Params p).x1 = p.x4 := by rfl
@[simp] theorem rev02Params_x2 (p : AccParams K) : (rev02Params p).x2 = p.x3 := by rfl
@[simp] theorem rev02Params_x3 (p : AccParams K) : (rev02Params p).x3 = p.x2 := by rfl
@[simp] theorem rev02Params_x4 (p : AccParams K) : (rev02Params p).x4 = p.x1 := by rfl

@[simp] theorem toMatrix_scaleParams [Semiring K] (c : K) (p : AccParams K) :
    (scaleParams c p).toMatrix = scaleMatrix c p.toMatrix := by
  ext ⟨i, j⟩ ⟨k, l⟩; dsimp only [AccParams.toMatrix, Matrix.of_apply, scaleMatrix, scaleParams,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | rfl | exact (mul_zero c).symm
@[simp] theorem toMatrix_transposeParams [Zero K] (p : AccParams K) :
    (transposeParams p).toMatrix = transposeMatrix p.toMatrix := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [transposeMatrix_apply]
  dsimp only [AccParams.toMatrix, Matrix.of_apply, transposeParams]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
@[simp] theorem toMatrix_lrParams [Zero K] (p : AccParams K) :
    (lrParams p).toMatrix = lrSymMatrix p.toMatrix := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [lrSymMatrix_apply]
  dsimp only [AccParams.toMatrix, Matrix.of_apply, lrParams]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
@[simp] theorem toMatrix_rev02Params [Zero K] (p : AccParams K) :
    (rev02Params p).toMatrix = rev02Matrix p.toMatrix := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [rev02Matrix_apply]
  dsimp only [AccParams.toMatrix, Matrix.of_apply, rev02Params]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
@[simp] theorem transposeParams_transposeParams (p : AccParams K) :
    transposeParams (transposeParams p) = p := by dsimp only [transposeParams]
@[simp] theorem lrParams_lrParams (p : AccParams K) :
    lrParams (lrParams p) = p := by dsimp only [lrParams]
@[simp] theorem rev02Params_rev02Params (p : AccParams K) :
    rev02Params (rev02Params p) = p := by dsimp only [rev02Params]
theorem transposeParams_lrParams (p : AccParams K) :
    transposeParams (lrParams p) = lrParams (transposeParams p) := by
  dsimp only [transposeParams, lrParams]
theorem transposeParams_rev02Params (p : AccParams K) :
    transposeParams (rev02Params p) = rev02Params (transposeParams p) := by
  dsimp only [transposeParams, rev02Params]
theorem lrParams_rev02Params (p : AccParams K) :
    lrParams (rev02Params p) = rev02Params (lrParams p) := by dsimp only [lrParams, rev02Params]
theorem isACC_scaleMatrix [Semiring K] (c : K)
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} (h : IsACC M) :
    IsACC (scaleMatrix c M) := fun i j k l hne ↦ by simp [h i j k l hne]
theorem isStrictCC_scaleMatrix [Semiring K] (c : K)
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} (h : IsStrictCC M) :
    IsStrictCC (scaleMatrix c M) := fun i j k l hne ↦ by simp [h i j k l hne]
theorem isUnit_scaleMatrix [CommRing K] (c : Kˣ)
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} :
    IsUnit (scaleMatrix (c : K) M) ↔ IsUnit M := by
  simp only [Matrix.isUnit_iff_isUnit_det, scaleMatrix, Matrix.det_smul, Fintype.card_prod,
    Fintype.card_fin, IsUnit.mul_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨c.isUnit.pow 9, h⟩⟩
theorem braidAnomaly_scaleMatrix [CommRing K] (c : K)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (scaleMatrix c M) = (c ^ 3) • braidAnomaly M := by
  simp only [braidAnomaly_def, scaleMatrix, R1_smul, R2_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_sub]; ring_nf
theorem isACC_transposeMatrix_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsACC (transposeMatrix M) ↔ IsACC M := by
  constructor <;> intro h i j k l hne <;> simpa using h k l i j hne.symm
theorem isStrictCC_transposeMatrix_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsStrictCC (transposeMatrix M) ↔ IsStrictCC M := by
  constructor <;> intro h i j k l hne <;> simpa using h k l i j hne.symm
theorem isUnit_transposeMatrix_iff [CommRing K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsUnit (transposeMatrix M) ↔ IsUnit M := by
  simp [transposeMatrix, Matrix.isUnit_iff_isUnit_det]
theorem braidAnomaly_transposeMatrix [CommRing K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (transposeMatrix M) = (braidAnomaly M)ᵀ := by
  simp only [braidAnomaly_def, transposeMatrix, R1_transpose, R2_transpose, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.mul_assoc]
theorem braidAnomaly_transposeMatrix_eq_zero_iff [CommRing K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (transposeMatrix M) = 0 ↔ braidAnomaly M = 0 := by
  rw [braidAnomaly_transposeMatrix]; exact Matrix.transpose_eq_zero
theorem isACC_lrSymMatrix_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsACC (lrSymMatrix M) ↔ IsACC M := by
  constructor <;> intro h i j k l _ <;> simpa using h j i l k (by omega)
theorem isStrictCC_lrSymMatrix_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsStrictCC (lrSymMatrix M) ↔ IsStrictCC M := by
  constructor <;> intro h i j k l hne <;>
    simpa using h j i l k (by simpa [Finset.pair_comm] using hne)
theorem isUnit_lrSymMatrix_iff [CommRing K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsUnit (lrSymMatrix M) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  change IsUnit (M.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)).det ↔ IsUnit M.det
  rw [Matrix.det_reindex_self]
private def rev3 : Equiv.Perm (Fin 3 × Fin 3 × Fin 3) where
  toFun a := (a.2.2, a.2.1, a.1); invFun a := (a.2.2, a.2.1, a.1)
  left_inv _ := rfl; right_inv _ := rfl
private lemma matrix_mul_reindex {n : Type*} [Fintype n] [NonUnitalNonAssocSemiring K]
    (e : Equiv.Perm n) (A B : Matrix n n K) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext a b; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
private lemma reindex_eq_zero_iff {n : Type*} [Zero K] (e : Equiv.Perm n) (A : Matrix n n K) :
    A.reindex e e = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  ext a b; simpa [Matrix.reindex_apply] using congrArg (fun X : Matrix n n K ↦ X (e a) (e b)) h
private lemma braidAnomaly_lrSymMatrix_eq [Ring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (lrSymMatrix M) = - (braidAnomaly M).reindex rev3 rev3 := by
  have hr1 : R1 (lrSymMatrix M) = (R2 M).reindex rev3 rev3 := by ext ⟨a, b, c⟩ ⟨d, e, f⟩; rfl
  have hr2 : R2 (lrSymMatrix M) = (R1 M).reindex rev3 rev3 := by ext ⟨a, b, c⟩ ⟨d, e, f⟩; rfl
  rw [braidAnomaly_def, hr1, hr2, matrix_mul_reindex, matrix_mul_reindex, matrix_mul_reindex,
    matrix_mul_reindex]; ext x y; simp [braidAnomaly_apply]
theorem braidAnomaly_lrSymMatrix_apply [Ring K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    braidAnomaly (lrSymMatrix M) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      - braidAnomaly M (i₃, i₂, i₁) (j₃, j₂, j₁) := by rw [braidAnomaly_lrSymMatrix_eq]; rfl
theorem braidAnomaly_lrSymMatrix_eq_zero_iff [Ring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (lrSymMatrix M) = 0 ↔ braidAnomaly M = 0 := by
  rw [braidAnomaly_lrSymMatrix_eq, neg_eq_zero, reindex_eq_zero_iff]
private def finRevEquiv : Equiv.Perm (Fin 3) where
  toFun := Fin.rev; invFun := Fin.rev; left_inv := Fin.rev_rev; right_inv := Fin.rev_rev
private def revPairEquiv : Equiv.Perm (Fin 3 × Fin 3) :=
  Equiv.prodCongr finRevEquiv finRevEquiv
private def revTripleEquiv : Equiv.Perm (Fin 3 × Fin 3 × Fin 3) :=
  Equiv.prodCongr finRevEquiv (Equiv.prodCongr finRevEquiv finRevEquiv)
theorem isACC_rev02Matrix_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsACC (rev02Matrix M) ↔ IsACC M := by
  have hr (i j k l : Fin 3) : (i : ℕ) + j ≠ k + l ↔
      (Fin.rev i : ℕ) + Fin.rev j ≠ Fin.rev k + Fin.rev l := by simp [Fin.val_rev]; omega
  refine ⟨fun h i j k l hne ↦ ?_, fun h i j k l hne ↦ h _ _ _ _ ((hr i j k l).mp hne)⟩
  simpa [Fin.rev_rev] using
    h (Fin.rev i) (Fin.rev j) (Fin.rev k) (Fin.rev l) ((hr i j k l).mp hne)
theorem isStrictCC_rev02Matrix_iff [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsStrictCC (rev02Matrix M) ↔ IsStrictCC M := by
  have hs (i j k l : Fin 3) : ({i, j} : Finset (Fin 3)) ≠ {k, l} ↔
      ({Fin.rev i, Fin.rev j} : Finset (Fin 3)) ≠ {Fin.rev k, Fin.rev l} := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  refine ⟨fun h i j k l hne ↦ ?_, fun h i j k l hne ↦ h _ _ _ _ ((hs i j k l).mp hne)⟩
  simpa [Fin.rev_rev] using
    h (Fin.rev i) (Fin.rev j) (Fin.rev k) (Fin.rev l) ((hs i j k l).mp hne)
theorem isUnit_rev02Matrix_iff [CommRing K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsUnit (rev02Matrix M) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  change IsUnit (M.reindex revPairEquiv revPairEquiv).det ↔ IsUnit M.det
  rw [Matrix.det_reindex_self]
private lemma braidAnomaly_rev02Matrix_eq [Ring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (rev02Matrix M) = (braidAnomaly M).reindex revTripleEquiv revTripleEquiv := by
  have hr1 : R1 (rev02Matrix M) = (R1 M).reindex revTripleEquiv revTripleEquiv := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩; simp [R1_apply, revTripleEquiv, finRevEquiv, Fin.rev_inj]
  have hr2 : R2 (rev02Matrix M) = (R2 M).reindex revTripleEquiv revTripleEquiv := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩; simp [R2_apply, revTripleEquiv, finRevEquiv, Fin.rev_inj]
  rw [braidAnomaly_def, hr1, hr2, matrix_mul_reindex, matrix_mul_reindex, matrix_mul_reindex,
    matrix_mul_reindex]; rfl
theorem braidAnomaly_rev02Matrix_apply [Ring K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    braidAnomaly (rev02Matrix M) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      braidAnomaly M (Fin.rev i₁, Fin.rev i₂, Fin.rev i₃)
        (Fin.rev j₁, Fin.rev j₂, Fin.rev j₃) := by rw [braidAnomaly_rev02Matrix_eq]; rfl
theorem braidAnomaly_rev02Matrix_eq_zero_iff [Ring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (rev02Matrix M) = 0 ↔ braidAnomaly M = 0 := by
  rw [braidAnomaly_rev02Matrix_eq, reindex_eq_zero_iff]
/-- Matrix-entry permutation realizing `T` (transpose) symmetry. -/
def tEntryPerm : Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  Equiv.prodComm (Fin 3 × Fin 3) (Fin 3 × Fin 3)
/-- Matrix-entry permutation realizing `LR` (left-right tensor swap) symmetry. -/
def lEntryPerm : Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  Equiv.prodCongr (Equiv.prodComm (Fin 3) (Fin 3)) (Equiv.prodComm (Fin 3) (Fin 3))
/-- Matrix-entry permutation realizing `02` (basis reversal) symmetry. -/
def zEntryPerm : Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  Equiv.prodCongr revPairEquiv revPairEquiv
theorem tEntryPerm_sq : tEntryPerm * tEntryPerm = 1 := Equiv.ext fun _ ↦ rfl
theorem lEntryPerm_sq : lEntryPerm * lEntryPerm = 1 := Equiv.ext fun _ ↦ rfl
theorem zEntryPerm_sq : zEntryPerm * zEntryPerm = 1 := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ <;> simp [zEntryPerm, revPairEquiv, finRevEquiv, Fin.rev_rev]
theorem tEntryPerm_comm_lEntryPerm : tEntryPerm * lEntryPerm = lEntryPerm * tEntryPerm := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ <;> rfl
theorem tEntryPerm_comm_zEntryPerm : tEntryPerm * zEntryPerm = zEntryPerm * tEntryPerm := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ <;> rfl
theorem lEntryPerm_comm_zEntryPerm : lEntryPerm * zEntryPerm = zEntryPerm * lEntryPerm := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ <;> rfl
/-- The 8-element ACC symmetry group generated by `{T, LR, 02}`. -/
def accSymGroup : Subgroup (Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))) :=
  Subgroup.closure {tEntryPerm, lEntryPerm, zEntryPerm}
/-- Generator `T` in `accSymGroup`. -/
def accSymT : accSymGroup := ⟨tEntryPerm, Subgroup.subset_closure (by simp)⟩
/-- Generator `LR` in `accSymGroup`. -/
def accSymL : accSymGroup := ⟨lEntryPerm, Subgroup.subset_closure (by simp)⟩
/-- Generator `02` in `accSymGroup`. -/
def accSymZ : accSymGroup := ⟨zEntryPerm, Subgroup.subset_closure (by simp)⟩
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private def entryWord (v : Fin 3 → ZMod 2) : Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  (if v 0 = 0 then 1 else tEntryPerm) * (if v 1 = 0 then 1 else lEntryPerm) *
    (if v 2 = 0 then 1 else zEntryPerm)
private lemma ite_invol_mul {α : Type*} [Monoid α] (x : α) (hx : x * x = 1) (a b : ZMod 2) :
    (if a = 0 then (1 : α) else x) * (if b = 0 then 1 else x) =
      if a + b = 0 then 1 else x := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [hx, show (1 : ZMod 2) + 1 = 0 by decide]
private lemma ite_comm_ite {α : Type*} [Monoid α] {x y : α} (hxy : x * y = y * x)
    (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : α) else x) * (if q then 1 else y) =
      (if q then 1 else y) * (if p then 1 else x) := by split_ifs <;> simp [hxy]
private lemma entryWord_mem (v : Fin 3 → ZMod 2) : entryWord v ∈ accSymGroup := by
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_ <;> split_ifs
  all_goals first | exact Subgroup.one_mem _ | exact Subgroup.subset_closure (by simp)
private def accSymHom : Multiplicative (Fin 3 → ZMod 2) →* accSymGroup where
  toFun v := ⟨entryWord v.toAdd, entryWord_mem v.toAdd⟩
  map_one' := by ext1; simp [entryWord]
  map_mul' u v := by
    ext1; simp only [toAdd_mul, Pi.add_apply, Subgroup.coe_mul, entryWord, mul_assoc]; symm
    have htl := ite_comm_ite tEntryPerm_comm_lEntryPerm (v.toAdd 0 = 0) (u.toAdd 1 = 0)
    have htz := ite_comm_ite tEntryPerm_comm_zEntryPerm (v.toAdd 0 = 0) (u.toAdd 2 = 0)
    have hlz := ite_comm_ite lEntryPerm_comm_zEntryPerm (v.toAdd 1 = 0) (u.toAdd 2 = 0)
    rw [← mul_assoc (if u.toAdd 2 = 0 then 1 else zEntryPerm) _, ← htz, mul_assoc,
      ← mul_assoc (if u.toAdd 2 = 0 then 1 else zEntryPerm) _, ← hlz, mul_assoc,
      ite_invol_mul _ zEntryPerm_sq,
      ← mul_assoc (if u.toAdd 1 = 0 then 1 else lEntryPerm) _, ← htl, mul_assoc,
      ← mul_assoc (if u.toAdd 1 = 0 then 1 else lEntryPerm) _, ite_invol_mul _ lEntryPerm_sq,
      ← mul_assoc (if u.toAdd 0 = 0 then 1 else tEntryPerm) _, ite_invol_mul _ tEntryPerm_sq]
private lemma accSymHom_injective : Function.Injective accSymHom := by
  rw [injective_iff_map_eq_one]; intro v hv
  have h1 : entryWord v.toAdd ((0, 1), (0, 1)) = ((0, 1), (0, 1)) := by
    simpa [accSymHom] using congrArg (fun g : accSymGroup ↦ g.1 ((0, 1), (0, 1))) hv
  have h2 : entryWord v.toAdd ((0, 1), (1, 0)) = ((0, 1), (1, 0)) := by
    simpa [accSymHom] using congrArg (fun g : accSymGroup ↦ g.1 ((0, 1), (1, 0))) hv
  have hv0 : ∀ i : Fin 3, v.toAdd i = 0 := by
    intro i; rcases zmod2_eq_zero_or_one (v.toAdd 0) with p0 | p0 <;>
      rcases zmod2_eq_zero_or_one (v.toAdd 1) with p1 | p1 <;>
      rcases zmod2_eq_zero_or_one (v.toAdd 2) with p2 | p2
    · fin_cases i <;> assumption
    all_goals exfalso; simp only [entryWord, p0, p1, p2] at h1 h2; revert h1 h2; decide
  ext i; exact hv0 i
private lemma accSymHom_surjective : Function.Surjective accSymHom := by
  have hle : accSymGroup ≤ (accSymGroup.subtype.comp accSymHom).range := by
    change Subgroup.closure {tEntryPerm, lEntryPerm, zEntryPerm} ≤ _; rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨Multiplicative.ofAdd ![1, 0, 0], by simp [accSymHom, entryWord]⟩
    · exact ⟨Multiplicative.ofAdd ![0, 1, 0], by simp [accSymHom, entryWord]⟩
    · exact ⟨Multiplicative.ofAdd ![0, 0, 1], by simp [accSymHom, entryWord]⟩
  rintro ⟨g, hg⟩; obtain ⟨v, hv⟩ := hle hg; exact ⟨v, Subtype.ext hv⟩
/-- Group isomorphism `Multiplicative (Fin 3 → ZMod 2) ≃* accSymGroup` (abelian, order `8`).
Records the exact symmetry group in §2.2 of `maincleanYB3.tex` (where line 489 erroneously
states `DihedralGroup 4`). -/
noncomputable def accSymEquiv : Multiplicative (Fin 3 → ZMod 2) ≃* accSymGroup :=
  MulEquiv.ofBijective accSymHom ⟨accSymHom_injective, accSymHom_surjective⟩
theorem accSymGroup_card : Nat.card accSymGroup = 8 := by
  rw [← Nat.card_congr accSymEquiv.toEquiv, Nat.card_eq_fintype_card]; decide
theorem accSymGroup_comm (g h : accSymGroup) : g * h = h * g := by
  obtain ⟨u, rfl⟩ := accSymEquiv.surjective g; obtain ⟨v, rfl⟩ := accSymEquiv.surjective h
  rw [← map_mul, ← map_mul, mul_comm u v]
theorem accSymGroup_sq (g : accSymGroup) : g * g = 1 := by
  obtain ⟨u, rfl⟩ := accSymEquiv.surjective g; rw [← map_mul, ← map_one accSymEquiv]; congr 1
  ext i; change u.toAdd i + u.toAdd i = 0
  rcases zmod2_eq_zero_or_one (u.toAdd i) with h | h <;> rw [h] <;> decide
/-- `accSymGroup` is NOT isomorphic to `DihedralGroup 4` (erratum at `maincleanYB3.tex:489`). -/
theorem accSymGroup_not_iso_dihedralGroup4 : ¬ Nonempty (accSymGroup ≃* DihedralGroup 4) := by
  rintro ⟨e⟩; have h2 := congrArg e (accSymGroup_sq (e.symm (DihedralGroup.r 1)))
  rw [map_mul, map_one, e.apply_symm_apply] at h2
  change DihedralGroup.r (1 + 1 : ZMod 4) = DihedralGroup.r (0 : ZMod 4) at h2
  have : (2 : ZMod 4) = 0 := by injection h2
  revert this; decide
/-- Left action of entry permutations on `9 × 9` matrices. -/
def applyEntryPerm (σ : Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)))
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  Matrix.of fun a b ↦ M (σ⁻¹ (a, b)).1 (σ⁻¹ (a, b)).2
@[simp] theorem applyEntryPerm_one (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    applyEntryPerm 1 M = M := by ext a b; simp [applyEntryPerm]
@[simp] theorem applyEntryPerm_mul (σ τ : Equiv.Perm ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)))
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    applyEntryPerm (σ * τ) M = applyEntryPerm σ (applyEntryPerm τ M) := by
  ext a b; simp [applyEntryPerm, Equiv.Perm.mul_def]
@[simp] theorem applyEntryPerm_tEntryPerm (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    applyEntryPerm tEntryPerm M = transposeMatrix M := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [applyEntryPerm, tEntryPerm]
@[simp] theorem applyEntryPerm_lEntryPerm (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    applyEntryPerm lEntryPerm M = lrSymMatrix M := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [applyEntryPerm, lEntryPerm]
@[simp] theorem applyEntryPerm_zEntryPerm (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    applyEntryPerm zEntryPerm M = rev02Matrix M := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [applyEntryPerm, zEntryPerm, revPairEquiv, finRevEquiv, rev02Matrix_apply]
private lemma accSymGroup_preserves (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K → Prop)
    (hT : ∀ M, P (transposeMatrix M) ↔ P M) (hL : ∀ M, P (lrSymMatrix M) ↔ P M)
    (hZ : ∀ M, P (rev02Matrix M) ↔ P M)
    (g : accSymGroup) (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    P (applyEntryPerm g.1 M) ↔ P M := by
  obtain ⟨g, hg⟩ := g; change g ∈ Subgroup.closure {tEntryPerm, lEntryPerm, zEntryPerm} at hg
  induction hg using Subgroup.closure_induction generalizing M with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl <;> [simpa using hT M; simpa using hL M; simpa using hZ M]
  | one => simp
  | mul x y _ _ ihx ihy => rw [applyEntryPerm_mul, ihx, ihy]
  | inv x _ ihx =>
    have h := ihx (applyEntryPerm x⁻¹ M)
    rw [← applyEntryPerm_mul, mul_inv_cancel, applyEntryPerm_one] at h; exact h.symm
theorem isACC_applyEntryPerm_iff [Zero K] (g : accSymGroup)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) : IsACC (applyEntryPerm g.1 M) ↔ IsACC M :=
  accSymGroup_preserves IsACC isACC_transposeMatrix_iff isACC_lrSymMatrix_iff
    isACC_rev02Matrix_iff g M
theorem isStrictCC_applyEntryPerm_iff [Zero K] (g : accSymGroup)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsStrictCC (applyEntryPerm g.1 M) ↔ IsStrictCC M :=
  accSymGroup_preserves IsStrictCC isStrictCC_transposeMatrix_iff isStrictCC_lrSymMatrix_iff
    isStrictCC_rev02Matrix_iff g M
theorem isUnit_applyEntryPerm_iff [CommRing K] (g : accSymGroup)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) : IsUnit (applyEntryPerm g.1 M) ↔ IsUnit M :=
  accSymGroup_preserves IsUnit isUnit_transposeMatrix_iff isUnit_lrSymMatrix_iff
    isUnit_rev02Matrix_iff g M
theorem braidAnomaly_applyEntryPerm_eq_zero_iff [CommRing K] (g : accSymGroup)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    braidAnomaly (applyEntryPerm g.1 M) = 0 ↔ braidAnomaly M = 0 :=
  accSymGroup_preserves (fun X ↦ braidAnomaly X = 0)
    braidAnomaly_transposeMatrix_eq_zero_iff braidAnomaly_lrSymMatrix_eq_zero_iff
    braidAnomaly_rev02Matrix_eq_zero_iff g M

/-- Action of `accSymGroup` on `AccParams K`. -/
def symParams [Zero K] (g : accSymGroup) (p : AccParams K) : AccParams K :=
  AccParams.ofMatrix (applyEntryPerm g.1 p.toMatrix)
@[simp] theorem toMatrix_symParams [Zero K] (g : accSymGroup) (p : AccParams K) :
    (symParams g p).toMatrix = applyEntryPerm g.1 p.toMatrix :=
  AccParams.toMatrix_ofMatrix ((isACC_applyEntryPerm_iff g p.toMatrix).mpr (isACC_toMatrix p))
@[simp] theorem symParams_one [Zero K] (p : AccParams K) : symParams 1 p = p := by
  simp [symParams]
@[simp] theorem symParams_mul [Zero K] (g h : accSymGroup) (p : AccParams K) :
    symParams (g * h) p = symParams g (symParams h p) := by
  rw [symParams, Subgroup.coe_mul, applyEntryPerm_mul, ← toMatrix_symParams h p]; rfl
@[simp] theorem symParams_accSymT [Zero K] (p : AccParams K) :
    symParams accSymT p = transposeParams p := by
  apply AccParams.ext <;> simp [symParams, accSymT, transposeParams]
@[simp] theorem symParams_accSymL [Zero K] (p : AccParams K) :
    symParams accSymL p = lrParams p := by
  apply AccParams.ext <;> simp [symParams, accSymL, lrParams]
@[simp] theorem symParams_accSymZ [Zero K] (p : AccParams K) :
    symParams accSymZ p = rev02Params p := by
  apply AccParams.ext <;> simp [symParams, accSymZ, rev02Params]
theorem isStrictCC_symParams_iff [Zero K] (g : accSymGroup) (p : AccParams K) :
    IsStrictCC (symParams g p).toMatrix ↔ IsStrictCC p.toMatrix := by
  rw [toMatrix_symParams, isStrictCC_applyEntryPerm_iff]
theorem isUnit_symParams_iff [CommRing K] (g : accSymGroup) (p : AccParams K) :
    IsUnit (symParams g p).toMatrix ↔ IsUnit p.toMatrix := by
  rw [toMatrix_symParams, isUnit_applyEntryPerm_iff]
theorem braidAnomaly_symParams_eq_zero_iff [CommRing K] (g : accSymGroup) (p : AccParams K) :
    braidAnomaly (symParams g p).toMatrix = 0 ↔ braidAnomaly p.toMatrix = 0 := by
  rw [toMatrix_symParams, braidAnomaly_applyEntryPerm_eq_zero_iff]
/-- Composing `LR` and `02` swaps `(a₁, block12)` with `(a₃, block23)` and fixes `block13`. -/
theorem symParams_accSymL_mul_accSymZ [Zero K] (p : AccParams K) :
    (symParams (accSymL * accSymZ) p).a1 = p.a3 ∧ (symParams (accSymL * accSymZ) p).a3 = p.a1 ∧
      block12 (symParams (accSymL * accSymZ) p) = block23 p ∧
      block23 (symParams (accSymL * accSymZ) p) = block12 p ∧
      block13 (symParams (accSymL * accSymZ) p) = block13 p := by
  simp only [symParams_mul, symParams_accSymL, symParams_accSymZ]
  refine ⟨by simp [lrParams, rev02Params], by simp [lrParams, rev02Params], ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [lrParams, rev02Params]
end SymmetriesAndGroup

section SixCaseReduction
variable {K : Type*} [Zero K] (p : AccParams K)

/-- Support Case 1: `x₁, x₂, x₃, x₄` all nonzero. -/
def IsCase1 : Prop := p.x1 ≠ 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧ p.x4 ≠ 0
/-- Support Case 2: `x₁, x₂, x₃ ≠ 0` and `x₄ = 0`. -/
def IsCase2 : Prop := p.x1 ≠ 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧ p.x4 = 0
/-- Support Case 3: `x₁ = x₂ = 0` and `x₃, x₄ ≠ 0`. -/
def IsCase3 : Prop := p.x1 = 0 ∧ p.x2 = 0 ∧ p.x3 ≠ 0 ∧ p.x4 ≠ 0
/-- Support Case 4: `x₁, x₃ ≠ 0` and `x₂ = x₄ = 0`. -/
def IsCase4 : Prop := p.x1 ≠ 0 ∧ p.x2 = 0 ∧ p.x3 ≠ 0 ∧ p.x4 = 0
/-- Support Case 5: `x₂, x₃ ≠ 0` and `x₁ = x₄ = 0`. -/
def IsCase5 : Prop := p.x1 = 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧ p.x4 = 0
/-- Support Case 6: `x₁ = x₂ = x₃ = 0` and `x₄ ≠ 0`. -/
def IsCase6 : Prop := p.x1 = 0 ∧ p.x2 = 0 ∧ p.x3 = 0 ∧ p.x4 ≠ 0
@[simp] theorem isCase1_iff : IsCase1 p ↔ p.x1 ≠ 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧ p.x4 ≠ 0 := Iff.rfl
@[simp] theorem isCase2_iff : IsCase2 p ↔ p.x1 ≠ 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧ p.x4 = 0 := Iff.rfl
@[simp] theorem isCase3_iff : IsCase3 p ↔ p.x1 = 0 ∧ p.x2 = 0 ∧ p.x3 ≠ 0 ∧ p.x4 ≠ 0 := Iff.rfl
@[simp] theorem isCase4_iff : IsCase4 p ↔ p.x1 ≠ 0 ∧ p.x2 = 0 ∧ p.x3 ≠ 0 ∧ p.x4 = 0 := Iff.rfl
@[simp] theorem isCase5_iff : IsCase5 p ↔ p.x1 = 0 ∧ p.x2 ≠ 0 ∧ p.x3 ≠ 0 ∧ p.x4 = 0 := Iff.rfl
@[simp] theorem isCase6_iff : IsCase6 p ↔ p.x1 = 0 ∧ p.x2 = 0 ∧ p.x3 = 0 ∧ p.x4 ≠ 0 := Iff.rfl
/-- Support pattern belongs to one of Cases 1–6. -/
def InSixCases : Prop := IsCase1 p ∨ IsCase2 p ∨ IsCase3 p ∨ IsCase4 p ∨ IsCase5 p ∨ IsCase6 p
@[simp] theorem inSixCases_iff :
    InSixCases p ↔
      IsCase1 p ∨ IsCase2 p ∨ IsCase3 p ∨ IsCase4 p ∨ IsCase5 p ∨ IsCase6 p := Iff.rfl

/-- Every non-SCC support pattern `(x₁, x₂, x₃, x₄)` maps into Cases 1–6 via
`{id, T, LR, T ∘ LR}`. -/
theorem exists_klein_inSixCases (hp : p.x1 ≠ 0 ∨ p.x2 ≠ 0 ∨ p.x3 ≠ 0 ∨ p.x4 ≠ 0) :
    InSixCases p ∨ InSixCases (transposeParams p) ∨ InSixCases (lrParams p) ∨
      InSixCases (transposeParams (lrParams p)) := by
  by_cases h1 : p.x1 = 0 <;> by_cases h2 : p.x2 = 0 <;>
    by_cases h3 : p.x3 = 0 <;> by_cases h4 : p.x4 = 0 <;>
    solve
      | (exfalso; simp [h1, h2, h3, h4] at hp)
      | (left; simp [h1, h2, h3, h4]) | (right; left; simp [h1, h2, h3, h4])
      | (right; right; left; simp [h1, h2, h3, h4])
      | (right; right; right; simp [h1, h2, h3, h4])

/-- Subgroup form of the six-case reduction: some `g ∈ {1, T, LR, T * LR} ≤ accSymGroup`
maps `p` into `InSixCases`. -/
theorem exists_sym_inSixCases (hp : p.x1 ≠ 0 ∨ p.x2 ≠ 0 ∨ p.x3 ≠ 0 ∨ p.x4 ≠ 0) :
    ∃ g : accSymGroup, (g = 1 ∨ g = accSymT ∨ g = accSymL ∨ g = accSymT * accSymL) ∧
      InSixCases (symParams g p) := by
  rcases exists_klein_inSixCases p hp with h | h | h | h
  · exact ⟨1, Or.inl rfl, by simpa⟩
  · exact ⟨accSymT, Or.inr (Or.inl rfl), by simpa⟩
  · exact ⟨accSymL, Or.inr (Or.inr (Or.inl rfl)), by simpa⟩
  · exact ⟨accSymT * accSymL, Or.inr (Or.inr (Or.inr rfl)), by simpa⟩
end SixCaseReduction
end Papers.arxiv_2310_03816
