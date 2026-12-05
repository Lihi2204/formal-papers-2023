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

public import Papers.arxiv_2310_03816.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Appendix Equations (`A1`–`A109`) for the Additive Charge-Conserving Yang–Baxter System

Formalization of the cubic Yang–Baxter equations for the 3-dimensional additive charge-conserving
ansatz of Hietarinta–Martin–Rowell (*Solutions to the constant Yang-Baxter equation: additive
charge conservation in three dimensions*, `arXiv:2310.03816`). Provides reduced triple-sum
formulas for `braidAnomaly`, off-sector charge-conservation vanishing
(`braidAnomaly_acc_eq_zero_of_charge_ne`), explicit formulas for the first three rows, the 109
cubic polynomial constraints (`EqsOneTerm`–`EqsFiveTerm`, `Eqs109`, and projections
`Eqs109.a1`–`Eqs109.a109`), and the full equivalence `braidAnomaly_eq_zero_iff_eqs109`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

section BraidTripleSums
variable {K : Type*}

private lemma mul3_apply [NonUnitalNonAssocSemiring K]
    (A B C : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K)
    (i j : Fin 3 × Fin 3 × Fin 3) :
    (A * B * C) i j =
      ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₁ : Fin 3, ∑ b₂ : Fin 3, ∑ b₃ : Fin 3,
        A i (a₁, a₂, a₃) * B (a₁, a₂, a₃) (b₁, b₂, b₃) * C (b₁, b₂, b₃) j := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

private lemma sum_if_const {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : Prop) [Decidable p] (f : α → M) :
    (∑ x : α, if p then f x else 0) = if p then ∑ x : α, f x else 0 := by
  split_ifs <;> simp

private lemma braid_lhs_apply [Semiring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    (R1 M * R2 M * R1 M) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        M (i₁, i₂) (a₁, a₂) * M (a₂, i₃) (b₂, j₃) * M (a₁, b₂) (j₁, j₂) := by
  rw [mul3_apply]
  simp only [R1_apply, R2_apply, ite_mul, zero_mul, mul_ite, mul_zero, sum_if_const,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma braid_rhs_apply [Semiring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    (R2 M * R1 M * R2 M) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₂ : Fin 3,
        M (i₂, i₃) (a₂, a₃) * M (i₁, a₂) (j₁, b₂) * M (b₂, a₃) (j₂, j₃) := by
  rw [mul3_apply]
  simp only [R1_apply, R2_apply, ite_mul, zero_mul, mul_ite, mul_zero, sum_if_const,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma braidAnomaly_acc_apply [Ring K] (p : AccParams K) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) =
      (∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        p.toMatrix (i₁, i₂) (a₁, a₂) * p.toMatrix (a₂, i₃) (b₂, j₃) *
          p.toMatrix (a₁, b₂) (j₁, j₂)) -
      (∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₂ : Fin 3,
        p.toMatrix (i₂, i₃) (a₂, a₃) * p.toMatrix (i₁, a₂) (j₁, b₂) *
          p.toMatrix (b₂, a₃) (j₂, j₃)) := by
  rw [braidAnomaly_apply, braid_lhs_apply, braid_rhs_apply]

/-- Off-sector vanishing: entries of `braidAnomaly p.toMatrix` with unequal total input and
output charge vanish. -/
theorem braidAnomaly_acc_eq_zero_of_charge_ne [CommRing K] (p : AccParams K)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (h : (i₁ : ℕ) + i₂ + i₃ ≠ j₁ + j₂ + j₃) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rw [braidAnomaly_acc_apply, sub_eq_zero]
  have hacc := (isACC_iff _).mp (isACC_toMatrix p)
  have hl : (∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
      p.toMatrix (i₁, i₂) (a₁, a₂) * p.toMatrix (a₂, i₃) (b₂, j₃) *
        p.toMatrix (a₁, b₂) (j₁, j₂)) = 0 := by
    refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦
      Finset.sum_eq_zero fun b₂ _ ↦ ?_
    by_cases h1 : (i₁ : ℕ) + i₂ = a₁ + a₂
    · by_cases h2 : (a₂ : ℕ) + i₃ = b₂ + j₃
      · have h3 : (a₁ : ℕ) + b₂ ≠ j₁ + j₂ := by omega
        rw [hacc a₁ b₂ j₁ j₂ h3, mul_zero]
      · rw [hacc a₂ i₃ b₂ j₃ h2, mul_zero, zero_mul]
    · rw [hacc i₁ i₂ a₁ a₂ h1, zero_mul, zero_mul]
  have hr : (∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₂ : Fin 3,
      p.toMatrix (i₂, i₃) (a₂, a₃) * p.toMatrix (i₁, a₂) (j₁, b₂) *
        p.toMatrix (b₂, a₃) (j₂, j₃)) = 0 := by
    refine Finset.sum_eq_zero fun a₂ _ ↦ Finset.sum_eq_zero fun a₃ _ ↦
      Finset.sum_eq_zero fun b₂ _ ↦ ?_
    by_cases h1 : (i₂ : ℕ) + i₃ = a₂ + a₃
    · by_cases h2 : (i₁ : ℕ) + a₂ = j₁ + b₂
      · have h3 : (b₂ : ℕ) + a₃ ≠ j₂ + j₃ := by omega
        rw [hacc b₂ a₃ j₂ j₃ h3, mul_zero]
      · rw [hacc i₁ a₂ j₁ b₂ h2, mul_zero, zero_mul]
    · rw [hacc i₂ i₃ a₂ a₃ h1, zero_mul, zero_mul]
  rw [hl, hr]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma braidAnomaly_acc_mul_apply [Ring K] (p : AccParams K)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) =
      (∑ a₁ : Fin 3, ∑ a₂ : Fin 3, p.toMatrix (i₁, i₂) (a₁, a₂) *
        ∑ b₂ : Fin 3, p.toMatrix (a₂, i₃) (b₂, j₃) * p.toMatrix (a₁, b₂) (j₁, j₂)) -
      (∑ a₂ : Fin 3, ∑ a₃ : Fin 3, p.toMatrix (i₂, i₃) (a₂, a₃) *
        ∑ b₂ : Fin 3, p.toMatrix (i₁, a₂) (j₁, b₂) * p.toMatrix (b₂, a₃) (j₂, j₃)) := by
  rw [braidAnomaly_acc_apply]; simp only [mul_assoc, Finset.mul_sum]

private lemma sum_toMatrix_mul [Semiring K] (p : AccParams K) (i₁ i₂ : Fin 3)
    (f : Fin 3 → Fin 3 → K) :
    (∑ a₁ : Fin 3, ∑ a₂ : Fin 3, p.toMatrix (i₁, i₂) (a₁, a₂) * f a₁ a₂) =
      match i₁, i₂ with
      | 0, 0 => p.a1 * f 0 0
      | 0, 1 => p.a12 * f 0 1 + p.b12 * f 1 0
      | 1, 0 => p.c12 * f 0 1 + p.d12 * f 1 0
      | 0, 2 => p.a13 * f 0 2 + p.x1 * f 1 1 + p.b13 * f 2 0
      | 1, 1 => p.x2 * f 0 2 + p.a2 * f 1 1 + p.x3 * f 2 0
      | 2, 0 => p.c13 * f 0 2 + p.x4 * f 1 1 + p.d13 * f 2 0
      | 1, 2 => p.a23 * f 1 2 + p.b23 * f 2 1
      | 2, 1 => p.c23 * f 1 2 + p.d23 * f 2 1
      | 2, 2 => p.a3 * f 2 2 := by
  rcases fin3_cases i₁ with rfl | rfl | rfl <;> rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, AccParams.toMatrix_apply, zero_mul, add_zero, zero_add]

private lemma sum_toMatrix_fst [Semiring K] (p : AccParams K) (a b j : Fin 3)
    (g : Fin 3 → K) :
    (∑ b₂ : Fin 3, p.toMatrix (a, b) (b₂, j) * g b₂) =
      match a, b, j with
      | 0, 0, 0 => p.a1 * g 0
      | 0, 1, 0 => p.b12 * g 1 | 0, 1, 1 => p.a12 * g 0
      | 1, 0, 0 => p.d12 * g 1 | 1, 0, 1 => p.c12 * g 0
      | 0, 2, 0 => p.b13 * g 2 | 0, 2, 1 => p.x1 * g 1 | 0, 2, 2 => p.a13 * g 0
      | 1, 1, 0 => p.x3 * g 2 | 1, 1, 1 => p.a2 * g 1 | 1, 1, 2 => p.x2 * g 0
      | 2, 0, 0 => p.d13 * g 2 | 2, 0, 1 => p.x4 * g 1 | 2, 0, 2 => p.c13 * g 0
      | 1, 2, 1 => p.b23 * g 2 | 1, 2, 2 => p.a23 * g 1
      | 2, 1, 1 => p.d23 * g 2 | 2, 1, 2 => p.c23 * g 1
      | 2, 2, 2 => p.a3 * g 2
      | _, _, _ => 0 := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, AccParams.toMatrix_apply, zero_mul, add_zero, zero_add]

private lemma sum_toMatrix_snd [Semiring K] (p : AccParams K) (i a j : Fin 3)
    (g : Fin 3 → K) :
    (∑ b₂ : Fin 3, p.toMatrix (i, a) (j, b₂) * g b₂) =
      match i, a, j with
      | 0, 0, 0 => p.a1 * g 0
      | 0, 1, 0 => p.a12 * g 1 | 0, 1, 1 => p.b12 * g 0
      | 1, 0, 0 => p.c12 * g 1 | 1, 0, 1 => p.d12 * g 0
      | 0, 2, 0 => p.a13 * g 2 | 0, 2, 1 => p.x1 * g 1 | 0, 2, 2 => p.b13 * g 0
      | 1, 1, 0 => p.x2 * g 2 | 1, 1, 1 => p.a2 * g 1 | 1, 1, 2 => p.x3 * g 0
      | 2, 0, 0 => p.c13 * g 2 | 2, 0, 1 => p.x4 * g 1 | 2, 0, 2 => p.d13 * g 0
      | 1, 2, 1 => p.a23 * g 2 | 1, 2, 2 => p.b23 * g 1
      | 2, 1, 1 => p.c23 * g 2 | 2, 1, 2 => p.d23 * g 1
      | 2, 2, 2 => p.a3 * g 2
      | _, _, _ => 0 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, AccParams.toMatrix_apply, zero_mul, add_zero, zero_add]

end BraidTripleSums

section AppendixEquations
variable {K : Type*}

/-- The 8 one-term cubic Yang–Baxter equations. -/
def EqsOneTerm [CommRing K] (p : AccParams K) : Prop :=
  p.a12 * p.c12 * p.d12 = 0 ∧
  p.a12 * p.b12 * p.d12 = 0 ∧
  p.a23 * p.c23 * p.d23 = 0 ∧
  p.a23 * p.b23 * p.d23 = 0 ∧
  p.x2 * p.x4 * p.c12 = 0 ∧
  p.x2 * p.x4 * p.c23 = 0 ∧
  p.x1 * p.x3 * p.b12 = 0 ∧
  p.x1 * p.x3 * p.b23 = 0
theorem eqsOneTerm_iff [CommRing K] (p : AccParams K) :
    EqsOneTerm p ↔
      p.a12 * p.c12 * p.d12 = 0 ∧
      p.a12 * p.b12 * p.d12 = 0 ∧
      p.a23 * p.c23 * p.d23 = 0 ∧
      p.a23 * p.b23 * p.d23 = 0 ∧
      p.x2 * p.x4 * p.c12 = 0 ∧
      p.x2 * p.x4 * p.c23 = 0 ∧
      p.x1 * p.x3 * p.b12 = 0 ∧
      p.x1 * p.x3 * p.b23 = 0 := Iff.rfl

/-- The 20 two-term cubic Yang–Baxter equations. -/
def EqsTwoTerm [CommRing K] (p : AccParams K) : Prop :=
  p.a12 * p.d12 * (p.a12 - p.d12) = 0 ∧
  p.a23 * p.d23 * (p.a23 - p.d23) = 0 ∧
  p.x1 * p.x2 * (p.d12 - p.d23) = 0 ∧
  p.x1 * p.x3 * (p.a12 - p.d12) = 0 ∧
  p.x1 * p.x3 * (p.a23 - p.d23) = 0 ∧
  p.x2 * p.x4 * (p.a12 - p.d12) = 0 ∧
  p.x2 * p.x4 * (p.a23 - p.d23) = 0 ∧
  p.x3 * p.x4 * (p.a12 - p.a23) = 0 ∧
  p.x1 * p.x3 * p.c12 - p.a12 * p.b12 * p.d12 = 0 ∧
  p.x1 * p.x3 * p.d23 + p.a13 * p.b13 * p.d13 = 0 ∧
  p.x1 * p.x3 * p.a12 + p.a13 * p.b13 * p.d13 = 0 ∧
  p.x1 * p.x3 * p.c23 - p.a23 * p.b23 * p.d23 = 0 ∧
  p.x1 * p.x3 * p.d12 + p.a13 * p.b13 * p.d13 = 0 ∧
  p.x1 * p.x3 * p.a23 + p.a13 * p.b13 * p.d13 = 0 ∧
  p.x2 * p.x4 * p.d12 + p.a13 * p.c13 * p.d13 = 0 ∧
  p.x2 * p.x4 * p.a12 + p.a13 * p.c13 * p.d13 = 0 ∧
  p.x2 * p.x4 * p.b12 - p.a12 * p.c12 * p.d12 = 0 ∧
  p.x2 * p.x4 * p.d23 + p.a13 * p.c13 * p.d13 = 0 ∧
  p.x2 * p.x4 * p.a23 + p.a13 * p.c13 * p.d13 = 0 ∧
  p.x2 * p.x4 * p.b23 - p.a23 * p.c23 * p.d23 = 0
theorem eqsTwoTerm_iff [CommRing K] (p : AccParams K) :
    EqsTwoTerm p ↔
      p.a12 * p.d12 * (p.a12 - p.d12) = 0 ∧
      p.a23 * p.d23 * (p.a23 - p.d23) = 0 ∧
      p.x1 * p.x2 * (p.d12 - p.d23) = 0 ∧
      p.x1 * p.x3 * (p.a12 - p.d12) = 0 ∧
      p.x1 * p.x3 * (p.a23 - p.d23) = 0 ∧
      p.x2 * p.x4 * (p.a12 - p.d12) = 0 ∧
      p.x2 * p.x4 * (p.a23 - p.d23) = 0 ∧
      p.x3 * p.x4 * (p.a12 - p.a23) = 0 ∧
      p.x1 * p.x3 * p.c12 - p.a12 * p.b12 * p.d12 = 0 ∧
      p.x1 * p.x3 * p.d23 + p.a13 * p.b13 * p.d13 = 0 ∧
      p.x1 * p.x3 * p.a12 + p.a13 * p.b13 * p.d13 = 0 ∧
      p.x1 * p.x3 * p.c23 - p.a23 * p.b23 * p.d23 = 0 ∧
      p.x1 * p.x3 * p.d12 + p.a13 * p.b13 * p.d13 = 0 ∧
      p.x1 * p.x3 * p.a23 + p.a13 * p.b13 * p.d13 = 0 ∧
      p.x2 * p.x4 * p.d12 + p.a13 * p.c13 * p.d13 = 0 ∧
      p.x2 * p.x4 * p.a12 + p.a13 * p.c13 * p.d13 = 0 ∧
      p.x2 * p.x4 * p.b12 - p.a12 * p.c12 * p.d12 = 0 ∧
      p.x2 * p.x4 * p.d23 + p.a13 * p.c13 * p.d13 = 0 ∧
      p.x2 * p.x4 * p.a23 + p.a13 * p.c13 * p.d13 = 0 ∧
      p.x2 * p.x4 * p.b23 - p.a23 * p.c23 * p.d23 = 0 := Iff.rfl

/-- The 20 three-term cubic Yang–Baxter equations. -/
def EqsThreeTerm [CommRing K] (p : AccParams K) : Prop :=
  p.a12 * (p.a1 ^ 2 - p.a1 * p.a12 - p.c12 * p.b12) = 0 ∧
  p.a23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.a23) = 0 ∧
  p.d12 * (p.a1 ^ 2 - p.a1 * p.d12 - p.c12 * p.b12) = 0 ∧
  p.d23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.d23) = 0 ∧
  p.x1 * (p.a1 * p.b12 - p.c12 * p.b13 - p.a12 * p.b12) = 0 ∧
  p.x1 * (p.a1 * p.b13 - p.d12 * p.b13 - p.b12 ^ 2) = 0 ∧
  p.x1 * (p.c23 * p.b13 - p.a3 * p.b23 + p.a23 * p.b23) = 0 ∧
  p.x1 * (p.a3 * p.b13 - p.d23 * p.b13 - p.b23 ^ 2) = 0 ∧
  p.x2 * (p.a1 * p.c12 - p.c12 * p.a12 - p.c13 * p.b12) = 0 ∧
  p.x2 * (p.a1 * p.c13 - p.c12 ^ 2 - p.c13 * p.d12) = 0 ∧
  p.x2 * (p.c13 * p.a3 - p.c13 * p.d23 - p.c23 ^ 2) = 0 ∧
  p.x2 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.a23) = 0 ∧
  p.x3 * (p.a1 * p.b12 - p.c12 * p.b13 - p.d12 * p.b12) = 0 ∧
  p.x3 * (p.a1 * p.b13 - p.a12 * p.b13 - p.b12 ^ 2) = 0 ∧
  p.x3 * (p.c23 * p.b13 - p.a3 * p.b23 + p.d23 * p.b23) = 0 ∧
  p.x3 * (p.a3 * p.b13 - p.a23 * p.b13 - p.b23 ^ 2) = 0 ∧
  p.x4 * (p.a1 * p.c12 - p.c12 * p.d12 - p.c13 * p.b12) = 0 ∧
  p.x4 * (p.a1 * p.c13 - p.c12 ^ 2 - p.c13 * p.a12) = 0 ∧
  p.x4 * (p.c13 * p.a3 - p.c13 * p.a23 - p.c23 ^ 2) = 0 ∧
  p.x4 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.d23) = 0
theorem eqsThreeTerm_iff [CommRing K] (p : AccParams K) :
    EqsThreeTerm p ↔
      p.a12 * (p.a1 ^ 2 - p.a1 * p.a12 - p.c12 * p.b12) = 0 ∧
      p.a23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.a23) = 0 ∧
      p.d12 * (p.a1 ^ 2 - p.a1 * p.d12 - p.c12 * p.b12) = 0 ∧
      p.d23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.d23) = 0 ∧
      p.x1 * (p.a1 * p.b12 - p.c12 * p.b13 - p.a12 * p.b12) = 0 ∧
      p.x1 * (p.a1 * p.b13 - p.d12 * p.b13 - p.b12 ^ 2) = 0 ∧
      p.x1 * (p.c23 * p.b13 - p.a3 * p.b23 + p.a23 * p.b23) = 0 ∧
      p.x1 * (p.a3 * p.b13 - p.d23 * p.b13 - p.b23 ^ 2) = 0 ∧
      p.x2 * (p.a1 * p.c12 - p.c12 * p.a12 - p.c13 * p.b12) = 0 ∧
      p.x2 * (p.a1 * p.c13 - p.c12 ^ 2 - p.c13 * p.d12) = 0 ∧
      p.x2 * (p.c13 * p.a3 - p.c13 * p.d23 - p.c23 ^ 2) = 0 ∧
      p.x2 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.a23) = 0 ∧
      p.x3 * (p.a1 * p.b12 - p.c12 * p.b13 - p.d12 * p.b12) = 0 ∧
      p.x3 * (p.a1 * p.b13 - p.a12 * p.b13 - p.b12 ^ 2) = 0 ∧
      p.x3 * (p.c23 * p.b13 - p.a3 * p.b23 + p.d23 * p.b23) = 0 ∧
      p.x3 * (p.a3 * p.b13 - p.a23 * p.b13 - p.b23 ^ 2) = 0 ∧
      p.x4 * (p.a1 * p.c12 - p.c12 * p.d12 - p.c13 * p.b12) = 0 ∧
      p.x4 * (p.a1 * p.c13 - p.c12 ^ 2 - p.c13 * p.a12) = 0 ∧
      p.x4 * (p.c13 * p.a3 - p.c13 * p.a23 - p.c23 ^ 2) = 0 ∧
      p.x4 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.d23) = 0 := Iff.rfl

/-- The 37 four-term cubic Yang–Baxter equations. -/
def EqsFourTerm [CommRing K] (p : AccParams K) : Prop :=
  p.x3 * p.x4 * (p.a12 - p.a23) + p.x1 * p.x2 * (-p.d12 + p.d23) = 0 ∧
  p.x3 * p.x4 * p.a23 - p.x2 * p.x1 * p.d23 + p.d13 * p.a13 * (p.d13 - p.a13) = 0 ∧
  p.x3 * p.x4 * p.a12 - p.x2 * p.x1 * p.d12 + p.d13 * p.a13 * (p.d13 - p.a13) = 0 ∧
  p.x1 * p.x2 * p.a12 + p.a13 * (-p.a1 ^ 2 + p.a1 * p.a13 + p.c13 * p.b13) = 0 ∧
  p.x1 * p.x2 * p.a23 + p.a13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.a13) = 0 ∧
  p.x1 * p.x2 * p.b12 + p.b23 * (-p.d23 * p.a13 + p.a12 * p.a13 - p.a12 * p.a23) = 0 ∧
  p.x1 * p.x2 * p.b23 + p.b12 * (-p.d12 * p.a13 - p.a12 * p.a23 + p.a13 * p.a23) = 0 ∧
  p.x1 * p.x2 * p.c12 + p.c23 * (-p.d23 * p.a13 + p.a12 * p.a13 - p.a12 * p.a23) = 0 ∧
  p.x1 * p.x2 * p.c23 + p.c12 * (-p.d12 * p.a13 - p.a12 * p.a23 + p.a13 * p.a23) = 0 ∧
  p.x1 * p.x3 * p.a2 + p.b13 * (p.d13 * p.a12 - p.d23 * p.a12 + p.d23 * p.a13) = 0 ∧
  p.x1 * p.x3 * p.a2 + p.b13 * (p.d12 * p.a13 - p.d12 * p.a23 + p.d13 * p.a23) = 0 ∧
  p.x2 * p.x4 * p.a2 + p.c13 * (p.d12 * p.a13 - p.d12 * p.a23 + p.d13 * p.a23) = 0 ∧
  p.x2 * p.x4 * p.a2 + p.c13 * (p.d13 * p.a12 - p.d23 * p.a12 + p.d23 * p.a13) = 0 ∧
  p.x3 * p.x4 * p.b12 + p.b23 * (p.d12 * p.d13 - p.d12 * p.d23 - p.d13 * p.a23) = 0 ∧
  p.x3 * p.x4 * p.b23 + p.b12 * (-p.d12 * p.d23 + p.d13 * p.d23 - p.d13 * p.a12) = 0 ∧
  p.x3 * p.x4 * p.c12 + p.c23 * (p.d12 * p.d13 - p.d12 * p.d23 - p.d13 * p.a23) = 0 ∧
  p.x3 * p.x4 * p.c23 + p.c12 * (-p.d12 * p.d23 + p.d13 * p.d23 - p.d13 * p.a12) = 0 ∧
  p.x3 * p.x4 * p.d12 + p.d13 * (-p.a1 ^ 2 + p.a1 * p.d13 + p.c13 * p.b13) = 0 ∧
  p.x3 * p.x4 * p.d23 + p.d13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.d13) = 0 ∧
  p.x4 * (p.a1 * p.d12 - p.a1 * p.d13 - p.a2 * p.d12) - p.x1 * p.c13 * p.d13 = 0 ∧
  p.x4 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) + p.x1 * p.c13 * p.d13 = 0 ∧
  p.x4 * p.a13 * p.b13 + p.x1 * (p.a2 * p.a23 + p.a3 * p.a13 - p.a3 * p.a23) = 0 ∧
  p.x4 * p.a13 * p.b13 + p.x1 * (-p.a1 * p.a12 + p.a1 * p.a13 + p.a2 * p.a12) = 0 ∧
  p.x4 * p.b12 * (p.a12 - p.a13) + p.x1 * p.c12 * (-p.d12 + p.d13) = 0 ∧
  p.x4 * p.b23 * (p.a13 - p.a23) + p.x1 * p.c23 * (-p.d13 + p.d23) = 0 ∧
  p.x2 * (p.a1 * p.a12 - p.a1 * p.a13 - p.a2 * p.a12) - p.x3 * p.c13 * p.a13 = 0 ∧
  p.x2 * (p.a2 * p.a23 + p.a3 * p.a13 - p.a3 * p.a23) + p.x3 * p.c13 * p.a13 = 0 ∧
  p.x2 * p.d13 * p.b13 + p.x3 * (-p.a1 * p.d12 + p.a1 * p.d13 + p.a2 * p.d12) = 0 ∧
  p.x2 * p.d13 * p.b13 + p.x3 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) = 0 ∧
  p.x2 * p.b12 * (p.d12 - p.d13) + p.x3 * p.c12 * (-p.a12 + p.a13) = 0 ∧
  p.x2 * p.b23 * (p.d13 - p.d23) + p.x3 * p.c23 * (-p.a13 + p.a23) = 0 ∧
  p.x1 * (p.a2 * p.b12 - p.a2 * p.b23 + p.a12 * p.b23 - p.a23 * p.b12) = 0 ∧
  p.x2 * (p.c12 * p.a2 - p.c12 * p.a23 - p.a2 * p.c23 + p.c23 * p.a12) = 0 ∧
  p.x3 * (p.a2 * p.b12 - p.a2 * p.b23 + p.d12 * p.b23 - p.d23 * p.b12) = 0 ∧
  p.x4 * (p.c12 * p.a2 - p.c12 * p.d23 - p.a2 * p.c23 + p.c23 * p.d12) = 0 ∧
  p.c12 * p.d13 * p.b12 - p.c23 * p.d13 * p.b23 + p.d12 ^ 2 * p.d23 - p.d12 * p.d23 ^ 2 = 0 ∧
  p.c12 * p.a13 * p.b12 - p.c23 * p.a13 * p.b23 + p.a12 ^ 2 * p.a23 - p.a12 * p.a23 ^ 2 = 0
theorem eqsFourTerm_iff [CommRing K] (p : AccParams K) :
    EqsFourTerm p ↔
      p.x3 * p.x4 * (p.a12 - p.a23) + p.x1 * p.x2 * (-p.d12 + p.d23) = 0 ∧
      p.x3 * p.x4 * p.a23 - p.x2 * p.x1 * p.d23 + p.d13 * p.a13 * (p.d13 - p.a13) = 0 ∧
      p.x3 * p.x4 * p.a12 - p.x2 * p.x1 * p.d12 + p.d13 * p.a13 * (p.d13 - p.a13) = 0 ∧
      p.x1 * p.x2 * p.a12 + p.a13 * (-p.a1 ^ 2 + p.a1 * p.a13 + p.c13 * p.b13) = 0 ∧
      p.x1 * p.x2 * p.a23 + p.a13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.a13) = 0 ∧
      p.x1 * p.x2 * p.b12 + p.b23 * (-p.d23 * p.a13 + p.a12 * p.a13 - p.a12 * p.a23) = 0 ∧
      p.x1 * p.x2 * p.b23 + p.b12 * (-p.d12 * p.a13 - p.a12 * p.a23 + p.a13 * p.a23) = 0 ∧
      p.x1 * p.x2 * p.c12 + p.c23 * (-p.d23 * p.a13 + p.a12 * p.a13 - p.a12 * p.a23) = 0 ∧
      p.x1 * p.x2 * p.c23 + p.c12 * (-p.d12 * p.a13 - p.a12 * p.a23 + p.a13 * p.a23) = 0 ∧
      p.x1 * p.x3 * p.a2 + p.b13 * (p.d13 * p.a12 - p.d23 * p.a12 + p.d23 * p.a13) = 0 ∧
      p.x1 * p.x3 * p.a2 + p.b13 * (p.d12 * p.a13 - p.d12 * p.a23 + p.d13 * p.a23) = 0 ∧
      p.x2 * p.x4 * p.a2 + p.c13 * (p.d12 * p.a13 - p.d12 * p.a23 + p.d13 * p.a23) = 0 ∧
      p.x2 * p.x4 * p.a2 + p.c13 * (p.d13 * p.a12 - p.d23 * p.a12 + p.d23 * p.a13) = 0 ∧
      p.x3 * p.x4 * p.b12 + p.b23 * (p.d12 * p.d13 - p.d12 * p.d23 - p.d13 * p.a23) = 0 ∧
      p.x3 * p.x4 * p.b23 + p.b12 * (-p.d12 * p.d23 + p.d13 * p.d23 - p.d13 * p.a12) = 0 ∧
      p.x3 * p.x4 * p.c12 + p.c23 * (p.d12 * p.d13 - p.d12 * p.d23 - p.d13 * p.a23) = 0 ∧
      p.x3 * p.x4 * p.c23 + p.c12 * (-p.d12 * p.d23 + p.d13 * p.d23 - p.d13 * p.a12) = 0 ∧
      p.x3 * p.x4 * p.d12 + p.d13 * (-p.a1 ^ 2 + p.a1 * p.d13 + p.c13 * p.b13) = 0 ∧
      p.x3 * p.x4 * p.d23 + p.d13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.d13) = 0 ∧
      p.x4 * (p.a1 * p.d12 - p.a1 * p.d13 - p.a2 * p.d12) - p.x1 * p.c13 * p.d13 = 0 ∧
      p.x4 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) + p.x1 * p.c13 * p.d13 = 0 ∧
      p.x4 * p.a13 * p.b13 + p.x1 * (p.a2 * p.a23 + p.a3 * p.a13 - p.a3 * p.a23) = 0 ∧
      p.x4 * p.a13 * p.b13 + p.x1 * (-p.a1 * p.a12 + p.a1 * p.a13 + p.a2 * p.a12) = 0 ∧
      p.x4 * p.b12 * (p.a12 - p.a13) + p.x1 * p.c12 * (-p.d12 + p.d13) = 0 ∧
      p.x4 * p.b23 * (p.a13 - p.a23) + p.x1 * p.c23 * (-p.d13 + p.d23) = 0 ∧
      p.x2 * (p.a1 * p.a12 - p.a1 * p.a13 - p.a2 * p.a12) - p.x3 * p.c13 * p.a13 = 0 ∧
      p.x2 * (p.a2 * p.a23 + p.a3 * p.a13 - p.a3 * p.a23) + p.x3 * p.c13 * p.a13 = 0 ∧
      p.x2 * p.d13 * p.b13 + p.x3 * (-p.a1 * p.d12 + p.a1 * p.d13 + p.a2 * p.d12) = 0 ∧
      p.x2 * p.d13 * p.b13 + p.x3 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) = 0 ∧
      p.x2 * p.b12 * (p.d12 - p.d13) + p.x3 * p.c12 * (-p.a12 + p.a13) = 0 ∧
      p.x2 * p.b23 * (p.d13 - p.d23) + p.x3 * p.c23 * (-p.a13 + p.a23) = 0 ∧
      p.x1 * (p.a2 * p.b12 - p.a2 * p.b23 + p.a12 * p.b23 - p.a23 * p.b12) = 0 ∧
      p.x2 * (p.c12 * p.a2 - p.c12 * p.a23 - p.a2 * p.c23 + p.c23 * p.a12) = 0 ∧
      p.x3 * (p.a2 * p.b12 - p.a2 * p.b23 + p.d12 * p.b23 - p.d23 * p.b12) = 0 ∧
      p.x4 * (p.c12 * p.a2 - p.c12 * p.d23 - p.a2 * p.c23 + p.c23 * p.d12) = 0 ∧
      p.c12 * p.d13 * p.b12 - p.c23 * p.d13 * p.b23 + p.d12 ^ 2 * p.d23 - p.d12 * p.d23 ^ 2 = 0 ∧
      p.c12 * p.a13 * p.b12 - p.c23 * p.a13 * p.b23 + p.a12 ^ 2 * p.a23 -
        p.a12 * p.a23 ^ 2 = 0 := Iff.rfl

/-- The 24 five-term cubic Yang–Baxter equations. -/
def EqsFiveTerm [CommRing K] (p : AccParams K) : Prop :=
  p.x1 * p.x2 * p.a1 + p.x3 * p.x4 * p.a13 +
    p.a12 * (-p.a12 * p.a2 - p.b12 * p.c12 + p.a2 ^ 2) = 0 ∧
  p.x1 * p.x2 * p.a3 + p.x3 * p.x4 * p.a13 +
    p.a23 * (-p.a23 * p.a2 - p.b23 * p.c23 + p.a2 ^ 2) = 0 ∧
  p.x1 * p.x2 * p.d13 + p.x3 * p.x4 * p.a3 +
    p.d23 * (-p.b23 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) = 0 ∧
  p.x1 * p.x2 * p.d13 + p.x3 * p.x4 * p.a1 +
    p.d12 * (-p.b12 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) = 0 ∧
  p.x1 * p.x2 * p.a2 - p.c12 * p.a23 * p.b12 + p.c13 * p.a23 * p.b13 - p.d12 ^ 2 * p.a13 +
    p.d12 * p.a13 ^ 2 = 0 ∧
  p.x1 * p.x2 * p.a2 + p.c13 * p.a12 * p.b13 - p.c23 * p.a12 * p.b23 - p.d23 ^ 2 * p.a13 +
    p.d23 * p.a13 ^ 2 = 0 ∧
  p.x3 * p.x4 * p.a2 - p.c12 * p.d23 * p.b12 + p.c13 * p.d23 * p.b13 + p.d13 ^ 2 * p.a12 -
    p.d13 * p.a12 ^ 2 = 0 ∧
  p.x3 * p.x4 * p.a2 + p.c13 * p.d12 * p.b13 - p.c23 * p.d12 * p.b23 + p.d13 ^ 2 * p.a23 -
    p.d13 * p.a23 ^ 2 = 0 ∧
  p.x1 * (p.a13 * p.d13 + p.a2 * p.d12 - p.d12 * p.d13) + p.x4 * (-p.b12 ^ 2 + p.b13 * p.a1) = 0 ∧
  p.x1 * (p.a13 * p.d13 + p.a2 * p.d23 - p.d13 * p.d23) + p.x4 * (p.b13 * p.a3 - p.b23 ^ 2) = 0 ∧
  p.x1 * (p.a1 * p.c13 - p.c12 ^ 2) + p.x4 * (-p.a12 * p.a13 + p.a12 * p.a2 + p.a13 * p.d13) = 0 ∧
  p.x1 * (p.c13 * p.a3 - p.c23 ^ 2) + p.x4 * (-p.a13 * p.a23 + p.a13 * p.d13 + p.a23 * p.a2) = 0 ∧
  p.x1 * (p.a13 * p.d12 - p.b23 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) + p.x4 * p.a23 * p.b13 = 0 ∧
  p.x1 * (p.a13 * p.d23 - p.b12 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) + p.x4 * p.a12 * p.b13 = 0 ∧
  p.x1 * p.c13 * p.d12 + p.x4 * (-p.a23 * p.a2 + p.a23 * p.d13 - p.b23 * p.c12 + p.a2 ^ 2) = 0 ∧
  p.x1 * p.c13 * p.d23 + p.x4 * (-p.a12 * p.a2 + p.a12 * p.d13 - p.b12 * p.c23 + p.a2 ^ 2) = 0 ∧
  p.x2 * (p.a1 * p.b13 - p.b12 ^ 2) + p.x3 * (p.a2 * p.a12 + p.d13 * p.a13 - p.a12 * p.a13) = 0 ∧
  p.x2 * (p.a3 * p.b13 - p.b23 ^ 2) + p.x3 * (p.a2 * p.a23 + p.d13 * p.a13 - p.a13 * p.a23) = 0 ∧
  p.x2 * (p.a2 * p.d12 - p.d12 * p.d13 + p.d13 * p.a13) + p.x3 * (p.a1 * p.c13 - p.c12 ^ 2) = 0 ∧
  p.x2 * (p.a2 * p.d23 - p.d13 * p.d23 + p.d13 * p.a13) + p.x3 * (p.c13 * p.a3 - p.c23 ^ 2) = 0 ∧
  p.x2 * p.d12 * p.b13 + p.x3 * (p.a2 ^ 2 - p.a2 * p.a23 - p.c23 * p.b12 + p.d13 * p.a23) = 0 ∧
  p.x2 * p.d23 * p.b13 + p.x3 * (-p.c12 * p.b23 + p.a2 ^ 2 - p.a2 * p.a12 + p.d13 * p.a12) = 0 ∧
  p.x2 * (p.c12 * p.b23 - p.a2 ^ 2 + p.a2 * p.d23 - p.d23 * p.a13) - p.x3 * p.c13 * p.a12 = 0 ∧
  p.x2 * (p.a2 ^ 2 - p.a2 * p.d12 - p.c23 * p.b12 + p.d12 * p.a13) + p.x3 * p.c13 * p.a23 = 0
theorem eqsFiveTerm_iff [CommRing K] (p : AccParams K) :
    EqsFiveTerm p ↔
      p.x1 * p.x2 * p.a1 + p.x3 * p.x4 * p.a13 +
        p.a12 * (-p.a12 * p.a2 - p.b12 * p.c12 + p.a2 ^ 2) = 0 ∧
      p.x1 * p.x2 * p.a3 + p.x3 * p.x4 * p.a13 +
        p.a23 * (-p.a23 * p.a2 - p.b23 * p.c23 + p.a2 ^ 2) = 0 ∧
      p.x1 * p.x2 * p.d13 + p.x3 * p.x4 * p.a3 +
        p.d23 * (-p.b23 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) = 0 ∧
      p.x1 * p.x2 * p.d13 + p.x3 * p.x4 * p.a1 +
        p.d12 * (-p.b12 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) = 0 ∧
      p.x1 * p.x2 * p.a2 - p.c12 * p.a23 * p.b12 + p.c13 * p.a23 * p.b13 - p.d12 ^ 2 * p.a13 +
        p.d12 * p.a13 ^ 2 = 0 ∧
      p.x1 * p.x2 * p.a2 + p.c13 * p.a12 * p.b13 - p.c23 * p.a12 * p.b23 - p.d23 ^ 2 * p.a13 +
        p.d23 * p.a13 ^ 2 = 0 ∧
      p.x3 * p.x4 * p.a2 - p.c12 * p.d23 * p.b12 + p.c13 * p.d23 * p.b13 + p.d13 ^ 2 * p.a12 -
        p.d13 * p.a12 ^ 2 = 0 ∧
      p.x3 * p.x4 * p.a2 + p.c13 * p.d12 * p.b13 - p.c23 * p.d12 * p.b23 + p.d13 ^ 2 * p.a23 -
        p.d13 * p.a23 ^ 2 = 0 ∧
      p.x1 * (p.a13 * p.d13 + p.a2 * p.d12 - p.d12 * p.d13) +
        p.x4 * (-p.b12 ^ 2 + p.b13 * p.a1) = 0 ∧
      p.x1 * (p.a13 * p.d13 + p.a2 * p.d23 - p.d13 * p.d23) +
        p.x4 * (p.b13 * p.a3 - p.b23 ^ 2) = 0 ∧
      p.x1 * (p.a1 * p.c13 - p.c12 ^ 2) +
        p.x4 * (-p.a12 * p.a13 + p.a12 * p.a2 + p.a13 * p.d13) = 0 ∧
      p.x1 * (p.c13 * p.a3 - p.c23 ^ 2) +
        p.x4 * (-p.a13 * p.a23 + p.a13 * p.d13 + p.a23 * p.a2) = 0 ∧
      p.x1 * (p.a13 * p.d12 - p.b23 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) +
        p.x4 * p.a23 * p.b13 = 0 ∧
      p.x1 * (p.a13 * p.d23 - p.b12 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) +
        p.x4 * p.a12 * p.b13 = 0 ∧
      p.x1 * p.c13 * p.d12 +
        p.x4 * (-p.a23 * p.a2 + p.a23 * p.d13 - p.b23 * p.c12 + p.a2 ^ 2) = 0 ∧
      p.x1 * p.c13 * p.d23 +
        p.x4 * (-p.a12 * p.a2 + p.a12 * p.d13 - p.b12 * p.c23 + p.a2 ^ 2) = 0 ∧
      p.x2 * (p.a1 * p.b13 - p.b12 ^ 2) +
        p.x3 * (p.a2 * p.a12 + p.d13 * p.a13 - p.a12 * p.a13) = 0 ∧
      p.x2 * (p.a3 * p.b13 - p.b23 ^ 2) +
        p.x3 * (p.a2 * p.a23 + p.d13 * p.a13 - p.a13 * p.a23) = 0 ∧
      p.x2 * (p.a2 * p.d12 - p.d12 * p.d13 + p.d13 * p.a13) +
        p.x3 * (p.a1 * p.c13 - p.c12 ^ 2) = 0 ∧
      p.x2 * (p.a2 * p.d23 - p.d13 * p.d23 + p.d13 * p.a13) +
        p.x3 * (p.c13 * p.a3 - p.c23 ^ 2) = 0 ∧
      p.x2 * p.d12 * p.b13 +
        p.x3 * (p.a2 ^ 2 - p.a2 * p.a23 - p.c23 * p.b12 + p.d13 * p.a23) = 0 ∧
      p.x2 * p.d23 * p.b13 +
        p.x3 * (-p.c12 * p.b23 + p.a2 ^ 2 - p.a2 * p.a12 + p.d13 * p.a12) = 0 ∧
      p.x2 * (p.c12 * p.b23 - p.a2 ^ 2 + p.a2 * p.d23 - p.d23 * p.a13) -
        p.x3 * p.c13 * p.a12 = 0 ∧
      p.x2 * (p.a2 ^ 2 - p.a2 * p.d12 - p.c23 * p.b12 + p.d12 * p.a13) +
        p.x3 * p.c13 * p.a23 = 0 := Iff.rfl

/-- Complete system of 109 cubic equations governing `braidAnomaly p.toMatrix = 0`. -/
def Eqs109 [CommRing K] (p : AccParams K) : Prop :=
  EqsOneTerm p ∧ EqsTwoTerm p ∧ EqsThreeTerm p ∧ EqsFourTerm p ∧ EqsFiveTerm p

theorem eqs109_iff [CommRing K] (p : AccParams K) :
    Eqs109 p ↔ EqsOneTerm p ∧ EqsTwoTerm p ∧ EqsThreeTerm p ∧ EqsFourTerm p ∧ EqsFiveTerm p :=
  Iff.rfl

theorem Eqs109.a1 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a12 * p.c12 * p.d12 = 0 := h.1.1
theorem Eqs109.a2 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a12 * p.b12 * p.d12 = 0 := h.1.2.1
theorem Eqs109.a3 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a23 * p.c23 * p.d23 = 0 := h.1.2.2.1
theorem Eqs109.a4 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a23 * p.b23 * p.d23 = 0 := h.1.2.2.2.1
theorem Eqs109.a5 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.c12 = 0 := h.1.2.2.2.2.1
theorem Eqs109.a6 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.c23 = 0 := h.1.2.2.2.2.2.1
theorem Eqs109.a7 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.b12 = 0 := h.1.2.2.2.2.2.2.1
theorem Eqs109.a8 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.b23 = 0 := h.1.2.2.2.2.2.2.2
theorem Eqs109.a9 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a12 * p.d12 * (p.a12 - p.d12) = 0 := h.2.1.1
theorem Eqs109.a10 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a23 * p.d23 * (p.a23 - p.d23) = 0 := h.2.1.2.1
theorem Eqs109.a11 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * (p.d12 - p.d23) = 0 := h.2.1.2.2.1
theorem Eqs109.a12 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * (p.a12 - p.d12) = 0 := h.2.1.2.2.2.1
theorem Eqs109.a13 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * (p.a23 - p.d23) = 0 := h.2.1.2.2.2.2.1
theorem Eqs109.a14 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * (p.a12 - p.d12) = 0 := h.2.1.2.2.2.2.2.1
theorem Eqs109.a15 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * (p.a23 - p.d23) = 0 := h.2.1.2.2.2.2.2.2.1
theorem Eqs109.a16 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * (p.a12 - p.a23) = 0 := h.2.1.2.2.2.2.2.2.2.1
theorem Eqs109.a17 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.c12 - p.a12 * p.b12 * p.d12 = 0 := h.2.1.2.2.2.2.2.2.2.2.1
theorem Eqs109.a18 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.d23 + p.a13 * p.b13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a19 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.a12 + p.a13 * p.b13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a20 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.c23 - p.a23 * p.b23 * p.d23 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a21 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.d12 + p.a13 * p.b13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a22 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.a23 + p.a13 * p.b13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a23 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.d12 + p.a13 * p.c13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a24 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.a12 + p.a13 * p.c13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a25 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.b12 - p.a12 * p.c12 * p.d12 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a26 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.d23 + p.a13 * p.c13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a27 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.a23 + p.a13 * p.c13 * p.d13 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a28 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.b23 - p.a23 * p.c23 * p.d23 = 0 := h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem Eqs109.a29 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a12 * (p.a1 ^ 2 - p.a1 * p.a12 - p.c12 * p.b12) = 0 := h.2.2.1.1
theorem Eqs109.a30 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.a23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.a23) = 0 := h.2.2.1.2.1
theorem Eqs109.a31 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.d12 * (p.a1 ^ 2 - p.a1 * p.d12 - p.c12 * p.b12) = 0 := h.2.2.1.2.2.1
theorem Eqs109.a32 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.d23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.d23) = 0 := h.2.2.1.2.2.2.1
theorem Eqs109.a33 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a1 * p.b12 - p.c12 * p.b13 - p.a12 * p.b12) = 0 := h.2.2.1.2.2.2.2.1
theorem Eqs109.a34 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a1 * p.b13 - p.d12 * p.b13 - p.b12 ^ 2) = 0 := h.2.2.1.2.2.2.2.2.1
theorem Eqs109.a35 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.c23 * p.b13 - p.a3 * p.b23 + p.a23 * p.b23) = 0 := h.2.2.1.2.2.2.2.2.2.1
theorem Eqs109.a36 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a3 * p.b13 - p.d23 * p.b13 - p.b23 ^ 2) = 0 := h.2.2.1.2.2.2.2.2.2.2.1
theorem Eqs109.a37 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a1 * p.c12 - p.c12 * p.a12 - p.c13 * p.b12) = 0 := h.2.2.1.2.2.2.2.2.2.2.2.1
theorem Eqs109.a38 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a1 * p.c13 - p.c12 ^ 2 - p.c13 * p.d12) = 0 := h.2.2.1.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a39 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.c13 * p.a3 - p.c13 * p.d23 - p.c23 ^ 2) = 0 := h.2.2.1.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a40 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.a23) = 0 := h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a41 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * (p.a1 * p.b12 - p.c12 * p.b13 - p.d12 * p.b12) = 0 := h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a42 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * (p.a1 * p.b13 - p.a12 * p.b13 - p.b12 ^ 2) = 0 := h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a43 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * (p.c23 * p.b13 - p.a3 * p.b23 + p.d23 * p.b23) = 0 :=
  h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a44 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * (p.a3 * p.b13 - p.a23 * p.b13 - p.b23 ^ 2) = 0 :=
  h.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a45 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.a1 * p.c12 - p.c12 * p.d12 - p.c13 * p.b12) = 0 := by
  have g := h.2.2.1.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.1
theorem Eqs109.a46 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.a1 * p.c13 - p.c12 ^ 2 - p.c13 * p.a12) = 0 := by
  have g := h.2.2.1.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a47 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.c13 * p.a3 - p.c13 * p.a23 - p.c23 ^ 2) = 0 := by
  have g := h.2.2.1.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a48 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.d23) = 0 := by
  have g := h.2.2.1.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2
theorem Eqs109.a49 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * (p.a12 - p.a23) + p.x1 * p.x2 * (-p.d12 + p.d23) = 0 := h.2.2.2.1.1
theorem Eqs109.a50 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.a23 - p.x2 * p.x1 * p.d23 + p.d13 * p.a13 * (p.d13 - p.a13) = 0 :=
  h.2.2.2.1.2.1
theorem Eqs109.a51 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.a12 - p.x2 * p.x1 * p.d12 + p.d13 * p.a13 * (p.d13 - p.a13) = 0 :=
  h.2.2.2.1.2.2.1
theorem Eqs109.a52 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.a12 + p.a13 * (-p.a1 ^ 2 + p.a1 * p.a13 + p.c13 * p.b13) = 0 :=
  h.2.2.2.1.2.2.2.1
theorem Eqs109.a53 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.a23 + p.a13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.a13) = 0 :=
  h.2.2.2.1.2.2.2.2.1
theorem Eqs109.a54 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.b12 + p.b23 * (-p.d23 * p.a13 + p.a12 * p.a13 - p.a12 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.1
theorem Eqs109.a55 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.b23 + p.b12 * (-p.d12 * p.a13 - p.a12 * p.a23 + p.a13 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.1
theorem Eqs109.a56 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.c12 + p.c23 * (-p.d23 * p.a13 + p.a12 * p.a13 - p.a12 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.1
theorem Eqs109.a57 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.c23 + p.c12 * (-p.d12 * p.a13 - p.a12 * p.a23 + p.a13 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.1
theorem Eqs109.a58 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.a2 + p.b13 * (p.d13 * p.a12 - p.d23 * p.a12 + p.d23 * p.a13) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a59 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x3 * p.a2 + p.b13 * (p.d12 * p.a13 - p.d12 * p.a23 + p.d13 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a60 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.a2 + p.c13 * (p.d12 * p.a13 - p.d12 * p.a23 + p.d13 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a61 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.x4 * p.a2 + p.c13 * (p.d13 * p.a12 - p.d23 * p.a12 + p.d23 * p.a13) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a62 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.b12 + p.b23 * (p.d12 * p.d13 - p.d12 * p.d23 - p.d13 * p.a23) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a63 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.b23 + p.b12 * (-p.d12 * p.d23 + p.d13 * p.d23 - p.d13 * p.a12) = 0 :=
  h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a64 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.c12 + p.c23 * (p.d12 * p.d13 - p.d12 * p.d23 - p.d13 * p.a23) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.1
theorem Eqs109.a65 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.c23 + p.c12 * (-p.d12 * p.d23 + p.d13 * p.d23 - p.d13 * p.a12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.1
theorem Eqs109.a66 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.d12 + p.d13 * (-p.a1 ^ 2 + p.a1 * p.d13 + p.c13 * p.b13) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a67 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.d23 + p.d13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.d13) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a68 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.a1 * p.d12 - p.a1 * p.d13 - p.a2 * p.d12) - p.x1 * p.c13 * p.d13 = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a69 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) + p.x1 * p.c13 * p.d13 = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a70 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * p.a13 * p.b13 + p.x1 * (p.a2 * p.a23 + p.a3 * p.a13 - p.a3 * p.a23) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a71 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * p.a13 * p.b13 + p.x1 * (-p.a1 * p.a12 + p.a1 * p.a13 + p.a2 * p.a12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a72 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * p.b12 * (p.a12 - p.a13) + p.x1 * p.c12 * (-p.d12 + p.d13) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a73 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * p.b23 * (p.a13 - p.a23) + p.x1 * p.c23 * (-p.d13 + p.d23) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a74 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a1 * p.a12 - p.a1 * p.a13 - p.a2 * p.a12) - p.x3 * p.c13 * p.a13 = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a75 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a2 * p.a23 + p.a3 * p.a13 - p.a3 * p.a23) + p.x3 * p.c13 * p.a13 = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a76 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.d13 * p.b13 + p.x3 * (-p.a1 * p.d12 + p.a1 * p.d13 + p.a2 * p.d12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a77 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.d13 * p.b13 + p.x3 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a78 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.b12 * (p.d12 - p.d13) + p.x3 * p.c12 * (-p.a12 + p.a13) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a79 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.b23 * (p.d13 - p.d23) + p.x3 * p.c23 * (-p.a13 + p.a23) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a80 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a2 * p.b12 - p.a2 * p.b23 + p.a12 * p.b23 - p.a23 * p.b12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a81 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.c12 * p.a2 - p.c12 * p.a23 - p.a2 * p.c23 + p.c23 * p.a12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a82 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * (p.a2 * p.b12 - p.a2 * p.b23 + p.d12 * p.b23 - p.d23 * p.b12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a83 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x4 * (p.c12 * p.a2 - p.c12 * p.d23 - p.a2 * p.c23 + p.c23 * p.d12) = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a84 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.c12 * p.d13 * p.b12 - p.c23 * p.d13 * p.b23 + p.d12 ^ 2 * p.d23 -
      p.d12 * p.d23 ^ 2 = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a85 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.c12 * p.a13 * p.b12 - p.c23 * p.a13 * p.b23 + p.a12 ^ 2 * p.a23 -
      p.a12 * p.a23 ^ 2 = 0 := by
  have g := h.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem Eqs109.a86 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.a1 + p.x3 * p.x4 * p.a13 +
      p.a12 * (-p.a12 * p.a2 - p.b12 * p.c12 + p.a2 ^ 2) = 0 :=
  h.2.2.2.2.1
theorem Eqs109.a87 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.a3 + p.x3 * p.x4 * p.a13 +
      p.a23 * (-p.a23 * p.a2 - p.b23 * p.c23 + p.a2 ^ 2) = 0 :=
  h.2.2.2.2.2.1
theorem Eqs109.a88 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.d13 + p.x3 * p.x4 * p.a3 +
      p.d23 * (-p.b23 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) = 0 :=
  h.2.2.2.2.2.2.1
theorem Eqs109.a89 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.d13 + p.x3 * p.x4 * p.a1 +
      p.d12 * (-p.b12 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) = 0 :=
  h.2.2.2.2.2.2.2.1
theorem Eqs109.a90 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.a2 - p.c12 * p.a23 * p.b12 + p.c13 * p.a23 * p.b13 - p.d12 ^ 2 * p.a13 +
      p.d12 * p.a13 ^ 2 = 0 :=
  h.2.2.2.2.2.2.2.2.1
theorem Eqs109.a91 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.x2 * p.a2 + p.c13 * p.a12 * p.b13 - p.c23 * p.a12 * p.b23 - p.d23 ^ 2 * p.a13 +
      p.d23 * p.a13 ^ 2 = 0 :=
  h.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a92 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.a2 - p.c12 * p.d23 * p.b12 + p.c13 * p.d23 * p.b13 + p.d13 ^ 2 * p.a12 -
      p.d13 * p.a12 ^ 2 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a93 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x3 * p.x4 * p.a2 + p.c13 * p.d12 * p.b13 - p.c23 * p.d12 * p.b23 + p.d13 ^ 2 * p.a23 -
      p.d13 * p.a23 ^ 2 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a94 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a13 * p.d13 + p.a2 * p.d12 - p.d12 * p.d13) +
      p.x4 * (-p.b12 ^ 2 + p.b13 * p.a1) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a95 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a13 * p.d13 + p.a2 * p.d23 - p.d13 * p.d23) +
      p.x4 * (p.b13 * p.a3 - p.b23 ^ 2) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a96 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a1 * p.c13 - p.c12 ^ 2) +
      p.x4 * (-p.a12 * p.a13 + p.a12 * p.a2 + p.a13 * p.d13) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a97 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.c13 * p.a3 - p.c23 ^ 2) +
      p.x4 * (-p.a13 * p.a23 + p.a13 * p.d13 + p.a23 * p.a2) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a98 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a13 * p.d12 - p.b23 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) + p.x4 * p.a23 * p.b13 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a99 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * (p.a13 * p.d23 - p.b12 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) + p.x4 * p.a12 * p.b13 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a100 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.c13 * p.d12 +
      p.x4 * (-p.a23 * p.a2 + p.a23 * p.d13 - p.b23 * p.c12 + p.a2 ^ 2) = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a101 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x1 * p.c13 * p.d23 +
      p.x4 * (-p.a12 * p.a2 + p.a12 * p.d13 - p.b12 * p.c23 + p.a2 ^ 2) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.1
theorem Eqs109.a102 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a1 * p.b13 - p.b12 ^ 2) +
      p.x3 * (p.a2 * p.a12 + p.d13 * p.a13 - p.a12 * p.a13) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.1
theorem Eqs109.a103 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a3 * p.b13 - p.b23 ^ 2) +
      p.x3 * (p.a2 * p.a23 + p.d13 * p.a13 - p.a13 * p.a23) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a104 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a2 * p.d12 - p.d12 * p.d13 + p.d13 * p.a13) +
      p.x3 * (p.a1 * p.c13 - p.c12 ^ 2) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a105 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a2 * p.d23 - p.d13 * p.d23 + p.d13 * p.a13) +
      p.x3 * (p.c13 * p.a3 - p.c23 ^ 2) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a106 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.d12 * p.b13 +
      p.x3 * (p.a2 ^ 2 - p.a2 * p.a23 - p.c23 * p.b12 + p.d13 * p.a23) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a107 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * p.d23 * p.b13 +
      p.x3 * (-p.c12 * p.b23 + p.a2 ^ 2 - p.a2 * p.a12 + p.d13 * p.a12) = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a108 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.c12 * p.b23 - p.a2 ^ 2 + p.a2 * p.d23 - p.d23 * p.a13) -
      p.x3 * p.c13 * p.a12 = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.1
theorem Eqs109.a109 [CommRing K] {p : AccParams K} (h : Eqs109 p) :
    p.x2 * (p.a2 ^ 2 - p.a2 * p.d12 - p.c23 * p.b12 + p.d12 * p.a13) +
      p.x3 * p.c13 * p.a23 = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact g.2.2.2.2.2.2.2.2.2.2.2.2

end AppendixEquations

section ForwardDirection
variable {K : Type*}

private lemma eq_zero_pos [Ring K] {p : AccParams K} (h : braidAnomaly p.toMatrix = 0)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) {e : K}
    (he : braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = e) : e = 0 := by
  rw [← he, h]; rfl

private lemma eq_zero_neg [Ring K] {p : AccParams K} (h : braidAnomaly p.toMatrix = 0)
    (i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3) {e : K}
    (he : braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = -e) : e = 0 := by
  have h0 : braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by rw [h]; rfl
  rw [h0] at he; exact neg_eq_zero.mp he.symm

/-- Derive the one-term equations `EqsOneTerm p` from `braidAnomaly p.toMatrix = 0`. -/
theorem eqsOneTerm_of_braidAnomaly [CommRing K] {p : AccParams K}
    (h : braidAnomaly p.toMatrix = 0) : EqsOneTerm p := by
  refine ⟨eq_zero_neg h 0 1 0 0 0 1 ?_,eq_zero_neg h 0 0 1 0 1 0 ?_,eq_zero_pos h 2 1 2 1 2 2 ?_,
    eq_zero_pos h 1 2 2 2 1 2 ?_,eq_zero_pos h 2 0 1 0 1 2 ?_,eq_zero_neg h 1 2 0 0 1 2 ?_,
    eq_zero_pos h 0 1 2 2 0 1 ?_,eq_zero_neg h 0 1 2 1 2 0 ?_⟩ <;>
  · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]
    simp only [AccParams.toMatrix_apply]
    ring

/-- Derive the two-term equations `EqsTwoTerm p` from `braidAnomaly p.toMatrix = 0`. -/
theorem eqsTwoTerm_of_braidAnomaly [CommRing K] {p : AccParams K}
    (h : braidAnomaly p.toMatrix = 0) : EqsTwoTerm p := by
  refine ⟨eq_zero_pos h 0 1 0 0 1 0 ?_,eq_zero_pos h 1 2 1 1 2 1 ?_,eq_zero_pos h 0 2 1 1 0 2 ?_,
    eq_zero_pos h 0 1 1 1 1 0 ?_,eq_zero_pos h 0 2 1 1 2 0 ?_,eq_zero_pos h 1 1 0 0 1 1 ?_,
    eq_zero_pos h 1 2 0 0 2 1 ?_,eq_zero_neg h 1 2 0 2 0 1 ?_,eq_zero_neg h 0 1 1 1 0 1 ?_,
    eq_zero_neg h 2 0 2 2 2 0 ?_,eq_zero_neg h 0 0 2 0 2 0 ?_,eq_zero_pos h 1 1 2 1 2 1 ?_,
    eq_zero_pos h 0 2 0 2 0 0 ?_,eq_zero_pos h 0 2 2 2 0 2 ?_,eq_zero_pos h 2 0 0 0 2 0 ?_,
    eq_zero_neg h 0 2 0 0 0 2 ?_,eq_zero_neg h 1 0 1 0 1 1 ?_,eq_zero_neg h 2 2 0 2 0 2 ?_,
    eq_zero_pos h 2 0 2 0 2 2 ?_,eq_zero_pos h 1 2 1 1 1 2 ?_⟩ <;>
  · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]
    simp only [AccParams.toMatrix_apply]
    ring

/-- Derive the three-term equations `EqsThreeTerm p` from `braidAnomaly p.toMatrix = 0`. -/
theorem eqsThreeTerm_of_braidAnomaly [CommRing K] {p : AccParams K}
    (h : braidAnomaly p.toMatrix = 0) : EqsThreeTerm p := by
  refine ⟨eq_zero_pos h 0 0 1 0 0 1 ?_,eq_zero_pos h 1 2 2 1 2 2 ?_,eq_zero_neg h 1 0 0 1 0 0 ?_,
    eq_zero_neg h 2 2 1 2 2 1 ?_,eq_zero_pos h 0 0 2 1 0 1 ?_,eq_zero_pos h 0 0 2 1 1 0 ?_,
    eq_zero_pos h 0 2 2 1 2 1 ?_,eq_zero_neg h 0 2 2 2 1 1 ?_,eq_zero_pos h 1 0 1 0 0 2 ?_,
    eq_zero_pos h 1 1 0 0 0 2 ?_,eq_zero_neg h 2 1 1 0 2 2 ?_,eq_zero_pos h 1 2 1 0 2 2 ?_,
    eq_zero_neg h 1 0 1 2 0 0 ?_,eq_zero_neg h 0 1 1 2 0 0 ?_,eq_zero_neg h 1 2 1 2 2 0 ?_,
    eq_zero_pos h 1 1 2 2 2 0 ?_,eq_zero_neg h 2 0 0 1 0 1 ?_,eq_zero_neg h 2 0 0 0 1 1 ?_,
    eq_zero_pos h 2 2 0 1 1 2 ?_,eq_zero_neg h 2 2 0 1 2 1 ?_⟩ <;>
  · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]
    simp only [AccParams.toMatrix_apply]
    ring

/-- Derive the four-term equations `EqsFourTerm p` from `braidAnomaly p.toMatrix = 0`. -/
theorem eqsFourTerm_of_braidAnomaly [CommRing K] {p : AccParams K}
    (h : braidAnomaly p.toMatrix = 0) : EqsFourTerm p := by
  refine ⟨eq_zero_pos h 1 1 1 1 1 1 ?_,eq_zero_pos h 2 0 2 2 0 2 ?_,eq_zero_neg h 0 2 0 0 2 0 ?_,
    eq_zero_neg h 0 0 2 0 0 2 ?_,eq_zero_pos h 0 2 2 0 2 2 ?_,eq_zero_pos h 0 1 2 0 2 1 ?_,
    eq_zero_neg h 0 1 2 1 0 2 ?_,eq_zero_pos h 0 2 1 0 1 2 ?_,eq_zero_neg h 1 0 2 0 1 2 ?_,
    eq_zero_pos h 0 2 1 2 0 1 ?_,eq_zero_neg h 1 0 2 1 2 0 ?_,eq_zero_neg h 1 2 0 1 0 2 ?_,
    eq_zero_pos h 2 0 1 0 2 1 ?_,eq_zero_neg h 1 2 0 2 1 0 ?_,eq_zero_pos h 2 0 1 2 1 0 ?_,
    eq_zero_neg h 2 1 0 1 2 0 ?_,eq_zero_pos h 2 1 0 2 0 1 ?_,eq_zero_pos h 2 0 0 2 0 0 ?_,
    eq_zero_neg h 2 2 0 2 2 0 ?_,eq_zero_neg h 2 0 0 1 1 0 ?_,eq_zero_neg h 2 2 0 2 1 1 ?_,
    eq_zero_pos h 0 2 2 1 1 2 ?_,eq_zero_neg h 0 0 2 0 1 1 ?_,eq_zero_neg h 0 2 0 1 0 1 ?_,
    eq_zero_neg h 2 0 2 1 2 1 ?_,eq_zero_pos h 0 1 1 0 0 2 ?_,eq_zero_pos h 1 1 2 0 2 2 ?_,
    eq_zero_pos h 1 1 0 2 0 0 ?_,eq_zero_neg h 2 1 1 2 2 0 ?_,eq_zero_pos h 1 0 1 0 2 0 ?_,
    eq_zero_pos h 1 2 1 2 0 2 ?_,eq_zero_pos h 0 1 2 1 1 1 ?_,eq_zero_pos h 1 1 1 0 1 2 ?_,
    eq_zero_neg h 1 1 1 2 1 0 ?_,eq_zero_neg h 2 1 0 1 1 1 ?_,eq_zero_neg h 2 1 0 2 1 0 ?_,
    eq_zero_pos h 0 1 2 0 1 2 ?_⟩ <;>
  · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]
    simp only [AccParams.toMatrix_apply]
    ring

/-- Derive the five-term equations `EqsFiveTerm p` from `braidAnomaly p.toMatrix = 0`. -/
theorem eqsFiveTerm_of_braidAnomaly [CommRing K] {p : AccParams K}
    (h : braidAnomaly p.toMatrix = 0) : EqsFiveTerm p := by
  refine ⟨eq_zero_neg h 0 1 1 0 1 1 ?_,eq_zero_pos h 1 1 2 1 1 2 ?_,eq_zero_neg h 2 1 1 2 1 1 ?_,
    eq_zero_pos h 1 1 0 1 1 0 ?_,eq_zero_neg h 1 0 2 1 0 2 ?_,eq_zero_pos h 0 2 1 0 2 1 ?_,
    eq_zero_pos h 2 0 1 2 0 1 ?_,eq_zero_neg h 1 2 0 1 2 0 ?_,eq_zero_pos h 0 2 0 1 1 0 ?_,
    eq_zero_neg h 2 0 2 2 1 1 ?_,eq_zero_neg h 0 2 0 0 1 1 ?_,eq_zero_pos h 2 0 2 1 1 2 ?_,
    eq_zero_neg h 1 0 2 1 1 1 ?_,eq_zero_pos h 0 2 1 1 1 1 ?_,eq_zero_neg h 1 2 0 1 1 1 ?_,
    eq_zero_pos h 2 0 1 1 1 1 ?_,eq_zero_neg h 0 1 1 0 2 0 ?_,eq_zero_pos h 1 1 2 2 0 2 ?_,
    eq_zero_pos h 1 1 0 0 2 0 ?_,eq_zero_neg h 2 1 1 2 0 2 ?_,eq_zero_neg h 1 1 1 1 2 0 ?_,
    eq_zero_pos h 1 1 1 2 0 1 ?_,eq_zero_neg h 1 1 1 0 2 1 ?_,eq_zero_neg h 1 1 1 1 0 2 ?_⟩ <;>
  · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]
    simp only [AccParams.toMatrix_apply]
    ring

end ForwardDirection

section BackwardDirection
variable {K : Type*}

private lemma eq_zero_of_eq [Ring K] {x y : K} (hy : y = 0) (h : x = y) : x = 0 := h.trans hy

private lemma eq_zero_of_neg_eq [Ring K] {x y : K} (hy : y = 0) (h : x = -y) : x = 0 := by
  rw [h, hy, neg_zero]

private lemma triple_charge1 (i₁ i₂ i₃ : Fin 3) (h : (i₁ : ℕ) + i₂ + i₃ = 1) :
    (i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 1) ∨ (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 0) ∨ (i₁ = 1 ∧ i₂ = 0 ∧ i₃ = 0) := by
  rcases fin3_cases i₁ with rfl | rfl | rfl <;> rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    rcases fin3_cases i₃ with rfl | rfl | rfl <;> simp at h ⊢

private lemma triple_charge2 (i₁ i₂ i₃ : Fin 3) (h : (i₁ : ℕ) + i₂ + i₃ = 2) :
    (i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 2) ∨ (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 1) ∨ (i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 0) ∨
      (i₁ = 1 ∧ i₂ = 0 ∧ i₃ = 1) ∨ (i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 0) ∨ (i₁ = 2 ∧ i₂ = 0 ∧ i₃ = 0) := by
  rcases fin3_cases i₁ with rfl | rfl | rfl <;> rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    rcases fin3_cases i₃ with rfl | rfl | rfl <;> simp at h ⊢

private lemma triple_charge3 (i₁ i₂ i₃ : Fin 3) (h : (i₁ : ℕ) + i₂ + i₃ = 3) :
    (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 2) ∨ (i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 1) ∨ (i₁ = 1 ∧ i₂ = 0 ∧ i₃ = 2) ∨
      (i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 1) ∨ (i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 0) ∨ (i₁ = 2 ∧ i₂ = 0 ∧ i₃ = 1) ∨
      (i₁ = 2 ∧ i₂ = 1 ∧ i₃ = 0) := by
  rcases fin3_cases i₁ with rfl | rfl | rfl <;> rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    rcases fin3_cases i₃ with rfl | rfl | rfl <;> simp at h ⊢

private lemma triple_charge4 (i₁ i₂ i₃ : Fin 3) (h : (i₁ : ℕ) + i₂ + i₃ = 4) :
    (i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 2) ∨ (i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 2) ∨ (i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 1) ∨
      (i₁ = 2 ∧ i₂ = 0 ∧ i₃ = 2) ∨ (i₁ = 2 ∧ i₂ = 1 ∧ i₃ = 1) ∨ (i₁ = 2 ∧ i₂ = 2 ∧ i₃ = 0) := by
  rcases fin3_cases i₁ with rfl | rfl | rfl <;> rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    rcases fin3_cases i₃ with rfl | rfl | rfl <;> simp at h ⊢

private lemma triple_charge5 (i₁ i₂ i₃ : Fin 3) (h : (i₁ : ℕ) + i₂ + i₃ = 5) :
    (i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 2) ∨ (i₁ = 2 ∧ i₂ = 1 ∧ i₃ = 2) ∨ (i₁ = 2 ∧ i₂ = 2 ∧ i₃ = 1) := by
  rcases fin3_cases i₁ with rfl | rfl | rfl <;> rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    rcases fin3_cases i₃ with rfl | rfl | rfl <;> simp at h ⊢

private lemma charge0_zero [CommRing K] {p : AccParams K}
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 0) (hj : (j₁ : ℕ) + j₂ + j₃ = 0) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  have hi1 : i₁ = 0 := by omega
  have hi2 : i₂ = 0 := by omega
  have hi3 : i₃ = 0 := by omega
  have hj1 : j₁ = 0 := by omega
  have hj2 : j₂ = 0 := by omega
  have hj3 : j₃ = 0 := by omega
  subst hi1 hi2 hi3 hj1 hj2 hj3
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  ring

private lemma charge1_b0_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 1)
    (hi : (i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 1) ∨ (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 0) ∨ (i₁ = 1 ∧ i₂ = 0 ∧ i₃ = 0)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge1 j₁ j₂ j₃ hj) with ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a29 (by ring) }; { exact eq_zero_of_neg_eq h.a2 (by ring) }; { ring }
  { exact eq_zero_of_neg_eq h.a1 (by ring) }; { exact eq_zero_of_eq h.a9 (by ring) }
  { exact eq_zero_of_eq h.a2 (by ring) }; { ring }; { exact eq_zero_of_eq h.a1 (by ring) }
  { exact eq_zero_of_neg_eq h.a31 (by ring) }

private lemma charge1_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 1) (hj : (j₁ : ℕ) + j₂ + j₃ = 1) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases triple_charge1 i₁ i₂ i₃ hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  { exact charge1_b0_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge1_b0_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge1_b0_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }

private lemma charge2_b0_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 2)
    (hi : (i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 2) ∨ (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 1) ∨ (i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 0)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge2 j₁ j₂ j₃ hj) with ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_neg_eq h.a52 (by ring) }; { exact eq_zero_of_neg_eq h.a71 (by ring) }
  { exact eq_zero_of_neg_eq h.a19 (by ring) }; { exact eq_zero_of_eq h.a33 (by ring) }
  { exact eq_zero_of_eq h.a34 (by ring) }; { ring }; { exact eq_zero_of_eq h.a74 (by ring) }
  { exact eq_zero_of_neg_eq h.a86 (by ring) }; { exact eq_zero_of_neg_eq h.a102 (by ring) }
  { exact eq_zero_of_neg_eq h.a17 (by ring) }; { exact eq_zero_of_eq h.a12 (by ring) }
  { exact eq_zero_of_neg_eq h.a42 (by ring) }; { exact eq_zero_of_neg_eq h.a24 (by ring) }
  { exact eq_zero_of_neg_eq h.a96 (by ring) }; { exact eq_zero_of_neg_eq h.a51 (by ring) }
  { exact eq_zero_of_neg_eq h.a72 (by ring) }; { exact eq_zero_of_eq h.a94 (by ring) }
  { exact eq_zero_of_eq h.a21 (by ring) }

private lemma charge2_b1_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 2)
    (hi : (i₁ = 1 ∧ i₂ = 0 ∧ i₃ = 1) ∨ (i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 0) ∨ (i₁ = 2 ∧ i₂ = 0 ∧ i₃ = 0)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  obtain ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := And.intro hi (triple_charge2 j₁ j₂ j₃ hj)
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a37 (by ring) }; { exact eq_zero_of_neg_eq h.a25 (by ring) }
  { exact eq_zero_of_eq h.a78 (by ring) }; { exact eq_zero_of_neg_eq h.a9 (by ring) }
  { exact eq_zero_of_eq h.a17 (by ring) }; { exact eq_zero_of_neg_eq h.a41 (by ring) }
  { exact eq_zero_of_eq h.a38 (by ring) }; { exact eq_zero_of_eq h.a14 (by ring) }
  { exact eq_zero_of_eq h.a104 (by ring) }; { exact eq_zero_of_eq h.a25 (by ring) }
  { exact eq_zero_of_eq h.a89 (by ring) }; { exact eq_zero_of_eq h.a76 (by ring) }; { ring }
  { exact eq_zero_of_neg_eq h.a46 (by ring) }; { exact eq_zero_of_eq h.a23 (by ring) }
  { exact eq_zero_of_neg_eq h.a45 (by ring) }; { exact eq_zero_of_neg_eq h.a68 (by ring) }
  { exact eq_zero_of_eq h.a66 (by ring) }

private lemma charge2_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 2) (hj : (j₁ : ℕ) + j₂ + j₃ = 2) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases triple_charge2 i₁ i₂ i₃ hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  { exact charge2_b0_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge2_b0_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge2_b0_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }
  { exact charge2_b1_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge2_b1_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge2_b1_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }

private lemma charge3_b0_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 3)
    (hi : (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 2) ∨ (i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 1) ∨ (i₁ = 1 ∧ i₂ = 0 ∧ i₃ = 2)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge3 j₁ j₂ j₃ hj) with ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a85 (by ring) }; { exact eq_zero_of_eq h.a54 (by ring) }
  { exact eq_zero_of_neg_eq h.a55 (by ring) }; { exact eq_zero_of_eq h.a80 (by ring) }
  { exact eq_zero_of_neg_eq h.a8 (by ring) }; { exact eq_zero_of_eq h.a7 (by ring) }; { ring }
  { exact eq_zero_of_eq h.a56 (by ring) }; { exact eq_zero_of_eq h.a91 (by ring) }
  { exact eq_zero_of_eq h.a11 (by ring) }; { exact eq_zero_of_eq h.a99 (by ring) }
  { exact eq_zero_of_eq h.a13 (by ring) }; { exact eq_zero_of_eq h.a58 (by ring) }
  { exact eq_zero_of_eq h.a8 (by ring) }; { exact eq_zero_of_neg_eq h.a57 (by ring) }
  { exact eq_zero_of_eq h.a11 (by ring) }; { exact eq_zero_of_neg_eq h.a90 (by ring) }
  { exact eq_zero_of_neg_eq h.a98 (by ring) }; { exact eq_zero_of_neg_eq h.a59 (by ring) }
  { exact eq_zero_of_neg_eq h.a12 (by ring) }; { exact eq_zero_of_neg_eq h.a7 (by ring) }

private lemma charge3_b1_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 3)
    (hi : (i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 1) ∨ (i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 0) ∨ (i₁ = 2 ∧ i₂ = 0 ∧ i₃ = 1)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge3 j₁ j₂ j₃ hj) with ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a81 (by ring) }; { exact eq_zero_of_neg_eq h.a108 (by ring) }
  { exact eq_zero_of_neg_eq h.a109 (by ring) }; { exact eq_zero_of_eq h.a49 (by ring) }
  { exact eq_zero_of_neg_eq h.a106 (by ring) }; { exact eq_zero_of_eq h.a107 (by ring) }
  { exact eq_zero_of_neg_eq h.a82 (by ring) }; { exact eq_zero_of_neg_eq h.a6 (by ring) }
  { exact eq_zero_of_eq h.a15 (by ring) }; { exact eq_zero_of_neg_eq h.a60 (by ring) }
  { exact eq_zero_of_neg_eq h.a100 (by ring) }; { exact eq_zero_of_neg_eq h.a93 (by ring) }
  { exact eq_zero_of_neg_eq h.a16 (by ring) }; { exact eq_zero_of_neg_eq h.a62 (by ring) }
  { exact eq_zero_of_eq h.a5 (by ring) }; { exact eq_zero_of_eq h.a61 (by ring) }
  { exact eq_zero_of_neg_eq h.a14 (by ring) }; { exact eq_zero_of_eq h.a101 (by ring) }
  { exact eq_zero_of_neg_eq h.a16 (by ring) }; { exact eq_zero_of_eq h.a92 (by ring) }
  { exact eq_zero_of_eq h.a63 (by ring) }

private lemma charge3_b2_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 3)
    (hi : (i₁ = 2 ∧ i₂ = 1 ∧ i₃ = 0)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge3 j₁ j₂ j₃ hj) with
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { ring }; { exact eq_zero_of_eq h.a6 (by ring) }; { exact eq_zero_of_neg_eq h.a5 (by ring) }
  { exact eq_zero_of_neg_eq h.a83 (by ring) }; { exact eq_zero_of_neg_eq h.a64 (by ring) }
  { exact eq_zero_of_eq h.a65 (by ring) }; { exact eq_zero_of_neg_eq h.a84 (by ring) }

private lemma charge3_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 3) (hj : (j₁ : ℕ) + j₂ + j₃ = 3) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases triple_charge3 i₁ i₂ i₃ hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  { exact charge3_b0_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge3_b0_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge3_b0_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }
  { exact charge3_b1_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge3_b1_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge3_b1_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }
  { exact charge3_b2_zero h hj (⟨rfl, rfl, rfl⟩) }

private lemma charge4_b0_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 4)
    (hi : (i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 2) ∨ (i₁ = 1 ∧ i₂ = 1 ∧ i₃ = 2) ∨ (i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 1)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge4 j₁ j₂ j₃ hj) with ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a53 (by ring) }; { exact eq_zero_of_eq h.a70 (by ring) }
  { exact eq_zero_of_eq h.a35 (by ring) }; { exact eq_zero_of_eq h.a22 (by ring) }
  { exact eq_zero_of_neg_eq h.a36 (by ring) }; { ring }; { exact eq_zero_of_eq h.a75 (by ring) }
  { exact eq_zero_of_eq h.a87 (by ring) }; { exact eq_zero_of_eq h.a20 (by ring) }
  { exact eq_zero_of_eq h.a103 (by ring) }; { exact eq_zero_of_neg_eq h.a13 (by ring) }
  { exact eq_zero_of_eq h.a44 (by ring) }; { exact eq_zero_of_eq h.a40 (by ring) }
  { exact eq_zero_of_eq h.a28 (by ring) }; { exact eq_zero_of_eq h.a10 (by ring) }
  { exact eq_zero_of_eq h.a79 (by ring) }; { exact eq_zero_of_neg_eq h.a20 (by ring) }
  { exact eq_zero_of_neg_eq h.a43 (by ring) }

private lemma charge4_b1_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 4)
    (hi : (i₁ = 2 ∧ i₂ = 0 ∧ i₃ = 2) ∨ (i₁ = 2 ∧ i₂ = 1 ∧ i₃ = 1) ∨ (i₁ = 2 ∧ i₂ = 2 ∧ i₃ = 0)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  obtain ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := And.intro hi (triple_charge4 j₁ j₂ j₃ hj)
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a27 (by ring) }; { exact eq_zero_of_eq h.a97 (by ring) }
  { exact eq_zero_of_neg_eq h.a73 (by ring) }; { exact eq_zero_of_eq h.a50 (by ring) }
  { exact eq_zero_of_neg_eq h.a95 (by ring) }; { exact eq_zero_of_neg_eq h.a18 (by ring) }
  { exact eq_zero_of_neg_eq h.a39 (by ring) }; { exact eq_zero_of_neg_eq h.a15 (by ring) }
  { exact eq_zero_of_neg_eq h.a28 (by ring) }; { exact eq_zero_of_neg_eq h.a105 (by ring) }
  { exact eq_zero_of_neg_eq h.a88 (by ring) }; { exact eq_zero_of_neg_eq h.a77 (by ring) };
  { ring }
  { exact eq_zero_of_eq h.a47 (by ring) }; { exact eq_zero_of_neg_eq h.a48 (by ring) }
  { exact eq_zero_of_neg_eq h.a26 (by ring) }; { exact eq_zero_of_neg_eq h.a69 (by ring) }
  { exact eq_zero_of_neg_eq h.a67 (by ring) }

private lemma charge4_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 4) (hj : (j₁ : ℕ) + j₂ + j₃ = 4) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases triple_charge4 i₁ i₂ i₃ hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  { exact charge4_b0_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge4_b0_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge4_b0_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }
  { exact charge4_b1_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge4_b1_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge4_b1_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }

private lemma charge5_b0_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hj : (j₁ : ℕ) + j₂ + j₃ = 5)
    (hi : (i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 2) ∨ (i₁ = 2 ∧ i₂ = 1 ∧ i₃ = 2) ∨ (i₁ = 2 ∧ i₂ = 2 ∧ i₃ = 1)) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases And.intro hi (triple_charge5 j₁ j₂ j₃ hj) with ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  all_goals
    rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
    simp only [sum_toMatrix_fst, sum_toMatrix_snd]; simp only [AccParams.toMatrix_apply]
  { exact eq_zero_of_eq h.a30 (by ring) }; { exact eq_zero_of_eq h.a4 (by ring) }; { ring }
  { exact eq_zero_of_eq h.a3 (by ring) }; { exact eq_zero_of_neg_eq h.a10 (by ring) }
  { exact eq_zero_of_neg_eq h.a4 (by ring) }; { ring }; { exact eq_zero_of_neg_eq h.a3 (by ring) }
  { exact eq_zero_of_neg_eq h.a32 (by ring) }

private lemma charge5_zero [CommRing K] {p : AccParams K} (h : Eqs109 p)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 5) (hj : (j₁ : ℕ) + j₂ + j₃ = 5) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  rcases triple_charge5 i₁ i₂ i₃ hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  { exact charge5_b0_zero h hj (Or.inl ⟨rfl, rfl, rfl⟩) }
  { exact charge5_b0_zero h hj (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) }
  { exact charge5_b0_zero h hj (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) }

private lemma charge6_zero [CommRing K] {p : AccParams K}
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi : (i₁ : ℕ) + i₂ + i₃ = 6) (hj : (j₁ : ℕ) + j₂ + j₃ = 6) :
    braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0 := by
  have hi1 : i₁ = 2 := by omega
  have hi2 : i₂ = 2 := by omega
  have hi3 : i₃ = 2 := by omega
  have hj1 : j₁ = 2 := by omega
  have hj2 : j₂ = 2 := by omega
  have hj3 : j₃ = 2 := by omega
  subst hi1 hi2 hi3 hj1 hj2 hj3
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  ring

/-- Main equivalence: the ACC braid anomaly vanishes if and only if all 109 cubic equations
`Eqs109 p` hold. -/
theorem braidAnomaly_eq_zero_iff_eqs109 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix = 0 ↔ Eqs109 p := by
  constructor
  · intro h
    exact ⟨eqsOneTerm_of_braidAnomaly h, eqsTwoTerm_of_braidAnomaly h,
      eqsThreeTerm_of_braidAnomaly h, eqsFourTerm_of_braidAnomaly h,
      eqsFiveTerm_of_braidAnomaly h⟩
  · intro h
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    change braidAnomaly p.toMatrix (i₁, i₂, i₃) (j₁, j₂, j₃) = 0
    by_cases hne : (i₁ : ℕ) + i₂ + i₃ ≠ j₁ + j₂ + j₃
    · exact braidAnomaly_acc_eq_zero_of_charge_ne p hne
    · push Not at hne
      have hc : (i₁ : ℕ) + i₂ + i₃ = 0 ∨ (i₁ : ℕ) + i₂ + i₃ = 1 ∨
          (i₁ : ℕ) + i₂ + i₃ = 2 ∨ (i₁ : ℕ) + i₂ + i₃ = 3 ∨
          (i₁ : ℕ) + i₂ + i₃ = 4 ∨ (i₁ : ℕ) + i₂ + i₃ = 5 ∨
          (i₁ : ℕ) + i₂ + i₃ = 6 := by omega
      rcases hc with hc | hc | hc | hc | hc | hc | hc
      · exact charge0_zero hc (hne.symm.trans hc)
      · exact charge1_zero h hc (hne.symm.trans hc)
      · exact charge2_zero h hc (hne.symm.trans hc)
      · exact charge3_zero h hc (hne.symm.trans hc)
      · exact charge4_zero h hc (hne.symm.trans hc)
      · exact charge5_zero h hc (hne.symm.trans hc)
      · exact charge6_zero hc (hne.symm.trans hc)

end BackwardDirection

section RowFormulas
variable {K : Type*}

/-- Every entry in row `(0, 0, 0)` of `braidAnomaly p.toMatrix` vanishes identically. -/
theorem braidAnomaly_row000 [CommRing K] (p : AccParams K) (j₁ j₂ j₃ : Fin 3) :
    braidAnomaly p.toMatrix (0, 0, 0) (j₁, j₂, j₃) = 0 := by
  by_cases hc : (0 : ℕ) + 0 + 0 ≠ j₁ + j₂ + j₃
  · exact braidAnomaly_acc_eq_zero_of_charge_ne p hc
  · push Not at hc; exact charge0_zero rfl hc.symm

/-- Explicit `(0, 0, 1), (0, 0, 1)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row001_001 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 1) (0, 0, 1) =
      -p.a12 * p.b12 * p.c12 - p.a1 * p.a12 ^ 2 + p.a1 ^ 2 * p.a12 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- Explicit `(0, 0, 1), (0, 1, 0)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row001_010 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 1) (0, 1, 0) = -p.a12 * p.b12 * p.d12 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- All other entries in row `(0, 0, 1)` of `braidAnomaly p.toMatrix` vanish identically. -/
theorem braidAnomaly_row001_other [CommRing K] (p : AccParams K) {j₁ j₂ j₃ : Fin 3}
    (h1 : (j₁, j₂, j₃) ≠ (0, 0, 1)) (h2 : (j₁, j₂, j₃) ≠ (0, 1, 0)) :
    braidAnomaly p.toMatrix (0, 0, 1) (j₁, j₂, j₃) = 0 := by
  by_cases hc : (0 : ℕ) + 0 + 1 ≠ j₁ + j₂ + j₃
  · exact braidAnomaly_acc_eq_zero_of_charge_ne p hc
  · push Not at hc
    rcases triple_charge1 j₁ j₂ j₃ hc.symm with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
      simp only [sum_toMatrix_fst, sum_toMatrix_snd]
      simp only [AccParams.toMatrix_apply]
      ring

/-- Explicit `(0, 0, 2), (0, 0, 2)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row002_002 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 2) (0, 0, 2) =
      -p.a12 * p.x1 * p.x2 - p.a13 * p.b13 * p.c13 - p.a1 * p.a13 ^ 2 + p.a1 ^ 2 * p.a13 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- Explicit `(0, 0, 2), (0, 1, 1)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row002_011 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 2) (0, 1, 1) =
      -p.a13 * p.b13 * p.x4 + (p.a1 * p.a12 - p.a12 * p.a2 - p.a1 * p.a13) * p.x1 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- Explicit `(0, 0, 2), (0, 2, 0)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row002_020 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 2) (0, 2, 0) =
      -p.a12 * p.x1 * p.x3 - p.a13 * p.b13 * p.d13 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- Explicit `(0, 0, 2), (1, 0, 1)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row002_101 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 2) (1, 0, 1) =
      -p.b13 * p.c12 * p.x1 - p.a12 * p.b12 * p.x1 + p.a1 * p.b12 * p.x1 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- Explicit `(0, 0, 2), (1, 1, 0)` entry of `braidAnomaly p.toMatrix`. -/
theorem braidAnomaly_row002_110 [CommRing K] (p : AccParams K) :
    braidAnomaly p.toMatrix (0, 0, 2) (1, 1, 0) =
      -p.b13 * p.d12 * p.x1 + p.a1 * p.b13 * p.x1 - p.b12 ^ 2 * p.x1 := by
  rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
  simp only [sum_toMatrix_fst, sum_toMatrix_snd]
  simp only [AccParams.toMatrix_apply]
  ring

/-- All other entries in row `(0, 0, 2)` of `braidAnomaly p.toMatrix` vanish identically. -/
theorem braidAnomaly_row002_other [CommRing K] (p : AccParams K) {j₁ j₂ j₃ : Fin 3}
    (h1 : (j₁, j₂, j₃) ≠ (0, 0, 2)) (h2 : (j₁, j₂, j₃) ≠ (0, 1, 1))
    (h3 : (j₁, j₂, j₃) ≠ (0, 2, 0)) (h4 : (j₁, j₂, j₃) ≠ (1, 0, 1))
    (h5 : (j₁, j₂, j₃) ≠ (1, 1, 0)) :
    braidAnomaly p.toMatrix (0, 0, 2) (j₁, j₂, j₃) = 0 := by
  by_cases hc : (0 : ℕ) + 0 + 2 ≠ j₁ + j₂ + j₃
  · exact braidAnomaly_acc_eq_zero_of_charge_ne p hc
  · push Not at hc
    rcases triple_charge2 j₁ j₂ j₃ hc.symm with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact absurd rfl h5
    · rw [braidAnomaly_acc_mul_apply, sum_toMatrix_mul, sum_toMatrix_mul]
      simp only [sum_toMatrix_fst, sum_toMatrix_snd]
      simp only [AccParams.toMatrix_apply]
      ring

end RowFormulas

end Papers.arxiv_2310_03816
