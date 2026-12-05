module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2310_12368.BurnsideCounting
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Idempotent Evolution Algebras: Partition Contributions (`n = 3`)

Partition classification, fixed-matrix counts `b(μ, t)`, and Burnside contributions `B(μ)` for
`μ ∈ {{1, 1, 1}, {1, 2}, {3}}` over finite fields from Section 5 of Yangjiang Wei and Yi Ming Zou,
*Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`, Linear Algebra Appl.,
2023), formalized under standard Lean axioms.

## Main declarations

- **Partitions of `3`**: `part111_ne_part12`, `part111_ne_part3`, `part12_ne_part3`,
  `univ_partition_three`, `sum_partition_three`
- **Partition `μ = {1, 1, 1}`**: `Part111CubeRootTuple`, `Part111RepeatedCubeRootTuple`,
  `Part111SeventhRootTuple`, `fixedMatrixCount_part111_one`,
  `fixedMatrixCount_part111_of_cubeRootTuple`, `fixedMatrixCount_part111_of_seventhRootTuple`,
  `fixedMatrixCount_part111_ne_zero_iff`, `fixedMatrixCount_part111_of_repeatedCubeRootTuple`,
  `partitionContribution_part111`
- **Partition `μ = {1, 2}`**: `fixedMatrixCount_part12_eq_zero_of_not_cond`,
  `fixedMatrixCount_part12_of_cond`, `fixedMatrixCount_part12_ne_zero_iff`,
  `partitionContribution_part12`
- **Partition `μ = {3}`**: `fixedMatrixCount_part3_eq_zero_of_prod_ne_one`,
  `fixedByPart3EquivRowCirculant`, `isUnit_rowCirculant_fin3_iff_char_three`,
  `irreducible_X_sq_add_X_add_one_of_not_dvd`, `isUnit_rowCirculant_fin3_iff_of_not_dvd`,
  `card_isUnit_rowCirculant_fin3`, `fixedMatrixCount_part3_of_prod_eq_one`,
  `partitionContribution_part3`
- **Characteristic helpers and dimension-`3` normalized Burnside sums**: `ringChar_trichotomy`,
  `three_lt_ringChar_iff`, `not_three_dvd_card_sub_one_of_ringChar_eq_three`,
  `sum_partitionContribution_dim_three_char_two`, `sum_partitionContribution_dim_three_char_three`,
  `sum_partitionContribution_dim_three_char_gt_three`, `sum_partitionContribution_dim_three`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 5, Subsection 5.1: `univ_partition_three`,
    `Part111CubeRootTuple`, `Part111RepeatedCubeRootTuple`, `Part111SeventhRootTuple`,
    `fixedMatrixCount_part111_one`, `fixedMatrixCount_part111_of_cubeRootTuple`,
    `fixedMatrixCount_part111_of_seventhRootTuple`, `fixedMatrixCount_part111_ne_zero_iff`,
    `fixedMatrixCount_part111_of_repeatedCubeRootTuple`, `partitionContribution_part111`.
  - Section 5, Subsection 5.2:
    `fixedMatrixCount_part12_eq_zero_of_not_cond`, `fixedMatrixCount_part12_of_cond`,
    `fixedMatrixCount_part12_ne_zero_iff`, `partitionContribution_part12`.
  - Section 5, Subsection 5.3:
    `fixedMatrixCount_part3_eq_zero_of_prod_ne_one`, `fixedByPart3EquivRowCirculant`,
    `isUnit_rowCirculant_fin3_iff_char_three`, `irreducible_X_sq_add_X_add_one_of_not_dvd`,
    `isUnit_rowCirculant_fin3_iff_of_not_dvd`, `card_isUnit_rowCirculant_fin3`,
    `fixedMatrixCount_part3_of_prod_eq_one`, `partitionContribution_part3`.
  - Section 5, Theorem 5.1:
    `sum_partitionContribution_dim_three_char_two`,
    `sum_partitionContribution_dim_three_char_three`,
    `sum_partitionContribution_dim_three_char_gt_three`,
    `sum_partitionContribution_dim_three` (see `DimThreeSummary.lean` for `numIsoClasses 3 F`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix Polynomial

/-! ### 1. Exhaustive classification of partitions of `3` -/

theorem part111_ne_part12 : part111 ≠ part12 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part111_ne_part3 : part111 ≠ part3 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part12_ne_part3 : part12 ≠ part3 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

private lemma sortedParts_three_cases (μ : (3 : ℕ).Partition) :
    sortedParts μ = [1, 1, 1] ∨ sortedParts μ = [1, 2] ∨ sortedParts μ = [3] := by
  have hsum : (sortedParts μ).sum = 3 := sum_sortedParts μ
  have hpos : ∀ m ∈ sortedParts μ, 0 < m := fun m hm ↦ pos_of_mem_sortedParts μ hm
  have hpw : (sortedParts μ).Pairwise (· ≤ ·) := pairwise_le_sortedParts μ
  rcases h : sortedParts μ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · rw [h] at hsum; simp at hsum
  · rw [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (Or.inr (by subst hsum; rfl))
  · have ha := hpos a (by simp [h])
    have hab : a ≤ b := by rw [h, List.pairwise_cons] at hpw; exact hpw.1 b (by simp)
    rw [h] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := ⟨by omega, by omega⟩; exact Or.inr (Or.inl rfl)
  · have := hpos a (by simp [h]); have := hpos b (by simp [h]); have := hpos c (by simp [h])
    rw [h] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := ⟨by omega, by omega, by omega⟩
    exact Or.inl rfl
  · have := hpos a (by simp [h]); have := hpos b (by simp [h])
    have := hpos c (by simp [h]); have := hpos d (by simp [h])
    rw [h] at hsum; simp only [List.sum_cons] at hsum; omega

/-- The integer `3` has exactly three partitions: `{1, 1, 1}`, `{1, 2}`, and `{3}`. -/
theorem univ_partition_three :
    (Finset.univ : Finset (3 : ℕ).Partition) = {part111, part12, part3} := by
  ext μ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases sortedParts_three_cases μ with h | h | h
  · left; ext1; rw [← ofList_sortedParts μ, h, ← sortedParts_part111, ofList_sortedParts]
  · right; left; ext1; rw [← ofList_sortedParts μ, h, ← sortedParts_part12, ofList_sortedParts]
  · right; right; ext1; rw [← ofList_sortedParts μ, h, ← sortedParts_part3, ofList_sortedParts]

theorem sum_partition_three {α : Type*} [AddCommMonoid α] (f : (3 : ℕ).Partition → α) :
    ∑ μ : (3 : ℕ).Partition, f μ = f part111 + f part12 + f part3 := by
  rw [univ_partition_three, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp [part12_ne_part3]
  · simp [part111_ne_part12, part111_ne_part3]

/-! ### 2. Finite-field characteristic, root-of-unity, and matrix helpers -/

private lemma card_gt_one (F : Type u) [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card

private lemma nat_card_units_eq (F : Type u) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_units]

private lemma ringChar_prime_and_dvd_card (F : Type u) [Field F] [Fintype F] :
    (ringChar F).Prime ∧ ringChar F ∣ Fintype.card F := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' F
  rw [ringChar.eq F p, hcard]; exact ⟨hp, dvd_pow_self p n.ne_zero⟩

/-- Exhaustive characteristic trichotomy `ringChar F = 2`, `ringChar F = 3`, or `3 < ringChar F`
for a finite field `F`. -/
theorem ringChar_trichotomy (F : Type u) [Field F] [Finite F] :
    ringChar F = 2 ∨ ringChar F = 3 ∨ 3 < ringChar F := by
  let _ := Fintype.ofFinite F; have := (ringChar_prime_and_dvd_card F).1.two_le; omega

/-- Over a finite field `F`, `3 < ringChar F` holds iff `ringChar F ≠ 2 ∧ ringChar F ≠ 3`. -/
theorem three_lt_ringChar_iff (F : Type u) [Field F] [Finite F] :
    3 < ringChar F ↔ ringChar F ≠ 2 ∧ ringChar F ≠ 3 := by
  let _ := Fintype.ofFinite F; have := (ringChar_prime_and_dvd_card F).1.two_le; omega

/-- Over a finite field `F` of characteristic `3`, `3` does not divide `Fintype.card F - 1`. -/
theorem not_three_dvd_card_sub_one_of_ringChar_eq_three {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F = 3) : ¬ 3 ∣ (Fintype.card F - 1) := by
  obtain ⟨_, hdvd⟩ := ringChar_prime_and_dvd_card F
  rw [hchar] at hdvd; have := card_gt_one F; omega

private lemma three_ne_zero_of_ringChar_ne_three {F : Type u} [Field F] [Finite F]
    (hchar : ringChar F ≠ 3) : (3 : F) ≠ 0 := fun h0 ↦ by
  have hd3 : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by exact_mod_cast h0)
  rcases ringChar_trichotomy F with hc | hc | hc
  · rw [hc] at hd3; omega
  · exact hchar hc
  · have := Nat.le_of_dvd (by decide) hd3; omega

private lemma isPrimitiveRoot_coe_units_iff_orderOf {F : Type u} [Field F] (u : Fˣ) (k : ℕ) :
    IsPrimitiveRoot (u : F) k ↔ orderOf u = k := by
  rw [IsPrimitiveRoot.coe_units_iff]
  refine ⟨fun h ↦ Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr h.pow_eq_one)
    (h.dvd_of_pow_eq_one (orderOf u) (pow_orderOf_eq_one u)), ?_⟩
  rintro rfl; exact ⟨pow_orderOf_eq_one u, fun l hl ↦ orderOf_dvd_iff_pow_eq_one.mpr hl⟩

private lemma nat_card_orderOf_units_prime (F : Type u) [Field F] [Fintype F]
    {r : ℕ} (hr : r.Prime) :
    Nat.card { u : Fˣ // orderOf u = r } = if r ∣ (Fintype.card F - 1) then r - 1 else 0 := by
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units (α := F)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with hdvd
  · rw [← hcard] at hdvd; rw [IsCyclic.card_orderOf_eq_totient hdvd, Nat.totient_prime hr]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu; exact hdvd (hcard ▸ hu ▸ orderOf_dvd_card)

private lemma orderOf_unit_eq_prime_iff {G : Type*} [Group G] {u : G} {r : ℕ} (hr : r.Prime) :
    orderOf u = r ↔ u ^ r = 1 ∧ u ≠ 1 := by
  have : Fact r.Prime := ⟨hr⟩; exact orderOf_eq_prime_iff

private lemma gl_val_det_ne_zero {n : ℕ} {F : Type u} [Field F] (A : GL (Fin n) F) :
    A.val.det ≠ 0 := by
  refine left_ne_zero_of_mul_eq_one (b := A⁻¹.val.det) ?_
  rw [← Matrix.det_mul]; change (A * A⁻¹).val.det = 1; simp

private lemma diagMatrixOfUnits_mul_apply {n : ℕ} {R : Type u} [Semiring R]
    (t : Fin n → Rˣ) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (diagMatrixOfUnits t * M) i j = (t i : R) * M i j := by
  rw [diagMatrixOfUnits_def, Matrix.diagonal_mul]

private lemma mul_diagMatrixOfUnits_apply {n : ℕ} {R : Type u} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (t : Fin n → Rˣ) (i j : Fin n) :
    (M * diagMatrixOfUnits t) i j = M i j * (t j : R) := by
  rw [diagMatrixOfUnits_def, Matrix.mul_diagonal]

private lemma permMatrix_mul_apply {n : ℕ} {R : Type u} [Semiring R]
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (permMatrix n R σ * M) i j = M (σ⁻¹ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · simp [permMatrix_apply]
  · intro k _ hk; have hne : i ≠ σ k := fun h ↦ hk (by rw [h]; simp)
    simp [permMatrix_apply, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma fin3_cases_of_distinct {i a b : Fin 3} (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (m : Fin 3) : m = i ∨ m = a ∨ m = b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases m <;>
    (try exact Or.inl rfl) <;> (try exact Or.inr (Or.inl rfl)) <;>
    (try exact Or.inr (Or.inr rfl)) <;> (try exact (hia rfl).elim) <;>
    (try exact (hib rfl).elim) <;> exact (hab rfl).elim

/-! ### 3. Subsection 5.1: The case `μ = {1, 1, 1}` -/

/-- Torus `3`-tuple configuration with one entry equal to `1` and two distinct primitive cube roots
of unity. -/
def Part111CubeRootTuple {F : Type u} [Field F] (t : Fin 3 → Fˣ) : Prop :=
  ∃ i : Fin 3, t i = 1 ∧ (∀ j : Fin 3, j ≠ i → IsPrimitiveRoot (t j : F) 3) ∧
    ∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → t j ≠ t k

theorem part111CubeRootTuple_def {F : Type u} [Field F] (t : Fin 3 → Fˣ) :
    Part111CubeRootTuple t =
      (∃ i : Fin 3, t i = 1 ∧ (∀ j : Fin 3, j ≠ i → IsPrimitiveRoot (t j : F) 3) ∧
        ∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → t j ≠ t k) := by rfl

/-- Torus `3`-tuple configuration of primitive cube roots of unity with two equal entries and one
distinct entry. -/
def Part111RepeatedCubeRootTuple {F : Type u} [Field F] (t : Fin 3 → Fˣ) : Prop :=
  (∀ j : Fin 3, IsPrimitiveRoot (t j : F) 3) ∧
    ∃ i k : Fin 3, i ≠ k ∧ t i = t k ∧ ∃ m : Fin 3, t m ≠ t i

theorem part111RepeatedCubeRootTuple_def {F : Type u} [Field F] (t : Fin 3 → Fˣ) :
    Part111RepeatedCubeRootTuple t =
      ((∀ j : Fin 3, IsPrimitiveRoot (t j : F) 3) ∧
        ∃ i k : Fin 3, i ≠ k ∧ t i = t k ∧ ∃ m : Fin 3, t m ≠ t i) := by rfl

/-- Torus `3`-tuple configuration of primitive `7`-th roots of unity forming a squaring
`3`-cycle. -/
def Part111SeventhRootTuple {F : Type u} [Field F] (t : Fin 3 → Fˣ) : Prop :=
  (∀ j : Fin 3, IsPrimitiveRoot (t j : F) 7) ∧
    ((t 0 ^ 2 = t 1 ∧ t 1 ^ 2 = t 2 ∧ t 2 ^ 2 = t 0) ∨
      (t 0 ^ 2 = t 2 ∧ t 1 ^ 2 = t 0 ∧ t 2 ^ 2 = t 1))

theorem part111SeventhRootTuple_def {F : Type u} [Field F] (t : Fin 3 → Fˣ) :
    Part111SeventhRootTuple t =
      ((∀ j : Fin 3, IsPrimitiveRoot (t j : F) 7) ∧
        ((t 0 ^ 2 = t 1 ∧ t 1 ^ 2 = t 2 ∧ t 2 ^ 2 = t 0) ∨
          (t 0 ^ 2 = t 2 ∧ t 1 ^ 2 = t 0 ∧ t 2 ^ 2 = t 1))) := by rfl

/-- Fixed-matrix count `b({1, 1, 1}, 1) = (q^3 - 1)(q^3 - q)(q^3 - q^2)` for the trivial tuple. -/
theorem fixedMatrixCount_part111_one (F : Type u) [Field F] [Fintype F] :
    fixedMatrixCount F part111 1 =
      (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 3 - Fintype.card F) *
        (Fintype.card F ^ 3 - Fintype.card F ^ 2) := by
  rw [fixedMatrixCount_def, permOfPartition_part111, monomialElem_one_one]
  have hfix : MulAction.fixedBy (GL (Fin 3) F) (MulOpposite.op (1 : MonomialSemidirect 3 F)) =
      Set.univ := by ext A; simp
  rw [hfix, Nat.card_congr (Equiv.Set.univ (GL (Fin 3) F)), Matrix.card_GL_field,
    Fin.prod_univ_three]; simp [pow_zero, pow_one]

private lemma fixedMatrixCount_part111_of_injective_perm {F : Type u} [Field F] [Fintype F]
    {t : Fin 3 → Fˣ} (ht : Function.Injective t) {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ j : Fin 3, t (σ j) = t j ^ 2) :
    fixedMatrixCount F part111 t = (Fintype.card F - 1) ^ 3 := by
  rw [fixedMatrixCount_def]
  let S :=
    MulAction.fixedBy (GL (Fin 3) F) (MulOpposite.op (monomialElem (permOfPartition part111) t))
  have hmem : ∀ A : GL (Fin 3) F, A ∈ S ↔
      ∀ i j : Fin 3, (t i : F) * A.val i j = A.val i j * (t j : F) ^ 2 := fun A ↦ by
    rw [mem_fixedBy_monomialElem_iff, permOfPartition_part111]; rfl
  have hzero : ∀ (A : GL (Fin 3) F), A ∈ S → ∀ i j : Fin 3, i ≠ σ j → A.val i j = 0 := by
    intro A hA i j hij
    have hsub : ((t i : F) - (t j : F) ^ 2) * A.val i j = 0 := by
      linear_combination (hmem A).mp hA i j
    refine (mul_eq_zero.mp hsub).resolve_left fun hdiff ↦ hij (ht (Units.ext ?_))
    rw [sub_eq_zero.mp hdiff, ← Units.val_pow_eq_pow_val, ← hσ j]
  have hne : ∀ (A : GL (Fin 3) F), A ∈ S → ∀ j : Fin 3, A.val (σ j) j ≠ 0 := by
    intro A hA j h0
    have hmul : (A⁻¹ * A).val j j = 1 := by simp
    rw [Units.val_mul, Matrix.mul_apply] at hmul
    have hsum : ∑ k : Fin 3, A⁻¹.val j k * A.val k j = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = σ j <;> simp [hk, h0, hzero A hA k j]
    rw [hsum] at hmul; exact zero_ne_one hmul
  let e : (Fin 3 → Fˣ) ≃ S :=
    { toFun := fun u ↦ ⟨permGL 3 F σ * diagGL 3 F u, (hmem _).mpr fun i j ↦ by
        rw [Units.val_mul, permGL_val, diagGL_val, permMatrix_mul_apply, diagMatrixOfUnits_apply]
        by_cases hij : σ⁻¹ i = j
        · obtain rfl : i = σ j := by rw [← hij]; simp
          have hσj : (t (σ j) : F) = (t j : F) ^ 2 := by rw [hσ j, Units.val_pow_eq_pow_val]
          simp [hσj, mul_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, mul_zero, zero_mul]⟩
      invFun := fun A j ↦ Units.mk0 (A.1.val (σ j) j) (hne A.1 A.2 j)
      left_inv := fun u ↦ by
        ext j; rw [Units.val_mk0, Units.val_mul, permGL_val, diagGL_val, permMatrix_mul_apply,
          diagMatrixOfUnits_apply]; simp
      right_inv := fun A ↦ by
        ext i j; rw [Units.val_mul, permGL_val, diagGL_val, permMatrix_mul_apply,
          diagMatrixOfUnits_apply]
        by_cases hij : σ⁻¹ i = j
        · obtain rfl : i = σ j := by rw [← hij]; simp
          simp
        · have hij' : i ≠ σ j := fun h ↦ hij (by rw [h]; simp)
          rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, hzero A.1 A.2 i j hij'] }
  rw [Nat.card_congr e.symm, Nat.card_fun, nat_card_units_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma cube_roots_sq_swap {F : Type u} [Field F] {u v : Fˣ}
    (hu : orderOf u = 3) (hv : orderOf v = 3) (huv : u ≠ v) : u ^ 2 = v ∧ v ^ 2 = u := by
  obtain ⟨hu3, hu1⟩ := (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)).mp hu
  obtain ⟨hv3, hv1⟩ := (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)).mp hv
  have hpoly : ∀ w : Fˣ, w ^ 3 = 1 → w ≠ 1 → (w : F) ^ 2 + (w : F) + 1 = 0 := fun w hw3 hw1 ↦ by
    have hfac : ((w : F) - 1) * ((w : F) ^ 2 + (w : F) + 1) = 0 := by
      calc ((w : F) - 1) * ((w : F) ^ 2 + (w : F) + 1) = ((w ^ 3 : Fˣ) : F) - 1 := by
            simp [Units.val_pow_eq_pow_val]; ring
        _ = 0 := by rw [hw3]; simp
    exact (mul_eq_zero.mp hfac).resolve_left fun hs ↦ hw1 (Units.ext (sub_eq_zero.mp hs))
  have hu_p := hpoly u hu3 hu1; have hv_p := hpoly v hv3 hv1
  have hsum : (u : F) + (v : F) + 1 = 0 :=
    (mul_eq_zero.mp (show ((u : F) - (v : F)) * ((u : F) + (v : F) + 1) = 0 by
      linear_combination hu_p - hv_p)).resolve_left fun hs ↦ huv (Units.ext (sub_eq_zero.mp hs))
  have hu2 : u ^ 2 = v :=
    Units.ext (by rw [Units.val_pow_eq_pow_val]; linear_combination hu_p - hsum)
  exact ⟨hu2, by calc v ^ 2 = u ^ 3 * u := by rw [← hu2]; group
    _ = u := by rw [hu3, one_mul]⟩

/-- Fixed-matrix count `b({1, 1, 1}, t) = (q - 1)^3` for `Part111CubeRootTuple t`. -/
theorem fixedMatrixCount_part111_of_cubeRootTuple {F : Type u} [Field F] [Fintype F]
    {t : Fin 3 → Fˣ} (ht : Part111CubeRootTuple t) :
    fixedMatrixCount F part111 t = (Fintype.card F - 1) ^ 3 := by
  obtain ⟨i, hi1, hprim, hdist⟩ := ht
  have hord : ∀ j : Fin 3, j ≠ i → orderOf (t j) = 3 := fun j hj ↦
    (isPrimitiveRoot_coe_units_iff_orderOf (t j) 3).mp (hprim j hj)
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have hj12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  obtain ⟨hsq1, hsq2⟩ :=
    cube_roots_sq_swap (hord (i + 1) hj1) (hord (i + 2) hj2) (hdist (i + 1) (i + 2) hj1 hj2 hj12)
  have hinj : Function.Injective t := fun a b hab ↦ by
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exfalso; have hob := hord b hb; rw [← hab, ha, hi1, orderOf_one] at hob; omega
    · exfalso; have hoa := hord a ha; rw [hab, hb, hi1, orderOf_one] at hoa; omega
    · by_contra hne; exact hdist a b ha hb hne hab
  refine fixedMatrixCount_part111_of_injective_perm hinj
    (σ := Equiv.swap (i + 1) (i + 2)) fun j ↦ ?_
  rcases fin3_cases_of_distinct hj1.symm hj2.symm hj12 j with rfl | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne hj1.symm hj2.symm, hi1, one_pow]
  · rw [Equiv.swap_apply_left, hsq1]
  · rw [Equiv.swap_apply_right, hsq2]

/-- Fixed-matrix count `b({1, 1, 1}, t) = (q - 1)^3` for `Part111SeventhRootTuple t`. -/
theorem fixedMatrixCount_part111_of_seventhRootTuple {F : Type u} [Field F] [Fintype F]
    {t : Fin 3 → Fˣ} (ht : Part111SeventhRootTuple t) :
    fixedMatrixCount F part111 t = (Fintype.card F - 1) ^ 3 := by
  obtain ⟨hprim, hrel⟩ := ht
  have hord0 : orderOf (t 0) = 7 := (isPrimitiveRoot_coe_units_iff_orderOf (t 0) 7).mp (hprim 0)
  have hu_ne : t 0 ≠ t 0 ^ 2 ∧ t 0 ≠ t 0 ^ 4 ∧ t 0 ^ 2 ≠ t 0 ^ 4 :=
    ⟨fun h ↦ by
        have hd : 7 ∣ 1 := hord0 ▸ orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel (a := t 0)
          (by calc t 0 * t 0 ^ 1 = t 0 ^ 2 := by group
            _ = t 0 * 1 := by rw [← h, mul_one])); omega,
      fun h ↦ by
        have hd : 7 ∣ 3 := hord0 ▸ orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel (a := t 0)
          (by calc t 0 * t 0 ^ 3 = t 0 ^ 4 := by group
            _ = t 0 * 1 := by rw [← h, mul_one])); omega,
      fun h ↦ by
        have hd : 7 ∣ 2 := hord0 ▸ orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel (a := t 0 ^ 2)
          (by calc t 0 ^ 2 * t 0 ^ 2 = t 0 ^ 4 := by group
            _ = t 0 ^ 2 * 1 := by rw [← h, mul_one])); omega⟩
  have hinj_of : ((t 1 = t 0 ^ 2 ∧ t 2 = t 0 ^ 4) ∨ (t 1 = t 0 ^ 4 ∧ t 2 = t 0 ^ 2)) →
      Function.Injective t := fun h a b hab ↦ by
    rcases h with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;>
      (fin_cases a <;> fin_cases b <;> first | rfl |
        (exfalso; revert hab; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ht1, ht2]
         first | exact hu_ne.1 | exact hu_ne.2.1 | exact hu_ne.2.2 |
           exact hu_ne.1.symm | exact hu_ne.2.1.symm | exact hu_ne.2.2.symm))
  rcases hrel with ⟨h01, h12, h20⟩ | ⟨h02, h10, h21⟩
  · have hinj := hinj_of (Or.inl ⟨h01.symm, by rw [← h12, ← h01]; group⟩)
    refine fixedMatrixCount_part111_of_injective_perm hinj (σ := finRotate 3) fun j ↦ ?_
    fin_cases j <;> first | exact h01.symm | exact h12.symm | exact h20.symm
  · have hinj := hinj_of (Or.inr ⟨by rw [← h21, ← h02]; group, h02.symm⟩)
    refine fixedMatrixCount_part111_of_injective_perm hinj (σ := (finRotate 3)⁻¹) fun j ↦ ?_
    fin_cases j
    · change t 2 = t 0 ^ 2; exact h02.symm
    · change t 0 = t 1 ^ 2; exact h10.symm
    · change t 1 = t 2 ^ 2; exact h21.symm

private lemma part111_cases_of_perm_sq {F : Type u} [Field F] {t : Fin 3 → Fˣ}
    {σ : Equiv.Perm (Fin 3)} (hσ : ∀ j : Fin 3, t (σ j) = t j ^ 2) :
    t = 1 ∨ Part111CubeRootTuple t ∨ Part111SeventhRootTuple t := by
  have hidem : ∀ i : Fin 3, σ i = i → t i = 1 := fun i hi ↦
    mul_left_cancel (a := t i) (by have h := hσ i; rw [hi] at h; rw [mul_one, ← sq, ← h])
  have hswap : ∀ i a b : Fin 3, i ≠ a → i ≠ b → a ≠ b → σ i = i → σ a = b → σ b = a →
      t = 1 ∨ Part111CubeRootTuple t := by
    intro i a b hia hib hab hii hab_s hba_s
    have hti : t i = 1 := hidem i hii
    have htb : t b = t a ^ 2 := hab_s ▸ hσ a; have hta : t a = t b ^ 2 := hba_s ▸ hσ b
    by_cases ha1 : t a = 1
    · left; funext m; change t m = 1
      rcases fin3_cases_of_distinct hia hib hab m with rfl | rfl | rfl
      · exact hti
      · exact ha1
      · rw [htb, ha1, one_pow]
    · right
      have ha3 : t a ^ 3 = 1 := mul_left_cancel (a := t a)
        (by calc t a * t a ^ 3 = (t a ^ 2) ^ 2 := by group
          _ = t a * 1 := by rw [← htb, ← hta, mul_one])
      have hb3 : t b ^ 3 = 1 := by
        rw [htb]; calc (t a ^ 2) ^ 3 = (t a ^ 3) ^ 2 := by group
          _ = 1 := by rw [ha3, one_pow]
      have hb1 : t b ≠ 1 := fun h ↦ ha1 (by rw [hta, h, one_pow])
      have hab_ne : t a ≠ t b := fun h ↦
        ha1 (mul_left_cancel (a := t a) (by rw [mul_one, ← sq, ← htb, h]))
      refine ⟨i, hti, fun j hj ↦ ?_, fun j k hj hk hjk ↦ ?_⟩
      · rw [isPrimitiveRoot_coe_units_iff_orderOf,
          orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)]
        rcases fin3_cases_of_distinct hia hib hab j with rfl | rfl | rfl
        · exact (hj rfl).elim
        · exact ⟨ha3, ha1⟩
        · exact ⟨hb3, hb1⟩
      · rcases fin3_cases_of_distinct hia hib hab j with rfl | rfl | rfl <;>
          rcases fin3_cases_of_distinct hia hib hab k with rfl | rfl | rfl <;>
          first | exact (hj rfl).elim | exact (hk rfl).elim | exact (hjk rfl).elim |
            exact hab_ne | exact hab_ne.symm
  have hcyc : ∀ a b : Fin 3, σ 0 = a → σ a = b → σ b = 0 →
      ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → t = 1 ∨ Part111SeventhRootTuple t := by
    intro a b h0a hab hb0 hab_vals
    have hta : t a = t 0 ^ 2 := h0a ▸ hσ 0
    have htb : t b = t a ^ 2 := hab ▸ hσ a; have ht0 : t 0 = t b ^ 2 := hb0 ▸ hσ b
    by_cases ht01 : t 0 = 1
    · left; have hta1 : t a = 1 := by rw [hta, ht01, one_pow]
      have htb1 : t b = 1 := by rw [htb, hta1, one_pow]
      rcases hab_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (funext j; change t j = 1; fin_cases j <;> assumption)
    · right
      have hp7 : ∀ u : Fˣ, u ^ 8 = u → u ≠ 1 → IsPrimitiveRoot (u : F) 7 := fun u hu8 hu1 ↦
        (isPrimitiveRoot_coe_units_iff_orderOf u 7).mpr
          ((orderOf_unit_eq_prime_iff (by decide : Nat.Prime 7)).mpr
            ⟨mul_left_cancel (a := u) (by calc u * u ^ 7 = u ^ 8 := by group
              _ = u * 1 := by rw [hu8, mul_one]), hu1⟩)
      have hp0 := hp7 (t 0) (by (conv_rhs => rw [ht0, htb, hta]); group) ht01
      have hpa := hp7 (t a) (by (conv_rhs => rw [hta, ht0, htb]); group)
        fun h1 ↦ ht01 (by rw [ht0, htb, h1]; simp)
      have hpb := hp7 (t b) (by (conv_rhs => rw [htb, hta, ht0]); group)
        fun h2 ↦ ht01 (by rw [ht0, h2]; simp)
      rcases hab_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun j ↦ by fin_cases j <;> assumption, Or.inl ⟨hta.symm, htb.symm, ht0.symm⟩⟩
      · exact ⟨fun j ↦ by fin_cases j <;> assumption, Or.inr ⟨hta.symm, ht0.symm, htb.symm⟩⟩
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hbad : ∀ {x y : Fin 3}, x ≠ y → σ x = σ y → False := fun hne heq ↦ hne (σ.injective heq)
  rcases hfin (σ 0) with h0 | h0 | h0 <;> rcases hfin (σ 1) with h1 | h1 | h1 <;>
    rcases hfin (σ 2) with h2 | h2 | h2 <;>
    (try exact (hbad (by decide) (h0.trans h1.symm)).elim) <;>
    (try exact (hbad (by decide) (h2.trans h0.symm)).elim) <;>
    (try exact (hbad (by decide) (h2.trans h1.symm)).elim)
  · left; funext j; change t j = 1
    have := hidem 0 h0; have := hidem 1 h1; have := hidem 2 h2; fin_cases j <;> assumption
  · exact (hswap 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2).imp id Or.inl
  · exact (hswap 2 0 1 (by decide) (by decide) (by decide) h2 h0 h1).imp id Or.inl
  · exact (hcyc 1 2 h0 h1 h2 (Or.inl ⟨rfl, rfl⟩)).imp id Or.inr
  · exact (hcyc 2 1 h0 h2 h1 (Or.inr ⟨rfl, rfl⟩)).imp id Or.inr
  · exact (hswap 1 0 2 (by decide) (by decide) (by decide) h1 h0 h2).imp id Or.inl

/-- Full support classification for `b({1, 1, 1}, t)` over a finite field `F`. -/
theorem fixedMatrixCount_part111_ne_zero_iff {F : Type u} [Field F] [Finite F]
    (t : Fin 3 → Fˣ) :
    fixedMatrixCount F part111 t ≠ 0 ↔
      t = 1 ∨ Part111CubeRootTuple t ∨ Part111SeventhRootTuple t := by
  let _ := Fintype.ofFinite F
  constructor
  · intro hne; rw [fixedMatrixCount_def] at hne
    have hnonempty : Nonempty (MulAction.fixedBy (GL (Fin 3) F)
        (MulOpposite.op (monomialElem (permOfPartition part111) t))) := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      exact hne (Nat.card_eq_zero.mpr (Or.inl hempty))
    obtain ⟨⟨A, hA⟩⟩ := hnonempty
    rw [mem_fixedBy_monomialElem_iff, permOfPartition_part111] at hA
    let M : Matrix (Fin 3) (Fin 3) F := A.val
    have hA' : ∀ i j : Fin 3, (t i : F) * M i j = M i j * (t j : F) ^ 2 := fun i j ↦ by
      simpa [M] using hA i j
    have hdet : M.det ≠ 0 := gl_val_det_ne_zero A; rw [Matrix.det_apply] at hdet
    obtain ⟨σ, _, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    refine part111_cases_of_perm_sq (σ := σ) fun j ↦ ?_
    have hentry : M (σ j) j ≠ 0 := fun hz ↦ hprod <| by
      have hp0 : (∏ i : Fin 3, M (σ i) i) = 0 :=
        Finset.prod_eq_zero (f := fun i : Fin 3 ↦ M (σ i) i) (Finset.mem_univ j) hz
      rw [hp0, smul_zero]
    have hsub : ((t (σ j) : F) - (t j : F) ^ 2) * M (σ j) j = 0 := by
      linear_combination hA' (σ j) j
    ext; rw [Units.val_pow_eq_pow_val, ← sub_eq_zero]
    exact (mul_eq_zero.mp hsub).resolve_right hentry
  · have hq : 1 < Fintype.card F := card_gt_one F
    rintro (rfl | hc | hs)
    · rw [fixedMatrixCount_part111_one]
      have := one_lt_pow₀ hq (by decide : 3 ≠ 0)
      have : Fintype.card F < Fintype.card F ^ 3 := by
        simpa using Nat.pow_lt_pow_right hq (by decide : 1 < 3)
      have := Nat.pow_lt_pow_right hq (by decide : 2 < 3)
      exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    · rw [fixedMatrixCount_part111_of_cubeRootTuple hc]
      exact Nat.ne_of_gt (Nat.pow_pos (by omega))
    · rw [fixedMatrixCount_part111_of_seventhRootTuple hs]
      exact Nat.ne_of_gt (Nat.pow_pos (by omega))

/-- Repeated primitive cube-root tuples `Part111RepeatedCubeRootTuple t` have
`b({1, 1, 1}, t) = 0`. -/
theorem fixedMatrixCount_part111_of_repeatedCubeRootTuple {F : Type u} [Field F] [Finite F]
    {t : Fin 3 → Fˣ} (ht : Part111RepeatedCubeRootTuple t) :
    fixedMatrixCount F part111 t = 0 := by
  by_contra hne
  have ho0 : orderOf (t 0) = 3 := (isPrimitiveRoot_coe_units_iff_orderOf (t 0) 3).mp (ht.1 0)
  rcases (fixedMatrixCount_part111_ne_zero_iff t).mp hne with rfl | ⟨idx, h1, _, _⟩ | ⟨h7, _⟩
  · simp at ho0
  · have ho_idx := (isPrimitiveRoot_coe_units_iff_orderOf (t idx) 3).mp (ht.1 idx)
    rw [h1, orderOf_one] at ho_idx; omega
  · have ho7 := (isPrimitiveRoot_coe_units_iff_orderOf (t 0) 7).mp (h7 0); omega

private lemma card_filter_part111CubeRootTuple (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] [DecidablePred (Part111CubeRootTuple (F := F))] :
    (Finset.univ.filter (Part111CubeRootTuple (F := F))).card =
      if 3 ∣ (Fintype.card F - 1) then 6 else 0 := by
  let P3 : Finset Fˣ := Finset.univ.filter fun u : Fˣ ↦ orderOf u = 3
  have hu2 : ∀ u ∈ P3, orderOf (u ^ 2) = 3 ∧ u ≠ u ^ 2 ∧ u ≠ 1 ∧ u ^ 2 ≠ 1 := fun u hu ↦ by
    obtain ⟨hu3, hu1⟩ :=
      (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)).mp (Finset.mem_filter.mp hu).2
    have hne1 : u ^ 2 ≠ 1 := fun h2 ↦ hu1 <| by
      calc u = u ^ 3 * (u ^ 2)⁻¹ := by group
        _ = 1 := by rw [hu3, h2]; simp
    have hpow3 : (u ^ 2) ^ 3 = 1 := by
      calc (u ^ 2) ^ 3 = (u ^ 3) ^ 2 := by group
        _ = 1 := by rw [hu3, one_pow]
    exact ⟨(orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)).mpr ⟨hpow3, hne1⟩,
      fun heq ↦ hu1 (mul_left_cancel (a := u) (by rw [mul_one, ← sq, ← heq])), hu1, hne1⟩
  let mkTuple : Fin 3 × Fˣ → (Fin 3 → Fˣ) := fun p m ↦
    if m = p.1 then 1 else if m = p.1 + 1 then p.2 else p.2 ^ 2
  have himg : Finset.univ.filter (Part111CubeRootTuple (F := F)) =
      ((Finset.univ : Finset (Fin 3)) ×ˢ P3).image mkTuple := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨i, hi1, hprim, hdist⟩
      have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
      have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
      have hj12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have ho1 := (isPrimitiveRoot_coe_units_iff_orderOf _ 3).mp (hprim (i + 1) hj1)
      have ho2 := (isPrimitiveRoot_coe_units_iff_orderOf _ 3).mp (hprim (i + 2) hj2)
      obtain ⟨hsq, _⟩ := cube_roots_sq_swap ho1 ho2 (hdist (i + 1) (i + 2) hj1 hj2 hj12)
      refine ⟨⟨i, t (i + 1)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho1⟩, funext fun m ↦ ?_⟩
      dsimp only [mkTuple]
      rcases fin3_cases_of_distinct hj1.symm hj2.symm hj12 m with rfl | rfl | rfl
      · simp [hi1]
      · simp [hj1]
      · simp [hj2, hj12.symm, hsq]
    · rintro ⟨⟨i, u⟩, hu, rfl⟩
      obtain ⟨ho_sq, hne_sq, _, _⟩ := hu2 u hu
      have ho_u : orderOf u = 3 := (Finset.mem_filter.mp hu).2
      refine ⟨i, by simp [mkTuple], fun j hj ↦ ?_, fun j k hj hk hjk ↦ ?_⟩
      · rw [isPrimitiveRoot_coe_units_iff_orderOf]; dsimp only [mkTuple]
        by_cases hj1 : j = i + 1 <;> simp [hj, hj1, ho_u, ho_sq]
      · have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
        have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
        have hj21 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
        rcases fin3_cases_of_distinct hj1.symm hj2.symm hj21.symm j with rfl | rfl | rfl <;>
          rcases fin3_cases_of_distinct hj1.symm hj2.symm hj21.symm k with rfl | rfl | rfl <;>
          first | exact (hj rfl).elim | exact (hk rfl).elim | exact (hjk rfl).elim |
            simp [mkTuple, hj1, hj2, hj21, hne_sq, hne_sq.symm]
  have hinj : Set.InjOn mkTuple ↑((Finset.univ : Finset (Fin 3)) ×ˢ P3) := by
    rintro ⟨i₁, u₁⟩ _ ⟨i₂, u₂⟩ h₂ heq
    obtain ⟨_, _, hu₂_1, hu₂_sq1⟩ := hu2 u₂ (Finset.mem_product.mp h₂).2
    have hi : i₁ = i₂ := by
      by_contra hne
      have ev := congrFun heq i₁; dsimp only [mkTuple] at ev; simp only [↓reduceIte, hne] at ev
      split_ifs at ev
      · exact hu₂_1 ev.symm
      · exact hu₂_sq1 ev.symm
    subst hi; have hi1 : i₁ + 1 ≠ i₁ := by fin_cases i₁ <;> decide
    have ev := congrFun heq (i₁ + 1)
    dsimp only [mkTuple] at ev; simp only [hi1, ↓reduceIte] at ev; exact Prod.ext rfl ev
  have hP3 : P3.card = if 3 ∣ (Fintype.card F - 1) then 2 else 0 := by
    have h := nat_card_orderOf_units_prime F (by decide : Nat.Prime 3)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_fin, hP3]
  split_ifs <;> rfl

private lemma card_filter_part111SeventhRootTuple (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] [DecidablePred (Part111SeventhRootTuple (F := F))] :
    (Finset.univ.filter (Part111SeventhRootTuple (F := F))).card =
      if 7 ∣ (Fintype.card F - 1) then 12 else 0 := by
  let P7 : Finset Fˣ := Finset.univ.filter fun u : Fˣ ↦ orderOf u = 7
  have hu_pows : ∀ u ∈ P7, orderOf (u ^ 2) = 7 ∧ orderOf (u ^ 4) = 7 ∧ u ^ 2 ≠ u ^ 4 :=
    fun u hu ↦ by
      have hord : orderOf u = 7 := (Finset.mem_filter.mp hu).2
      obtain ⟨hu7, _⟩ := (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 7)).mp hord
      have h2_1 : u ^ 2 ≠ 1 := fun h ↦ by
        have hd : 7 ∣ 2 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h; omega
      have h4_1 : u ^ 4 ≠ 1 := fun h ↦ by
        have hd : 7 ∣ 4 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h; omega
      refine ⟨(orderOf_unit_eq_prime_iff (by decide : Nat.Prime 7)).mpr
          ⟨by calc (u ^ 2) ^ 7 = (u ^ 7) ^ 2 := by group
            _ = 1 := by rw [hu7, one_pow], h2_1⟩,
        (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 7)).mpr
          ⟨by calc (u ^ 4) ^ 7 = (u ^ 7) ^ 4 := by group
            _ = 1 := by rw [hu7, one_pow], h4_1⟩, fun heq ↦ h2_1 (mul_left_cancel (a := u ^ 2)
          (by calc u ^ 2 * u ^ 2 = u ^ 4 := by group
            _ = u ^ 2 * 1 := by rw [← heq, mul_one]))⟩
  let mkTuple : Bool × Fˣ → (Fin 3 → Fˣ) := fun p ↦
    if p.1 then ![p.2, p.2 ^ 2, p.2 ^ 4] else ![p.2, p.2 ^ 4, p.2 ^ 2]
  have himg : Finset.univ.filter (Part111SeventhRootTuple (F := F)) =
      ((Finset.univ : Finset Bool) ×ˢ P7).image mkTuple := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hprim, hrel⟩
      have ho0 : orderOf (t 0) = 7 := (isPrimitiveRoot_coe_units_iff_orderOf _ 7).mp (hprim 0)
      have hu0 : t 0 ∈ P7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho0⟩
      rcases hrel with ⟨h01, h12, _⟩ | ⟨h02, _, h21⟩
      · refine ⟨⟨true, t 0⟩, hu0, funext fun m ↦ ?_⟩; fin_cases m
        · rfl
        · exact h01
        · change t 0 ^ 4 = t 2; rw [← h12, ← h01]; group
      · refine ⟨⟨false, t 0⟩, hu0, funext fun m ↦ ?_⟩; fin_cases m
        · rfl
        · change t 0 ^ 4 = t 1; rw [← h21, ← h02]; group
        · exact h02
    · rintro ⟨⟨b, u⟩, hu, rfl⟩
      have ho_u : orderOf u = 7 := (Finset.mem_filter.mp hu).2
      obtain ⟨hu7, _⟩ := (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 7)).mp ho_u
      obtain ⟨ho2, ho4, _⟩ := hu_pows u hu
      have hu8 : (u ^ 4) ^ 2 = u := by
        calc (u ^ 4) ^ 2 = u ^ 7 * u := by group
          _ = u := by rw [hu7, one_mul]
      cases b
      · refine ⟨fun j ↦ ?_, Or.inr ⟨rfl, hu8, by dsimp [mkTuple]; group⟩⟩
        rw [isPrimitiveRoot_coe_units_iff_orderOf]; fin_cases j <;> assumption
      · refine ⟨fun j ↦ ?_, Or.inl ⟨rfl, by dsimp [mkTuple]; group, hu8⟩⟩
        rw [isPrimitiveRoot_coe_units_iff_orderOf]; fin_cases j <;> assumption
  have hinj : Set.InjOn mkTuple ↑((Finset.univ : Finset Bool) ×ˢ P7) := by
    rintro ⟨b₁, u₁⟩ h₁ ⟨b₂, u₂⟩ _ heq
    have h0 : u₁ = u₂ := by have e0 := congrFun heq 0; cases b₁ <;> cases b₂ <;> exact e0
    subst h0; have e1 := congrFun heq 1
    have hne := (hu_pows u₁ (Finset.mem_product.mp h₁).2).2.2
    cases b₁ <;> cases b₂ <;> first | rfl | exact (hne e1.symm).elim | exact (hne e1).elim
  have hP7 : P7.card = if 7 ∣ (Fintype.card F - 1) then 6 else 0 := by
    have h := nat_card_orderOf_units_prime F (by decide : Nat.Prime 7)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    Fintype.card_bool, hP7]; split_ifs <;> rfl

/-- Closed-form Burnside contribution `B({1, 1, 1})` across all divisibility cases of `3 ∣ (q - 1)`
and `7 ∣ (q - 1)`. -/
theorem partitionContribution_part111 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part111 =
      let q : ℚ := Fintype.card F
      let X : ℚ := (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2)
      if 3 ∣ (Fintype.card F - 1) then
        if 7 ∣ (Fintype.card F - 1) then X / 6 + 3 * (q - 1) ^ 3 else X / 6 + (q - 1) ^ 3
      else
        if 7 ∣ (Fintype.card F - 1) then X / 6 + 2 * (q - 1) ^ 3 else X / 6 := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part111]
  let S1 : Finset (Fin 3 → Fˣ) := {1}
  let S3 : Finset (Fin 3 → Fˣ) := Finset.univ.filter Part111CubeRootTuple
  let S7 : Finset (Fin 3 → Fˣ) := Finset.univ.filter Part111SeventhRootTuple
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun t ht1 ht3 ↦ by
    rw [Finset.mem_singleton.mp ht1] at ht3
    obtain ⟨i, _, hprim, _⟩ := (Finset.mem_filter.mp ht3).2
    have h := (isPrimitiveRoot_coe_units_iff_orderOf _ 3).mp
      (hprim (i + 1) (by fin_cases i <;> decide)); simp at h
  have hdisj17 : Disjoint S1 S7 := Finset.disjoint_left.mpr fun t ht1 ht7 ↦ by
    rw [Finset.mem_singleton.mp ht1] at ht7
    have h := (isPrimitiveRoot_coe_units_iff_orderOf _ 7).mp ((Finset.mem_filter.mp ht7).2.1 0)
    simp at h
  have hdisj37 : Disjoint S3 S7 := Finset.disjoint_left.mpr fun t ht3 ht7 ↦ by
    obtain ⟨i, hi1, _, _⟩ := (Finset.mem_filter.mp ht3).2
    have h := (isPrimitiveRoot_coe_units_iff_orderOf _ 7).mp ((Finset.mem_filter.mp ht7).2.1 i)
    rw [hi1] at h; simp at h
  have hsupp : ∑ t : Fin 3 → Fˣ, (fixedMatrixCount F part111 t : ℚ) =
      ∑ t ∈ (S1 ∪ S3) ∪ S7, (fixedMatrixCount F part111 t : ℚ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, S1, S3, S7] at hnot
    have hz : fixedMatrixCount F part111 t = 0 := by
      by_contra hne; rcases (fixedMatrixCount_part111_ne_zero_iff t).mp hne with h1 | h3 | h7
      · exact hnot.1.1 h1
      · exact hnot.1.2 h3
      · exact hnot.2 h7
    simp [hz]
  have hq : 1 < Fintype.card F := card_gt_one F; have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt hq
  have hsum1 : ∑ t ∈ S1, (fixedMatrixCount F part111 t : ℚ) =
      (((Fintype.card F : ℚ) ^ 3 - 1) * ((Fintype.card F : ℚ) ^ 3 - Fintype.card F) *
        ((Fintype.card F : ℚ) ^ 3 - (Fintype.card F : ℚ) ^ 2)) := by
    have hle1 : 1 ≤ Fintype.card F ^ 3 := Nat.one_le_pow 3 _ hq1
    have hle2 : Fintype.card F ≤ Fintype.card F ^ 3 :=
      Nat.le_of_lt (by simpa using Nat.pow_lt_pow_right hq (by decide : 1 < 3))
    have hle3 : Fintype.card F ^ 2 ≤ Fintype.card F ^ 3 :=
      Nat.le_of_lt (Nat.pow_lt_pow_right hq (by decide : 2 < 3))
    simp only [S1, Finset.sum_singleton, fixedMatrixCount_part111_one, Nat.cast_mul,
      Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_sub hle3, Nat.cast_pow, Nat.cast_one]
  have hsum3 : ∑ t ∈ S3, (fixedMatrixCount F part111 t : ℚ) =
      (S3.card : ℚ) * ((Fintype.card F : ℚ) - 1) ^ 3 := by
    have heq : ∀ t ∈ S3, (fixedMatrixCount F part111 t : ℚ) =
        ((Fintype.card F : ℚ) - 1) ^ 3 := fun t ht ↦ by
      rw [fixedMatrixCount_part111_of_cubeRootTuple (Finset.mem_filter.mp ht).2,
        Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hsum7 : ∑ t ∈ S7, (fixedMatrixCount F part111 t : ℚ) =
      (S7.card : ℚ) * ((Fintype.card F : ℚ) - 1) ^ 3 := by
    have heq : ∀ t ∈ S7, (fixedMatrixCount F part111 t : ℚ) =
        ((Fintype.card F : ℚ) - 1) ^ 3 := fun t ht ↦ by
      rw [fixedMatrixCount_part111_of_seventhRootTuple (Finset.mem_filter.mp ht).2,
        Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [hsupp, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj17, hdisj37⟩),
    Finset.sum_union hdisj13, hsum1, hsum3, hsum7]; dsimp only [S3, S7]
  rw [card_filter_part111CubeRootTuple F, card_filter_part111SeventhRootTuple F]
  split_ifs <;> push_cast <;> ring

/-! ### 4. Subsection 5.2: The case `μ = {1, 2}` -/

/-- Whenever `¬ (t 0 = 1 ∧ t 1 * t 2 = 1)`, the fixed-matrix count `b({1, 2}, t)` vanishes. -/
theorem fixedMatrixCount_part12_eq_zero_of_not_cond {F : Type u} [Field F]
    {t : Fin 3 → Fˣ} (ht : ¬ (t 0 = 1 ∧ t 1 * t 2 = 1)) :
    fixedMatrixCount F part12 t = 0 := by
  rw [fixedMatrixCount_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨A, hA⟩ ↦ ?_⟩)
  rw [mem_fixedBy_monomialElem_iff, permOfPartition_part12] at hA
  have hdet : A.val.det ≠ 0 := gl_val_det_ne_zero A
  let M := A.val; let u₀ : F := t 0; let u₁ : F := t 1; let u₂ : F := t 2
  have hu0 : u₀ ≠ 0 := (t 0).ne_zero; have hu1 : u₁ ≠ 0 := (t 1).ne_zero
  have hu2 : u₂ ≠ 0 := (t 2).ne_zero
  have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have h00 : u₀ * M 0 0 = M 0 0 * u₀ ^ 2 := by simpa [M, u₀, hs0] using hA 0 0
  have h01 : u₀ * M 0 1 = M 0 2 * u₁ ^ 2 := by simpa [M, u₀, u₁, hs0, hs1] using hA 0 1
  have h02 : u₀ * M 0 2 = M 0 1 * u₂ ^ 2 := by simpa [M, u₀, u₂, hs0, hs2] using hA 0 2
  have h10 : u₁ * M 1 0 = M 2 0 * u₀ ^ 2 := by simpa [M, u₀, u₁, hs0, hs1] using hA 1 0
  have h11 : u₁ * M 1 1 = M 2 2 * u₁ ^ 2 := by simpa [M, u₁, hs1] using hA 1 1
  have h12 : u₁ * M 1 2 = M 2 1 * u₂ ^ 2 := by simpa [M, u₁, u₂, hs1, hs2] using hA 1 2
  have h21 : u₂ * M 2 1 = M 1 2 * u₁ ^ 2 := by simpa [M, u₁, u₂, hs1, hs2] using hA 2 1
  have h22 : u₂ * M 2 2 = M 1 1 * u₂ ^ 2 := by simpa [M, u₂, hs2] using hA 2 2
  by_cases hprod : t 1 * t 2 = 1
  · have hu0_sub : u₀ - 1 ≠ 0 := fun hs ↦ ht ⟨Units.ext (sub_eq_zero.mp hs), hprod⟩
    have hu12 : u₁ * u₂ = 1 := by simpa [u₁, u₂] using congrArg Units.val hprod
    have hM00 : M 0 0 = 0 :=
      (mul_eq_zero.mp (show u₀ * (u₀ - 1) * M 0 0 = 0 by linear_combination -h00)).resolve_left
        (mul_ne_zero hu0 hu0_sub)
    have h01_sq : (u₀ - 1) * (u₀ + 1) * M 0 1 = 0 := by
      linear_combination u₀ * h01 + u₁ ^ 2 * h02 + M 0 1 * (u₁ * u₂ + 1) * hu12
    by_cases hu0_add : u₀ + 1 = 0
    · have hM01 : M 0 1 = -u₁ ^ 2 * M 0 2 := by linear_combination -h01 + M 0 1 * hu0_add
      have hM20 : M 2 0 = u₁ * M 1 0 := by
        rw [eq_neg_of_add_eq_zero_left hu0_add] at h10; linear_combination -h10
      have hM11 : M 1 1 = u₁ * M 2 2 := mul_left_cancel₀ hu1 (by linear_combination h11)
      have hM21 : M 2 1 = u₁ ^ 3 * M 1 2 := by linear_combination u₁ * h21 - M 2 1 * hu12
      exact hdet (by
        change M.det = 0; rw [Matrix.det_fin_three, hM00, hM01, hM20, hM11, hM21]; ring)
    · have hM01 : M 0 1 = 0 :=
        (mul_eq_zero.mp h01_sq).resolve_left (mul_ne_zero hu0_sub hu0_add)
      have hM02 : M 0 2 = 0 := mul_left_cancel₀ hu1 (mul_left_cancel₀ hu1
        (by rw [hM01, mul_zero] at h01; linear_combination -h01))
      exact hdet (by change M.det = 0; rw [Matrix.det_fin_three, hM00, hM01, hM02]; ring)
  · have hu12_ne : u₁ * u₂ - 1 ≠ 0 := fun hs ↦
      hprod (Units.ext (by simpa [u₁, u₂] using sub_eq_zero.mp hs))
    have hnz : u₁ * u₂ * (u₁ * u₂ - 1) ≠ 0 := mul_ne_zero (mul_ne_zero hu1 hu2) hu12_ne
    have hM22 : M 2 2 = 0 := (mul_eq_zero.mp (show u₁ * u₂ * (u₁ * u₂ - 1) * M 2 2 = 0 by
      linear_combination -u₂ ^ 2 * h11 - u₁ * h22)).resolve_left hnz
    have hM11 : M 1 1 = 0 := mul_left_cancel₀ hu1 (by rw [hM22] at h11; linear_combination h11)
    have hM12 : M 1 2 = 0 := (mul_eq_zero.mp (show u₁ * u₂ * (u₁ * u₂ - 1) * M 1 2 = 0 by
      linear_combination -u₂ * h12 - u₂ ^ 2 * h21)).resolve_left hnz
    have hM21 : M 2 1 = 0 := mul_left_cancel₀ hu2 (by rw [hM12] at h21; linear_combination h21)
    exact hdet (by change M.det = 0; rw [Matrix.det_fin_three, hM11, hM12, hM21, hM22]; ring)

private def mkPart12Matrix {F : Type u} [Field F] (u a b c d e : F) : Matrix (Fin 3) (Fin 3) F :=
  fun i j ↦ match i.val, j.val with
    | 0, 0 => a | 0, 1 => u ^ 2 * b | 0, _ => b
    | 1, 0 => u⁻¹ * c | 1, 1 => u * e | 1, _ => u⁻¹ ^ 3 * d
    | _, 0 => c | _, 1 => d | _, _ => e

private lemma det_mkPart12Matrix {F : Type u} [Field F] {u : F} (hu : u ≠ 0) (a b c d e : F) :
    u ^ 3 * (mkPart12Matrix u a b c d e).det =
      -(d - u ^ 2 * e) * (a * (u ^ 2 * e + d) - 2 * u ^ 2 * b * c) := by
  rw [Matrix.det_fin_three]; dsimp [mkPart12Matrix]; simp only [inv_pow]; field_simp [hu]; ring

private noncomputable def glOfDetNeZero {n : ℕ} {F : Type u} [Field F]
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hdet)

@[simp] private lemma glOfDetNeZero_val {n : ℕ} {F : Type u} [Field F]
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) : (glOfDetNeZero M hdet).val = M := rfl

/-- Fixed-matrix count `b({1, 2}, t)` when `t 0 = 1` and `t 1 * t 2 = 1`: `q^3 (q - 1)^2` in
characteristic `2` and `q (q - 1)^3 (q + 1)` otherwise. -/
theorem fixedMatrixCount_part12_of_cond {F : Type u} [Field F] [Fintype F]
    {t : Fin 3 → Fˣ} (h0 : t 0 = 1) (h12 : t 1 * t 2 = 1) :
    fixedMatrixCount F part12 t =
      if ringChar F = 2 then Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 2
      else Fintype.card F * (Fintype.card F - 1) ^ 3 * (Fintype.card F + 1) := by
  rw [fixedMatrixCount_def]
  let u : F := t 1; have hu : u ≠ 0 := (t 1).ne_zero
  have ht2_val : (t 2 : F) = u⁻¹ := mul_left_cancel₀ hu
    (by rw [mul_inv_cancel₀ hu]; simpa [u] using congrArg Units.val h12)
  have ht0_val : (t 0 : F) = 1 := by simp [h0]
  let S :=
    MulAction.fixedBy (GL (Fin 3) F) (MulOpposite.op (monomialElem (permOfPartition part12) t))
  let P5 := { p : F × F × F × F × F //
    (p.2.2.2.1 - u ^ 2 * p.2.2.2.2) ≠ 0 ∧
      (p.1 * (u ^ 2 * p.2.2.2.2 + p.2.2.2.1) - 2 * u ^ 2 * p.2.1 * p.2.2.1) ≠ 0 }
  have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hfixed_mk : ∀ a b c d e : F, ∀ i j : Fin 3,
      (t i : F) * mkPart12Matrix u a b c d e i j =
        mkPart12Matrix u a b c d e (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) * (t j : F) ^ 2 := by
    intro a b c d e i j; fin_cases i <;> fin_cases j
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs0, hs1, hs2, ht0_val, ht2_val]
      dsimp [mkPart12Matrix, u]; simp only [inv_pow]; field_simp [hu]
  have hdecomp : ∀ A : GL (Fin 3) F, A ∈ S →
      A.val = mkPart12Matrix u (A.val 0 0) (A.val 0 2) (A.val 2 0) (A.val 2 1) (A.val 2 2) := by
    intro A hA; rw [mem_fixedBy_monomialElem_iff, permOfPartition_part12] at hA
    have h01 : A.val 0 1 = u ^ 2 * A.val 0 2 := by
      have h := hA 0 1; simp only [ht0_val, hs0, hs1, one_mul] at h; simpa [u, mul_comm] using h
    have h10 : A.val 1 0 = u⁻¹ * A.val 2 0 := by
      have h := hA 1 0; simp only [ht0_val, hs1, hs0, one_pow, mul_one] at h
      exact mul_left_cancel₀ hu (by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]; exact h)
    have h11 : A.val 1 1 = u * A.val 2 2 := by
      have h := hA 1 1; simp only [hs1] at h
      exact mul_left_cancel₀ hu (by dsimp [u]; linear_combination h)
    have h12' : A.val 1 2 = u⁻¹ ^ 3 * A.val 2 1 := by
      have h := hA 1 2; simp only [hs1, hs2, ht2_val] at h
      exact mul_left_cancel₀ hu (by dsimp [u]; field_simp [hu] at h ⊢; linear_combination h)
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [mkPart12Matrix] <;>
      first | rfl | exact h01 | exact h10 | exact h11 | exact h12'
  let eS : P5 ≃ S :=
    { toFun := fun ⟨⟨a, b, c, d, e⟩, hp⟩ ↦
        have hdet : (mkPart12Matrix u a b c d e).det ≠ 0 := fun hz ↦ by
          have hmul := det_mkPart12Matrix hu a b c d e; rw [hz, mul_zero] at hmul
          exact mul_ne_zero (neg_ne_zero.mpr hp.1) hp.2 hmul.symm
        ⟨glOfDetNeZero (mkPart12Matrix u a b c d e) hdet, by
          rw [mem_fixedBy_monomialElem_iff, permOfPartition_part12]; exact hfixed_mk a b c d e⟩
      invFun := fun ⟨A, hA⟩ ↦
        ⟨⟨A.val 0 0, A.val 0 2, A.val 2 0, A.val 2 1, A.val 2 2⟩, by
          have hdet : A.val.det ≠ 0 := gl_val_det_ne_zero A; rw [hdecomp A hA] at hdet
          have hmul : u ^ 3 * (mkPart12Matrix u (A.val 0 0) (A.val 0 2) (A.val 2 0)
              (A.val 2 1) (A.val 2 2)).det ≠ 0 := mul_ne_zero (pow_ne_zero 3 hu) hdet
          rw [det_mkPart12Matrix hu] at hmul
          exact ⟨neg_ne_zero.mp (left_ne_zero_of_mul hmul), right_ne_zero_of_mul hmul⟩⟩
      left_inv := fun ⟨⟨a, b, c, d, e⟩, _⟩ ↦ by ext <;> rfl
      right_inv := fun ⟨A, hA⟩ ↦ by
        ext i j; exact (congrFun (congrFun (hdecomp A hA) i) j).symm }
  rw [Nat.card_congr eS.symm]
  split_ifs with hchar
  · have htwo : (2 : F) = 0 := by
      have h := ringChar.spec F 2; rw [hchar] at h; exact mod_cast h.mpr dvd_rfl
    let eChar2 : (Fˣ × F × F × Fˣ × F) ≃ P5 :=
      { toFun := fun ⟨a, b, c, x, e⟩ ↦
          ⟨⟨(a : F), b, c, (x : F) + u ^ 2 * e, e⟩, by
            dsimp only; rw [add_sub_cancel_right]
            have hsum : u ^ 2 * e + ((x : F) + u ^ 2 * e) = (x : F) := by
              calc u ^ 2 * e + ((x : F) + u ^ 2 * e) = (x : F) + (2 : F) * (u ^ 2 * e) := by ring
                _ = (x : F) := by rw [htwo, zero_mul, add_zero]
            rw [hsum, htwo]; simp [a.ne_zero, x.ne_zero]⟩
        invFun := fun ⟨⟨a, b, c, d, e⟩, hp⟩ ↦
          have ha : a ≠ 0 := fun ha0 ↦ hp.2 (by dsimp only at hp ⊢; rw [ha0, htwo]; ring)
          ⟨Units.mk0 a ha, b, c, Units.mk0 (d - u ^ 2 * e) hp.1, e⟩
        left_inv := fun ⟨a, b, c, x, e⟩ ↦ by ext <;> simp
        right_inv := fun ⟨⟨a, b, c, d, e⟩, _⟩ ↦ by ext <;> simp }
    rw [Nat.card_congr eChar2.symm]
    simp only [Nat.card_prod, nat_card_units_eq, Nat.card_eq_fintype_card]; ring
  · have htwo : (2 : F) ≠ 0 := fun h0' ↦ by
      have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h0')
      have := Nat.le_of_dvd (by decide) hdvd
      have := (ringChar_prime_and_dvd_card F).1.two_le; omega
    have h2u : 2 * u ^ 2 ≠ 0 := mul_ne_zero htwo (pow_ne_zero 2 hu)
    let eOdd : (Fˣ × GL (Fin 2) F) ≃ P5 :=
      { toFun := fun ⟨x, B⟩ ↦
          ⟨⟨B.val 0 0, B.val 0 1 * (2 * u ^ 2)⁻¹, B.val 1 0,
              (B.val 1 1 + (x : F)) * 2⁻¹, (B.val 1 1 - (x : F)) * (2 * u ^ 2)⁻¹⟩, by
            have hd1 : (B.val 1 1 + (x : F)) * 2⁻¹ -
                u ^ 2 * ((B.val 1 1 - (x : F)) * (2 * u ^ 2)⁻¹) = (x : F) := by
              field_simp [htwo, hu]; ring
            have hd2 : u ^ 2 * ((B.val 1 1 - (x : F)) * (2 * u ^ 2)⁻¹) +
                (B.val 1 1 + (x : F)) * 2⁻¹ = B.val 1 1 := by field_simp [htwo, hu]; ring
            have hd3 : 2 * u ^ 2 * (B.val 0 1 * (2 * u ^ 2)⁻¹) = B.val 0 1 := by field_simp [h2u]
            dsimp only; rw [hd1, hd2]
            have hdetB : B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 ≠ 0 := by
              rw [← Matrix.det_fin_two]; exact gl_val_det_ne_zero B
            refine ⟨x.ne_zero, ?_⟩; convert hdetB using 1; linear_combination -B.val 1 0 * hd3⟩
        invFun := fun ⟨⟨a, b, c, d, e⟩, hp⟩ ↦
          ⟨Units.mk0 (d - u ^ 2 * e) hp.1, glOfDetNeZero !![a, 2 * u ^ 2 * b; c, u ^ 2 * e + d]
            (by rw [Matrix.det_fin_two]; exact hp.2)⟩
        left_inv := fun ⟨x, B⟩ ↦ by
          ext
          · dsimp only [Units.val_mk0]; field_simp [htwo, hu]; ring
          · rename_i i j; fin_cases i <;> fin_cases j <;> dsimp only [glOfDetNeZero_val]
            · rfl
            · dsimp; field_simp [htwo, hu]
            · rfl
            · dsimp; field_simp [htwo, hu]; ring
        right_inv := fun ⟨⟨a, b, c, d, e⟩, _⟩ ↦ by
          ext <;> dsimp only [Units.val_mk0, glOfDetNeZero_val]
          · rfl
          · dsimp; field_simp [htwo, hu]
          · rfl
          · dsimp; field_simp [htwo]; ring
          · dsimp; field_simp [htwo, hu]; ring }
    rw [Nat.card_congr eOdd.symm, Nat.card_prod, nat_card_units_eq, Matrix.card_GL_field,
      Fin.prod_univ_two]; simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    have hq : 1 < Fintype.card F := card_gt_one F
    have hle1 : 1 ≤ Fintype.card F := by omega
    have hle2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hle1
    have hle3 : Fintype.card F ≤ Fintype.card F ^ 2 :=
      Nat.le_of_lt (by simpa using Nat.pow_lt_pow_right hq (by decide : 1 < 2))
    zify [hle1, hle2, hle3]; ring

/-- Support characterization for `b({1, 2}, t)`: nonzero iff `t 0 = 1 ∧ t 1 * t 2 = 1`. -/
theorem fixedMatrixCount_part12_ne_zero_iff {F : Type u} [Field F] [Finite F] (t : Fin 3 → Fˣ) :
    fixedMatrixCount F part12 t ≠ 0 ↔ t 0 = 1 ∧ t 1 * t 2 = 1 := by
  let _ := Fintype.ofFinite F
  refine ⟨fun hne ↦ by_contra fun hn ↦ hne (fixedMatrixCount_part12_eq_zero_of_not_cond hn), ?_⟩
  rintro ⟨h0, h12⟩; have hq : 1 < Fintype.card F := card_gt_one F
  rw [fixedMatrixCount_part12_of_cond h0 h12]; split_ifs
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega))

/-- Closed-form Burnside contribution `B({1, 2})` over a finite field `F`:
`q^3 (q - 1)^3 / 2` in characteristic `2` and `q (q - 1)^4 (q + 1) / 2` otherwise. -/
theorem partitionContribution_part12 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part12 =
      let q : ℚ := Fintype.card F
      if ringChar F = 2 then q ^ 3 * (q - 1) ^ 3 / 2
      else q * (q - 1) ^ 4 * (q + 1) / 2 := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part12]
  let S : Finset (Fin 3 → Fˣ) := Finset.univ.filter fun t : Fin 3 → Fˣ ↦ t 0 = 1 ∧ t 1 * t 2 = 1
  have himg : S = (Finset.univ : Finset Fˣ).image (fun u : Fˣ ↦ ![1, u, u⁻¹]) := by
    ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨h0, h12⟩ ↦ ⟨t 1, funext fun i ↦ ?_⟩, fun ⟨u, hu⟩ ↦ hu ▸ ⟨rfl, mul_inv_cancel u⟩⟩
    fin_cases i
    · exact h0.symm
    · rfl
    · change (t 1)⁻¹ = t 2; exact inv_eq_of_mul_eq_one_right h12
  have hinj : Function.Injective (fun u : Fˣ ↦ (![1, u, u⁻¹] : Fin 3 → Fˣ)) :=
    fun _ _ h ↦ congrFun h 1
  have hcardS : S.card = Fintype.card F - 1 := by
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nat_card_units_eq]
  have hsupp : ∑ t : Fin 3 → Fˣ, (fixedMatrixCount F part12 t : ℚ) =
      ∑ t ∈ S, (fixedMatrixCount F part12 t : ℚ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [fixedMatrixCount_part12_eq_zero_of_not_cond hnot, Nat.cast_zero]
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt (card_gt_one F)
  let c : ℕ := if ringChar F = 2 then Fintype.card F ^ 3 * (Fintype.card F - 1) ^ 2
    else Fintype.card F * (Fintype.card F - 1) ^ 3 * (Fintype.card F + 1)
  have heq : ∀ t ∈ S, (fixedMatrixCount F part12 t : ℚ) = (c : ℚ) := fun t ht ↦ by
    obtain ⟨h0, h12⟩ := (Finset.mem_filter.mp ht).2
    rw [fixedMatrixCount_part12_of_cond h0 h12]
  rw [hsupp, Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hcardS]
  dsimp only [c]; split_ifs <;> simp [Nat.cast_sub hq1] <;> ring

/-! ### 5. Subsection 5.3: The case `μ = {3}` -/

/-- Whenever `t 0 * t 1 * t 2 ≠ 1`, the fixed-matrix count `b({3}, t)` vanishes. -/
theorem fixedMatrixCount_part3_eq_zero_of_prod_ne_one {F : Type u} [Field F]
    {t : Fin 3 → Fˣ} (ht : t 0 * t 1 * t 2 ≠ 1) :
    fixedMatrixCount F part3 t = 0 := by
  rw [fixedMatrixCount_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨A, hA⟩ ↦ ?_⟩)
  rw [mem_fixedBy_monomialElem_iff, permOfPartition_part3] at hA
  have hdet : A.val.det ≠ 0 := gl_val_det_ne_zero A
  let M := A.val; let u₀ : F := t 0; let u₁ : F := t 1; let u₂ : F := t 2
  have hw_nz : (u₀ * u₁ * u₂) * (u₀ * u₁ * u₂ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (t 0).ne_zero (t 1).ne_zero) (t 2).ne_zero) fun hs ↦
      ht (Units.ext (by simpa [u₀, u₁, u₂] using sub_eq_zero.mp hs))
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have h20 : M 2 0 = 0 := by
    have e0 : u₂ * M 2 0 = M 0 1 * u₀ ^ 2 := by simpa [M, u₀, u₂, hr2, hr0] using hA 2 0
    have e1 : u₀ * M 0 1 = M 1 2 * u₁ ^ 2 := by simpa [M, u₀, u₁, hr0, hr1] using hA 0 1
    have e2 : u₁ * M 1 2 = M 2 0 * u₂ ^ 2 := by simpa [M, u₁, u₂, hr1, hr2] using hA 1 2
    exact (mul_eq_zero.mp (show (u₀ * u₁ * u₂) * (u₀ * u₁ * u₂ - 1) * M 2 0 = 0 by
      linear_combination -u₀ * u₁ * e0 - u₀ ^ 2 * u₁ * e1 - u₀ ^ 2 * u₁ ^ 2 * e2)).resolve_left
      hw_nz
  have h21 : M 2 1 = 0 := by
    have e0 : u₂ * M 2 1 = M 0 2 * u₁ ^ 2 := by simpa [M, u₁, u₂, hr2, hr1] using hA 2 1
    have e1 : u₀ * M 0 2 = M 1 0 * u₂ ^ 2 := by simpa [M, u₀, u₂, hr0, hr2] using hA 0 2
    have e2 : u₁ * M 1 0 = M 2 1 * u₀ ^ 2 := by simpa [M, u₀, u₁, hr1, hr0] using hA 1 0
    exact (mul_eq_zero.mp (show (u₀ * u₁ * u₂) * (u₀ * u₁ * u₂ - 1) * M 2 1 = 0 by
      linear_combination -u₀ * u₁ * e0 - u₁ ^ 3 * e1 - u₁ ^ 2 * u₂ ^ 2 * e2)).resolve_left hw_nz
  have h22 : M 2 2 = 0 := by
    have e0 : u₂ * M 2 2 = M 0 0 * u₂ ^ 2 := by simpa [M, u₂, hr2] using hA 2 2
    have e1 : u₀ * M 0 0 = M 1 1 * u₀ ^ 2 := by simpa [M, u₀, hr0] using hA 0 0
    have e2 : u₁ * M 1 1 = M 2 2 * u₁ ^ 2 := by simpa [M, u₁, hr1] using hA 1 1
    exact (mul_eq_zero.mp (show (u₀ * u₁ * u₂) * (u₀ * u₁ * u₂ - 1) * M 2 2 = 0 by
      linear_combination -u₀ * u₁ * e0 - u₁ * u₂ ^ 2 * e1 - u₀ ^ 2 * u₂ ^ 2 * e2)).resolve_left
      hw_nz
  exact hdet (by change M.det = 0; rw [Matrix.det_fin_three, h20, h21, h22]; ring)

/-- Bijection between matrices in `GL_3(F)` fixed by `part3` and `t` (`t 0 * t 1 * t 2 = 1`) and
invertible `3 × 3` row-circulant matrices over `F`. -/
noncomputable def fixedByPart3EquivRowCirculant {F : Type u} [Field F] {t : Fin 3 → Fˣ}
    (ht : t 0 * t 1 * t 2 = 1) :
    MulAction.fixedBy (GL (Fin 3) F) (MulOpposite.op (monomialElem (permOfPartition part3) t)) ≃
      { a : Fin 3 → F // IsUnit (Matrix.rowCirculant a) } := by
  let r : Fin 3 → Fˣ := fun i ↦ match i.val with | 0 => (t 0 * t 1)⁻¹ | 1 => (t 1)⁻¹ | _ => 1
  let c : Fin 3 → Fˣ := fun j ↦
    match j.val with | 0 => 1 | 1 => (t 0 ^ 2)⁻¹ | _ => ((t 0 * t 1) ^ 2)⁻¹
  let L : GL (Fin 3) F := diagGL 3 F r * permGL 3 F (finRotate 3)⁻¹
  let R : GL (Fin 3) F := diagGL 3 F c
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have ht2 : (t 2 : F) = ((t 0 : F) * (t 1 : F))⁻¹ := by
    simpa [Units.val_inv_eq_inv_val] using congrArg Units.val (eq_inv_of_mul_eq_one_right ht)
  have h0_nz : (t 0 : F) ≠ 0 := (t 0).ne_zero; have h1_nz : (t 1 : F) ≠ 0 := (t 1).ne_zero
  have hr_rel : ∀ i : Fin 3, (t i : F) * (r i : F) = (r (finRotate 3 i) : F) := fun i ↦ by
    fin_cases i
    · change (t 0 : F) * (r 0 : F) = (r (finRotate 3 0) : F); rw [hr0]; dsimp [r]
      simp only [Units.val_inv_eq_inv_val, Units.val_mul]; field_simp [h0_nz, h1_nz]
    · change (t 1 : F) * (r 1 : F) = (r (finRotate 3 1) : F); rw [hr1]; dsimp [r]
      simp only [Units.val_inv_eq_inv_val, Units.val_one]; field_simp [h1_nz]
    · change (t 2 : F) * (r 2 : F) = (r (finRotate 3 2) : F); rw [hr2]; dsimp [r]
      simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_one, ht2]; ring
  have hc_rel : ∀ j : Fin 3, (c j : F) = (c (finRotate 3 j) : F) * (t j : F) ^ 2 := fun j ↦ by
    fin_cases j
    · change (c 0 : F) = (c (finRotate 3 0) : F) * (t 0 : F) ^ 2; rw [hr0]; dsimp [c]
      simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one]
      field_simp [h0_nz]
    · change (c 1 : F) = (c (finRotate 3 1) : F) * (t 1 : F) ^ 2; rw [hr1]; dsimp [c]
      simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mul]
      field_simp [h0_nz, h1_nz]
    · change (c 2 : F) = (c (finRotate 3 2) : F) * (t 2 : F) ^ 2; rw [hr2]; dsimp [c]
      simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_one, ht2]; field_simp [h0_nz, h1_nz]
  have hL_apply : ∀ (M : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3),
      (L.val * M * R.val) i j = (r i : F) * M (finRotate 3 i) j * (c j : F) := fun M i j ↦ by
    dsimp only [L, R]
    rw [Units.val_mul, diagGL_val, permGL_val, diagGL_val, mul_diagMatrixOfUnits_apply,
      Matrix.mul_assoc, diagMatrixOfUnits_mul_apply, permMatrix_mul_apply, inv_inv]
  have hrot_sub : ∀ i j : Fin 3,
      finRotate 3 j - finRotate 3 (finRotate 3 i) = j - finRotate 3 i := by decide
  have hcirc_of_shift : ∀ M : Matrix (Fin 3) (Fin 3) F,
      (∀ i j : Fin 3, M (finRotate 3 i) j = M (finRotate 3 (finRotate 3 i)) (finRotate 3 j)) →
      M = Matrix.rowCirculant (fun j ↦ M 0 j) := fun M hshift ↦ by
    have hs0 : ∀ j : Fin 3, M 1 j = M 2 (finRotate 3 j) := fun j ↦ by
      simpa [hr0, hr1] using hshift 0 j
    have hs2 : ∀ j : Fin 3, M 0 j = M 1 (finRotate 3 j) := fun j ↦ by
      simpa [hr2, hr0] using hshift 2 j
    ext i j; rw [Matrix.rowCirculant_apply]; fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · change M 1 0 = M 0 2; rw [hs2 2, hr2]
    · change M 1 1 = M 0 0; rw [hs2 0, hr0]
    · change M 1 2 = M 0 1; rw [hs2 1, hr1]
    · change M 2 0 = M 0 1; rw [hs2 1, hr1, hs0 2, hr2]
    · change M 2 1 = M 0 2; rw [hs2 2, hr2, hs0 0, hr0]
    · change M 2 2 = M 0 0; rw [hs2 0, hr0, hs0 1, hr1]
  have hB_circ : ∀ A : GL (Fin 3) F,
      A ∈ MulAction.fixedBy (GL (Fin 3) F)
        (MulOpposite.op (monomialElem (permOfPartition part3) t)) →
      (L⁻¹ * A * R⁻¹).val = Matrix.rowCirculant (fun j ↦ (L⁻¹ * A * R⁻¹).val 0 j) := by
    intro A hA; rw [mem_fixedBy_monomialElem_iff, permOfPartition_part3] at hA
    let B : GL (Fin 3) F := L⁻¹ * A * R⁻¹
    have hAB : A.val = L.val * B.val * R.val :=
      congrArg Units.val (show A = L * B * R by dsimp [B]; group)
    refine hcirc_of_shift B.val fun i j ↦ ?_
    have eq1 := hA i j; rw [hAB, hL_apply, hL_apply] at eq1
    have eq2 : (r (finRotate 3 i) : F) * B.val (finRotate 3 i) j *
        ((c (finRotate 3 j) : F) * (t j : F) ^ 2) =
        (r (finRotate 3 i) : F) * B.val (finRotate 3 (finRotate 3 i)) (finRotate 3 j) *
        ((c (finRotate 3 j) : F) * (t j : F) ^ 2) := by
      calc (r (finRotate 3 i) : F) * B.val (finRotate 3 i) j *
            ((c (finRotate 3 j) : F) * (t j : F) ^ 2)
          = ((t i : F) * (r i : F)) * B.val (finRotate 3 i) j * (c j : F) := by
            rw [hr_rel i, ← hc_rel j]
        _ = (r (finRotate 3 i) : F) * B.val (finRotate 3 (finRotate 3 i)) (finRotate 3 j) *
            ((c (finRotate 3 j) : F) * (t j : F) ^ 2) := by linear_combination eq1
    exact mul_left_cancel₀ (r _).ne_zero
      (mul_right_cancel₀ (mul_ne_zero (c _).ne_zero (pow_ne_zero 2 (t j).ne_zero)) eq2)
  exact
    { toFun := fun ⟨A, hA⟩ ↦
        ⟨fun j ↦ (L⁻¹ * A * R⁻¹).val 0 j, hB_circ A hA ▸ (L⁻¹ * A * R⁻¹).isUnit⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨L * ha.unit * R, by
          rw [mem_fixedBy_monomialElem_iff, permOfPartition_part3]; intro i j
          change (t i : F) * (L.val * ha.unit.val * R.val) i j =
            (L.val * ha.unit.val * R.val) (finRotate 3 i) (finRotate 3 j) * (t j : F) ^ 2
          rw [hL_apply, hL_apply, IsUnit.unit_spec ha, Matrix.rowCirculant_apply,
            Matrix.rowCirculant_apply, hrot_sub]
          calc (t i : F) * ((r i : F) * a (j - finRotate 3 i) * (c j : F))
              = ((t i : F) * (r i : F)) * a (j - finRotate 3 i) * (c j : F) := by ring
            _ = (r (finRotate 3 i) : F) * a (j - finRotate 3 i) *
                ((c (finRotate 3 j) : F) * (t j : F) ^ 2) := by rw [hr_rel i, ← hc_rel j]
            _ = (r (finRotate 3 i) : F) * a (j - finRotate 3 i) *
                (c (finRotate 3 j) : F) * (t j : F) ^ 2 := by ring⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        ext1; dsimp only
        have hunit : ∀ ha : IsUnit (Matrix.rowCirculant fun j ↦ (L⁻¹ * A * R⁻¹).val 0 j),
            ha.unit = L⁻¹ * A * R⁻¹ := fun ha ↦
          Units.ext ((IsUnit.unit_spec ha).trans (hB_circ A hA).symm)
        rw [hunit]; group
      right_inv := fun ⟨a, ha⟩ ↦ by
        ext j; have hsimp : L⁻¹ * (L * ha.unit * R) * R⁻¹ = ha.unit := by group
        change (L⁻¹ * (L * ha.unit * R) * R⁻¹).val 0 j = a j
        rw [hsimp, IsUnit.unit_spec ha, Matrix.rowCirculant_row_zero] }

/-- Over a field of characteristic `3`, a `3 × 3` row-circulant matrix `Matrix.rowCirculant a` is
invertible if and only if `a 0 + a 1 + a 2 ≠ 0`. -/
theorem isUnit_rowCirculant_fin3_iff_char_three {F : Type u} [Field F]
    (hchar : ringChar F = 3) (a : Fin 3 → F) :
    IsUnit (Matrix.rowCirculant a) ↔ a 0 + a 1 + a 2 ≠ 0 := by
  have : CharP F 3 := hchar ▸ ringChar.charP F
  simpa [Fin.sum_univ_three, add_assoc] using
    Matrix.isUnit_rowCirculant_iff_sum_ne_zero_of_charP_prime_pow
      (K := F) (p := 3) (by decide : Nat.Prime 3) (s := 1) a

private lemma no_root_X_sq_add_X_add_one {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 3) (hdvd : ¬ 3 ∣ (Fintype.card F - 1)) (r : F) :
    r ^ 2 + r + 1 ≠ 0 := fun hr ↦ by
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
  have hr1 : r ≠ 1 := fun h1 ↦ by
    rw [h1] at hr; norm_num at hr; exact three_ne_zero_of_ringChar_ne_three hchar hr
  let u : Fˣ := Units.mk0 r hr0
  have hu3 : u ^ 3 = 1 := Units.ext <| by
    simp only [Units.val_pow_eq_pow_val, Units.val_one]; dsimp [u]
    linear_combination (r - 1) * hr
  have hord : orderOf u = 3 := (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)).mpr
    ⟨hu3, fun h ↦ hr1 (congrArg Units.val h)⟩
  have hcard : Nat.card { v : Fˣ // orderOf v = 3 } ≠ 0 := by
    have : Nonempty { v : Fˣ // orderOf v = 3 } := ⟨⟨u, hord⟩⟩
    let _ := Fintype.ofFinite { v : Fˣ // orderOf v = 3 }
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
  rw [nat_card_orderOf_units_prime F (by decide : Nat.Prime 3)] at hcard; simp [hdvd] at hcard

/-- Over a finite field `F` with `ringChar F ≠ 3` and `¬ 3 ∣ (Fintype.card F - 1)`, the cyclotomic
polynomial `X^2 + X + 1` is irreducible in `F[X]`. -/
theorem irreducible_X_sq_add_X_add_one_of_not_dvd {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 3) (hdvd : ¬ 3 ∣ (Fintype.card F - 1)) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : F[X]) := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : F[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun r hr ↦ ?_
  rw [Polynomial.IsRoot.def] at hr
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hr
  exact no_root_X_sq_add_X_add_one hchar hdvd r hr

/-- Over a finite field `F` with `ringChar F ≠ 3` and `¬ 3 ∣ (Fintype.card F - 1)`,
`Matrix.rowCirculant a` is invertible iff `a 0 + a 1 + a 2 ≠ 0` and `a` is not constant. -/
theorem isUnit_rowCirculant_fin3_iff_of_not_dvd {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 3) (hdvd : ¬ 3 ∣ (Fintype.card F - 1)) (a : Fin 3 → F) :
    IsUnit (Matrix.rowCirculant a) ↔ a 0 + a 1 + a 2 ≠ 0 ∧ ¬ (a 0 = a 1 ∧ a 1 = a 2) := by
  rw [Matrix.isUnit_rowCirculant_iff_isCoprime]
  set g : F[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hfac : (Polynomial.X ^ 3 - 1 : F[X]) = (Polynomial.X - Polynomial.C 1) * g := by
    dsimp [g]; simp only [map_one]; ring
  rw [hfac, IsCoprime.mul_right_iff, isCoprime_comm,
    (Polynomial.irreducible_X_sub_C (1 : F)).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def, Matrix.circulantPoly_eval_one, Fin.sum_univ_three,
    isCoprime_comm, (irreducible_X_sq_add_X_add_one_of_not_dvd hchar hdvd).coprime_iff_not_dvd]
  refine and_congr_right fun _ ↦ not_congr ?_
  set rem : F[X] := Polynomial.C (a 0 - a 2) + Polynomial.C (a 1 - a 2) * Polynomial.X
  have hdecomp : Matrix.circulantPoly a = g * Polynomial.C (a 2) + rem := by
    rw [Matrix.circulantPoly_def, Fin.sum_univ_three]
    dsimp [g, rem]; simp only [pow_zero, pow_one, map_sub]; ring
  rw [hdecomp, dvd_add_right (dvd_mul_right g _)]
  constructor
  · intro hgdvd
    have hrem0 : rem = 0 := by
      by_contra hnz; have := Polynomial.natDegree_le_of_dvd hgdvd hnz
      have : g.natDegree = 2 := by dsimp [g]; compute_degree!
      have : rem.natDegree ≤ 1 := by dsimp [rem]; compute_degree!
      omega
    have hc0 : a 0 - a 2 = 0 := by simpa [rem] using congrArg (fun f : F[X] ↦ f.coeff 0) hrem0
    have hc1 : a 1 - a 2 = 0 := by simpa [rem] using congrArg (fun f : F[X] ↦ f.coeff 1) hrem0
    exact ⟨(sub_eq_zero.mp hc0).trans (sub_eq_zero.mp hc1).symm, sub_eq_zero.mp hc1⟩
  · rintro ⟨h01, h12⟩
    have hrem0 : rem = 0 := by dsimp [rem]; rw [h01, h12, sub_self, map_zero]; simp
    rw [hrem0]; exact dvd_zero g

private lemma nat_card_sum_fin3_ne_zero (F : Type u) [Field F] [Fintype F] :
    Nat.card { a : Fin 3 → F // a 0 + a 1 + a 2 ≠ 0 } =
      Fintype.card F ^ 2 * (Fintype.card F - 1) := by
  let e : (Fˣ × F × F) ≃ { a : Fin 3 → F // a 0 + a 1 + a 2 ≠ 0 } :=
    { toFun := fun ⟨u, x₁, x₂⟩ ↦ ⟨![(u : F) - x₁ - x₂, x₁, x₂], by
        have h : ((u : F) - x₁ - x₂) + x₁ + x₂ = (u : F) := by ring
        dsimp; rw [h]; exact u.ne_zero⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨Units.mk0 (a 0 + a 1 + a 2) ha, a 1, a 2⟩
      left_inv := fun ⟨u, x₁, x₂⟩ ↦ by
        ext
        · simp only [Units.val_mk0]; dsimp; ring
        · rfl
        · rfl
      right_inv := fun ⟨a, _⟩ ↦ by
        ext i; fin_cases i
        · dsimp; ring
        · rfl
        · rfl }
  rw [Nat.card_congr e.symm, Nat.card_prod, Nat.card_prod, nat_card_units_eq,
    Nat.card_eq_fintype_card]; ring

/-- Number of invertible `3 × 3` row-circulant matrices over a finite field `F` across all
characteristic and divisibility regimes. -/
theorem card_isUnit_rowCirculant_fin3 (F : Type u) [Field F] [Fintype F] :
    Nat.card { a : Fin 3 → F // IsUnit (Matrix.rowCirculant a) } =
      let q := Fintype.card F
      if ringChar F = 3 then q ^ 2 * (q - 1)
      else if 3 ∣ (q - 1) then (q - 1) ^ 3
      else (q - 1) ^ 2 * (q + 1) := by
  dsimp only; split_ifs with hchar hdvd
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (isUnit_rowCirculant_fin3_iff_char_three hchar)),
      nat_card_sum_fin3_ne_zero]
  · have h3_nz : (3 : F) ≠ 0 := three_ne_zero_of_ringChar_ne_three hchar
    have hne : Nonempty { u : Fˣ // orderOf u = 3 } := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have hc := nat_card_orderOf_units_prime F (by decide : Nat.Prime 3)
      rw [Nat.card_eq_zero.mpr (Or.inl hempty)] at hc; simp [hdvd] at hc
    obtain ⟨⟨u, hu⟩⟩ := hne
    have hε : IsPrimitiveRoot (u : F) 3 := (isPrimitiveRoot_coe_units_iff_orderOf u 3).mpr hu
    obtain ⟨hu3, hu1⟩ := (orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)).mp hu
    let ε : F := u; have hε0 : ε ≠ 0 := u.ne_zero
    have hε1 : 1 - ε ≠ 0 := fun hs ↦ hu1 (Units.ext (sub_eq_zero.mp hs).symm)
    have hε3 : ε ^ 3 = 1 := by simpa [ε, Units.val_pow_eq_pow_val] using congrArg Units.val hu3
    have hε_poly : ε ^ 2 + ε + 1 = 0 :=
      (mul_eq_zero.mp (show (ε - 1) * (ε ^ 2 + ε + 1) = 0 by
        linear_combination hε3)).resolve_left fun hs ↦ hu1 (Units.ext (sub_eq_zero.mp hs))
    let Φ : (Fin 3 → F) → (Fin 3 → F) := fun a j ↦ (Matrix.circulantPoly a).eval (ε ^ (j : ℕ))
    have hε4 : (ε ^ 2) ^ 2 = ε := by
      calc (ε ^ 2) ^ 2 = ε ^ 3 * ε := by ring
        _ = ε := by rw [hε3, one_mul]
    have hΦ_eval : ∀ a : Fin 3 → F, Φ a 0 = a 0 + a 1 + a 2 ∧
        Φ a 1 = a 0 + a 1 * ε + a 2 * ε ^ 2 ∧ Φ a 2 = a 0 + a 1 * ε ^ 2 + a 2 * ε := fun a ↦ by
      simp [Φ, Matrix.eval_circulantPoly, Fin.sum_univ_three, hε4]
    have hinj : Function.Injective Φ := fun a b hab ↦ by
      obtain ⟨ha0, ha1, ha2⟩ := hΦ_eval a; obtain ⟨hb0, hb1, hb2⟩ := hΦ_eval b
      have e0 : (a 0 - b 0) + (a 1 - b 1) + (a 2 - b 2) = 0 := by
        have h := congrFun hab 0; rw [ha0, hb0] at h; linear_combination h
      have e1 : (a 0 - b 0) + (a 1 - b 1) * ε + (a 2 - b 2) * ε ^ 2 = 0 := by
        have h := congrFun hab 1; rw [ha1, hb1] at h; linear_combination h
      have e2 : (a 0 - b 0) + (a 1 - b 1) * ε ^ 2 + (a 2 - b 2) * ε = 0 := by
        have h := congrFun hab 2; rw [ha2, hb2] at h; linear_combination h
      have hd0 : a 0 - b 0 = 0 := mul_left_cancel₀ h3_nz (by
        linear_combination e0 + e1 + e2 - ((a 1 - b 1) + (a 2 - b 2)) * hε_poly)
      have hd1 : a 1 - b 1 = 0 := mul_left_cancel₀ (mul_ne_zero hε0 hε1) (by
        linear_combination e1 - ε ^ 2 * e0 - (1 - ε ^ 2) * hd0)
      have hd2 : a 2 - b 2 = 0 := by linear_combination e0 - hd0 - hd1
      funext j; fin_cases j
      · exact sub_eq_zero.mp hd0
      · exact sub_eq_zero.mp hd1
      · exact sub_eq_zero.mp hd2
    let eΦ : (Fin 3 → F) ≃ (Fin 3 → F) :=
      Equiv.ofBijective Φ (Finite.injective_iff_bijective.mp hinj)
    have hisUnit_iff : ∀ a : Fin 3 → F,
        IsUnit (Matrix.rowCirculant a) ↔ ∀ j : Fin 3, eΦ a j ≠ 0 := fun a ↦ by
      have hdet_iff : IsUnit (Matrix.rowCirculant a) ↔ (Matrix.rowCirculant a).det ≠ 0 := by
        rw [Matrix.isUnit_rowCirculant_iff_isCoprime]
        exact ⟨fun hc hz ↦ (Matrix.det_rowCirculant_eq_zero_iff_not_isCoprime a).mp hz hc,
          fun hnz ↦ by_contra fun hnc ↦
            hnz ((Matrix.det_rowCirculant_eq_zero_iff_not_isCoprime a).mpr hnc)⟩
      rw [hdet_iff, Matrix.det_rowCirculant_eq_prod_eval hε a, Finset.prod_ne_zero_iff]
      exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩
    let eUnits : { v : Fin 3 → F // ∀ j : Fin 3, v j ≠ 0 } ≃ (Fin 3 → Fˣ) :=
      { toFun := fun ⟨v, hv⟩ j ↦ Units.mk0 (v j) (hv j)
        invFun := fun w ↦ ⟨fun j ↦ (w j : F), fun j ↦ (w j).ne_zero⟩
        left_inv := fun ⟨v, _⟩ ↦ by ext; rfl
        right_inv := fun w ↦ by ext; rfl }
    rw [Nat.card_congr ((Equiv.subtypeEquiv eΦ hisUnit_iff).trans eUnits), Nat.card_fun,
      nat_card_units_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  · classical
    have h3_nz : (3 : F) ≠ 0 := three_ne_zero_of_ringChar_ne_three hchar
    let Ssum : Finset (Fin 3 → F) := Finset.univ.filter fun a : Fin 3 → F ↦ a 0 + a 1 + a 2 ≠ 0
    let Sdiag : Finset (Fin 3 → F) :=
      (Finset.univ : Finset Fˣ).image (fun u : Fˣ ↦ fun _ : Fin 3 ↦ (u : F))
    have hsub : Sdiag ⊆ Ssum := fun a ha ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : (u : F) + u + u = 3 * (u : F) := by ring
      rw [this]; exact mul_ne_zero h3_nz u.ne_zero
    have hfilter_eq : Finset.univ.filter (fun a : Fin 3 → F ↦ IsUnit (Matrix.rowCirculant a)) =
        Ssum \ Sdiag := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Ssum, Sdiag,
        Finset.mem_image, isUnit_rowCirculant_fin3_iff_of_not_dvd hchar hdvd]
      refine and_congr_right fun hsum ↦ not_congr ⟨fun ⟨h01, h12⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
      · have ha0 : a 0 ≠ 0 := fun hz ↦ hsum (by rw [← h01, ← h12] at *; simp [hz])
        exact ⟨Units.mk0 (a 0) ha0, funext fun i ↦ by fin_cases i <;> simp [h01, h12]⟩
      · rw [← hu]; exact ⟨rfl, rfl⟩
    have hcard_sum : Ssum.card = Fintype.card F ^ 2 * (Fintype.card F - 1) := by
      have h := nat_card_sum_fin3_ne_zero F
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hcard_diag : Sdiag.card = Fintype.card F - 1 := by
      have hinj : Function.Injective (fun u : Fˣ ↦ fun _ : Fin 3 ↦ (u : F)) :=
        fun _ _ h ↦ Units.ext (congrFun h 0)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
        nat_card_units_eq]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter_eq, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, hcard_sum, hcard_diag]
    have hle1 : 1 ≤ Fintype.card F := Nat.le_of_lt (card_gt_one F)
    have hle2 : Fintype.card F - 1 ≤ Fintype.card F ^ 2 * (Fintype.card F - 1) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    zify [hle1, hle2]; ring

/-- Fixed-matrix count `b({3}, t)` over a finite field `F` when `t 0 * t 1 * t 2 = 1`. -/
theorem fixedMatrixCount_part3_of_prod_eq_one {F : Type u} [Field F] [Fintype F]
    {t : Fin 3 → Fˣ} (ht : t 0 * t 1 * t 2 = 1) :
    fixedMatrixCount F part3 t =
      let q := Fintype.card F
      if ringChar F = 3 then q ^ 2 * (q - 1)
      else if 3 ∣ (q - 1) then (q - 1) ^ 3
      else (q - 1) ^ 2 * (q + 1) := by
  rw [fixedMatrixCount_def, Nat.card_congr (fixedByPart3EquivRowCirculant ht),
    card_isUnit_rowCirculant_fin3]

/-- Closed-form Burnside contribution `B({3})` over a finite field `F`. -/
theorem partitionContribution_part3 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part3 =
      let q : ℚ := Fintype.card F
      if ringChar F = 3 then q ^ 2 * (q - 1) ^ 3 / 3
      else if 3 ∣ (Fintype.card F - 1) then (q - 1) ^ 5 / 3
      else (q - 1) ^ 4 * (q + 1) / 3 := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part3]
  let S : Finset (Fin 3 → Fˣ) := Finset.univ.filter fun t : Fin 3 → Fˣ ↦ t 0 * t 1 * t 2 = 1
  have himg : S = ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)).image
      (fun p : Fˣ × Fˣ ↦ ![p.1, p.2, (p.1 * p.2)⁻¹]) := by
    ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product]
    refine ⟨fun ht ↦ ⟨⟨t 0, t 1⟩, funext fun i ↦ ?_⟩,
      fun ⟨⟨u, v⟩, h⟩ ↦ h ▸ mul_inv_cancel (u * v)⟩
    fin_cases i
    · rfl
    · rfl
    · change (t 0 * t 1)⁻¹ = t 2; exact inv_eq_of_mul_eq_one_right ht
  have hinj : Function.Injective (fun p : Fˣ × Fˣ ↦ (![p.1, p.2, (p.1 * p.2)⁻¹] : Fin 3 → Fˣ)) :=
    fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)
  have hcardS : S.card = (Fintype.card F - 1) ^ 2 := by
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nat_card_units_eq, sq]
  have hsupp : ∑ t : Fin 3 → Fˣ, (fixedMatrixCount F part3 t : ℚ) =
      ∑ t ∈ S, (fixedMatrixCount F part3 t : ℚ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [fixedMatrixCount_part3_eq_zero_of_prod_ne_one hnot, Nat.cast_zero]
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt (card_gt_one F)
  have heq : ∀ t ∈ S, (fixedMatrixCount F part3 t : ℚ) =
      (Nat.card { a : Fin 3 → F // IsUnit (Matrix.rowCirculant a) } : ℚ) := fun t ht ↦ by
    rw [fixedMatrixCount_def, Nat.card_congr (fixedByPart3EquivRowCirculant
      (Finset.mem_filter.mp ht).2)]
  rw [hsupp, Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hcardS,
    card_isUnit_rowCirculant_fin3]
  dsimp only; split_ifs <;> simp [Nat.cast_sub hq1] <;> ring

/-! ### 6. Normalized dimension-`3` Burnside sum across characteristics `2`, `3`, and `> 3` -/

private lemma card_sub_one_rat_ne_zero (F : Type u) [Field F] [Fintype F] :
    ((Fintype.card F : ℚ) - 1) ≠ 0 := by
  have hq : (1 : ℚ) < Fintype.card F := by exact_mod_cast card_gt_one F
  linarith

/-- Normalized Burnside sum `(B({1, 1, 1}) + B({1, 2}) + B({3})) / (q - 1)^3` in characteristic
`2` across all four divisibility regimes of `3 ∣ (q - 1)` and `7 ∣ (q - 1)`. -/
theorem sum_partitionContribution_dim_three_char_two (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    (∑ μ : (3 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 3) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if 7 ∣ (Fintype.card F - 1) then
        if 3 ∣ (Fintype.card F - 1) then c + 3 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
        else c + 2 + q ^ 3 / 2 + (q ^ 2 - 1) / 3
      else
        if 3 ∣ (Fintype.card F - 1) then c + 1 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
        else c + q ^ 3 / 2 + (q ^ 2 - 1) / 3 := by
  have hqm1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := card_sub_one_rat_ne_zero F
  rw [sum_partition_three, partitionContribution_part111, partitionContribution_part12,
    partitionContribution_part3]
  dsimp only; simp only [hchar, Nat.reduceEqDiff, ↓reduceIte]
  split_ifs <;> field_simp [hqm1] <;> ring

/-- Normalized Burnside sum `(B({1, 1, 1}) + B({1, 2}) + B({3})) / (q - 1)^3` in characteristic
`3` across both divisibility regimes of `7 ∣ (q - 1)`. -/
theorem sum_partitionContribution_dim_three_char_three (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 3) :
    (∑ μ : (3 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 3) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if 7 ∣ (Fintype.card F - 1) then c + 2 + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3
      else c + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3 := by
  have hndvd3 := not_three_dvd_card_sub_one_of_ringChar_eq_three hchar
  have hqm1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := card_sub_one_rat_ne_zero F
  rw [sum_partition_three, partitionContribution_part111, partitionContribution_part12,
    partitionContribution_part3]
  dsimp only; simp only [hchar, Nat.reduceEqDiff, hndvd3, ↓reduceIte]
  split_ifs <;> field_simp [hqm1] <;> ring

/-- Normalized Burnside sum `(B({1, 1, 1}) + B({1, 2}) + B({3})) / (q - 1)^3` for characteristics
`p > 3` across all four divisibility regimes of `3 ∣ (q - 1)` and `7 ∣ (q - 1)`. -/
theorem sum_partitionContribution_dim_three_char_gt_three (F : Type u) [Field F] [Fintype F]
    (hchar : 3 < ringChar F) :
    (∑ μ : (3 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 3) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if 7 ∣ (Fintype.card F - 1) then
        if 3 ∣ (Fintype.card F - 1) then c + 3 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
        else c + 2 + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3
      else
        if 3 ∣ (Fintype.card F - 1) then c + 1 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
        else c + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3 := by
  obtain ⟨hne2, hne3⟩ := (three_lt_ringChar_iff F).mp hchar
  have hqm1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := card_sub_one_rat_ne_zero F
  rw [sum_partition_three, partitionContribution_part111, partitionContribution_part12,
    partitionContribution_part3]
  dsimp only; simp only [hne2, hne3, ↓reduceIte]
  split_ifs <;> field_simp [hqm1] <;> ring

/-- Closed-form normalized Burnside sum `(B({1, 1, 1}) + B({1, 2}) + B({3})) / (q - 1)^3` over any
finite field `F` across characteristics `p = 2`, `p = 3`, and `p > 3`. -/
theorem sum_partitionContribution_dim_three (F : Type u) [Field F] [Fintype F] :
    (∑ μ : (3 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 3) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if ringChar F = 2 then
        if 7 ∣ (Fintype.card F - 1) then
          if 3 ∣ (Fintype.card F - 1) then c + 3 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
          else c + 2 + q ^ 3 / 2 + (q ^ 2 - 1) / 3
        else
          if 3 ∣ (Fintype.card F - 1) then c + 1 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
          else c + q ^ 3 / 2 + (q ^ 2 - 1) / 3
      else if ringChar F = 3 then
        if 7 ∣ (Fintype.card F - 1) then c + 2 + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3
        else c + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3
      else
        if 7 ∣ (Fintype.card F - 1) then
          if 3 ∣ (Fintype.card F - 1) then c + 3 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
          else c + 2 + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3
        else
          if 3 ∣ (Fintype.card F - 1) then c + 1 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
          else c + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3 := by
  rcases ringChar_trichotomy F with h2 | h3 | hgt
  · have h := sum_partitionContribution_dim_three_char_two F h2
    dsimp only at h ⊢; simpa [h2] using h
  · have h := sum_partitionContribution_dim_three_char_three F h3
    dsimp only at h ⊢; simpa [h3] using h
  · obtain ⟨hne2, hne3⟩ := (three_lt_ringChar_iff F).mp hgt
    have h := sum_partitionContribution_dim_three_char_gt_three F hgt
    dsimp only at h ⊢; simpa [hne2, hne3] using h

end Papers.arxiv_2310_12368
