module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Daiki Haijima, "Considering
   a Classical Upper Bound on the Frobenius Number", arXiv:2312.15227 (v2),
   https://arxiv.org/abs/2312.15227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic

/-!
# Basic Definitions and Preliminary Results (`arXiv:2312.15227`, Sections 1–2)

This module formalizes the foundational conditions, geometric knapsack polytope interpretation,
and preliminary parity/Sylvester results from Sections 1 and 2 of Williams & Haijima,
*Considering a Classical Upper Bound on the Frobenius Number* (`arXiv:2312.15227`).

We use the canonical integer-valued Frobenius number `Nat.genFrobenius a 0` from
`PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius` (which agrees with
`(AddSubmonoid.closure (Set.range a)).numericalFrobenius` and with Mathlib's `FrobeniusNumber`
when non-negative).

## Main declarations

- `IsPrimitiveVec` (Eq. (1)): positivity, dimension `2 ≤ n`, and `Finset.univ.gcd a = 1`.
- `IsPairwiseCoprimeVec` (Eq. (2)): positivity, dimension `2 ≤ n`, and pairwise coprimality.
- `knapsackPolytope` and `hasIntPoint_knapsackPolytope_iff`,
  `isGreatest_noIntPoint_knapsackPolytope`: geometric characterization of $F(\mathbf{a})$ via
  integer points in $P(\mathbf{a}, b) = \{x \in \mathbb{R}_{\ge 0}^n : \mathbf{a}^\top x = b\}$.
- `isPrimitiveVec_six_ten_fifteen` and `not_isPairwiseCoprimeVec_six_ten_fifteen`:
  the Section 1 witness $\mathbf{a} = (6, 10, 15)^\top$ separating Eq. (1) from Eq. (2).
- `frobenius_pair_eq` (Eq. (3)): Sylvester's formula $F(a_1, a_2) = a_1 a_2 - a_1 - a_2
  = (a_1 - 1)(a_2 - 1) - 1$.
- `exists_odd_of_isPrimitiveVec` (Proposition 1): every primitive vector has an odd entry.
- `leastOdd`, `leastOdd_mem`, `leastOdd_odd`, `leastOdd_le` ($o_1(\mathbf{a})$).
- `leastOdd_sub_two_le_frobenius` (Proposition 2): $o_1(\mathbf{a}) - 2 \le F(\mathbf{a})$.
- `no_upper_bound_independent_of_max` (Lemma 1): no function of $(a_1, \dots, a_{n-1})$
  upper-bounds $F(\mathbf{a})$ over all ordered primitive vectors.
- `frobenius_le_sylvester_pair` (Lemma 2): $F(\mathbf{a}) \le (a_i - 1)(a_j - 1) - 1$ for any
  distinct $i \ne j$ under Eq. (2).
- `frobenius_le_sylvester_first_two` (Corollary 1): $F(\mathbf{a}) \le (a_1 - 1)(a_2 - 1) - 1$
  under Eq. (2) and $a_1 \le a_2 \le \dots \le a_n$.
-/

public section

namespace Papers.arxiv_2312_15227

open Finset

/-! ### 1. Standing Conditions (1) and (2) and Knapsack Polytope -/

/-- The general primitive-vector condition (1) from Section 1 of `arXiv:2312.15227`:
$n \ge 2$, every entry $a_i > 0$, and $\gcd(a_1, \dots, a_n) = 1$. -/
def IsPrimitiveVec {n : ℕ} (a : Fin n → ℕ) : Prop :=
  2 ≤ n ∧ (∀ i, 0 < a i) ∧ Finset.univ.gcd a = 1

/-- Definitional unfolding of `IsPrimitiveVec`. -/
theorem isPrimitiveVec_def {n : ℕ} (a : Fin n → ℕ) :
    IsPrimitiveVec a ↔ 2 ≤ n ∧ (∀ i, 0 < a i) ∧ Finset.univ.gcd a = 1 :=
  Iff.rfl

/-- Dimension bound `2 ≤ n` extracted from `IsPrimitiveVec`. -/
theorem IsPrimitiveVec.two_le {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) : 2 ≤ n :=
  ha.1

/-- Strict positivity of every entry extracted from `IsPrimitiveVec`. -/
theorem IsPrimitiveVec.pos {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) (i : Fin n) :
    0 < a i :=
  ha.2.1 i

/-- Global coprimality `Finset.univ.gcd a = 1` extracted from `IsPrimitiveVec`. -/
theorem IsPrimitiveVec.gcd_eq_one {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    Finset.univ.gcd a = 1 :=
  ha.2.2

/-- The stronger pairwise-coprime condition (2) from Section 1 of `arXiv:2312.15227`:
$n \ge 2$, every entry $a_i > 0$, and $\gcd(a_i, a_j) = 1$ for all $i \ne j$. -/
def IsPairwiseCoprimeVec {n : ℕ} (a : Fin n → ℕ) : Prop :=
  2 ≤ n ∧ (∀ i, 0 < a i) ∧ ∀ i j : Fin n, i ≠ j → Nat.Coprime (a i) (a j)

/-- Definitional unfolding of `IsPairwiseCoprimeVec`. -/
theorem isPairwiseCoprimeVec_def {n : ℕ} (a : Fin n → ℕ) :
    IsPairwiseCoprimeVec a ↔
      2 ≤ n ∧ (∀ i, 0 < a i) ∧ ∀ i j : Fin n, i ≠ j → Nat.Coprime (a i) (a j) :=
  Iff.rfl

/-- Dimension bound `2 ≤ n` extracted from `IsPairwiseCoprimeVec`. -/
theorem IsPairwiseCoprimeVec.two_le {n : ℕ} {a : Fin n → ℕ} (ha : IsPairwiseCoprimeVec a) :
    2 ≤ n :=
  ha.1

/-- Strict positivity of every entry extracted from `IsPairwiseCoprimeVec`. -/
theorem IsPairwiseCoprimeVec.pos {n : ℕ} {a : Fin n → ℕ} (ha : IsPairwiseCoprimeVec a)
    (i : Fin n) : 0 < a i :=
  ha.2.1 i

/-- Pairwise coprimality for distinct indices extracted from `IsPairwiseCoprimeVec`. -/
theorem IsPairwiseCoprimeVec.coprime {n : ℕ} {a : Fin n → ℕ} (ha : IsPairwiseCoprimeVec a)
    {i j : Fin n} (hij : i ≠ j) : Nat.Coprime (a i) (a j) :=
  ha.2.2 i j hij

/-- Every pairwise coprime vector (2) satisfies the primitive-vector condition (1). -/
theorem IsPairwiseCoprimeVec.toIsPrimitiveVec {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) : IsPrimitiveVec a := by
  have hn : 2 ≤ n := ha.1
  refine ⟨hn, ha.2.1, ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hd0 : Finset.univ.gcd a ∣ a i0 := Finset.gcd_dvd (Finset.mem_univ i0)
  have hd1 : Finset.univ.gcd a ∣ a i1 := Finset.gcd_dvd (Finset.mem_univ i1)
  exact Nat.eq_one_of_dvd_one (ha.coprime hne ▸ Nat.dvd_gcd hd0 hd1)

/-- For $n = 2$, conditions (1) and (2) are equivalent (Section 3, proof of Proposition 3). -/
theorem isPairwiseCoprimeVec_iff_isPrimitiveVec_two (a : Fin 2 → ℕ) :
    IsPairwiseCoprimeVec a ↔ IsPrimitiveVec a := by
  refine ⟨IsPairwiseCoprimeVec.toIsPrimitiveVec, fun ha ↦ ⟨ha.1, ha.2.1, fun i j hij ↦ ?_⟩⟩
  have hgcd : Nat.gcd (a 0) (a 1) = 1 := by
    have hdvd : Nat.gcd (a 0) (a 1) ∣ Finset.univ.gcd a := Finset.dvd_gcd fun k _ ↦ by
      fin_cases k
      · exact Nat.gcd_dvd_left (a 0) (a 1)
      · exact Nat.gcd_dvd_right (a 0) (a 1)
    rw [ha.gcd_eq_one] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hgcd
  · exact Nat.coprime_comm.mp hgcd
  · exact absurd rfl hij

/-- The Frobenius number $F(\mathbf{a})$ is characterized via `Nat.genFrobenius a 0` as the
greatest element of `Nat.coinNonrepresentableSet a` whenever `IsPrimitiveVec a`. -/
theorem isGreatest_coinNonrepresentableSet_of_isPrimitiveVec {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPrimitiveVec a) :
    IsGreatest (Nat.coinNonrepresentableSet a) (Nat.genFrobenius a 0) :=
  Nat.isGreatest_coinNonrepresentableSet_genFrobenius_zero
    (by rw [Fintype.card_fin]; exact ha.1) ha.2.1 ha.2.2

/-- The knapsack polytope $P(\mathbf{a}, b) = \{x \in \mathbb{R}_{\ge 0}^n :
\sum_{i} a_i x_i = b\}$ from Section 1 of `arXiv:2312.15227`. -/
def knapsackPolytope {n : ℕ} (a : Fin n → ℕ) (b : ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, (a i : ℝ) * x i = (b : ℝ)}

/-- Definitional membership criterion for `knapsackPolytope`. -/
@[simp]
theorem mem_knapsackPolytope_iff {n : ℕ} {a : Fin n → ℕ} {b : ℤ} {x : Fin n → ℝ} :
    x ∈ knapsackPolytope a b ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, (a i : ℝ) * x i = (b : ℝ) :=
  Iff.rfl

/-- An integer point in the knapsack polytope $P(\mathbf{a}, b)$ exists if and only if
$b$ belongs to `Nat.coinRepresentableSet a`. -/
theorem exists_int_mem_knapsackPolytope_iff {n : ℕ} (a : Fin n → ℕ) (b : ℤ) :
    (∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ knapsackPolytope a b) ↔
      b ∈ Nat.coinRepresentableSet a := by
  rw [Nat.mem_coinRepresentableSet_iff]
  constructor
  · rintro ⟨z, hz0, hsum⟩
    refine ⟨fun i ↦ (z i).toNat, ?_⟩
    have hznn : ∀ i, 0 ≤ z i := fun i ↦ by
      have hi : ((0 : ℤ) : ℝ) ≤ (z i : ℝ) := by simpa using hz0 i
      exact Int.cast_le.mp hi
    have hreal : ((∑ i, (a i : ℤ) * ((z i).toNat : ℤ) : ℤ) : ℝ) = (b : ℝ) := by
      push_cast
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
      have hcast : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg (hznn i)
      exact congrArg (fun t : ℤ ↦ (a i : ℝ) * (t : ℝ)) hcast
    exact_mod_cast hreal
  · rintro ⟨x, hsum⟩
    refine ⟨fun i ↦ (x i : ℤ), fun i ↦ Nat.cast_nonneg (x i), ?_⟩
    have hreal : ((∑ i, (a i : ℤ) * (x i : ℤ) : ℤ) : ℝ) = (b : ℝ) := by exact_mod_cast hsum
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hreal

/-- Geometric characterization of the Frobenius number (Section 1): under Eq. (1),
$F(\mathbf{a})$ is the largest integer $b \in \mathbb{Z}$ for which $P(\mathbf{a}, b)$
contains no integer points. -/
theorem isGreatest_noIntPoint_knapsackPolytope {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    IsGreatest
      {b : ℤ | ¬ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ knapsackPolytope a b}
      (Nat.genFrobenius a 0) := by
  have hG := isGreatest_coinNonrepresentableSet_of_isPrimitiveVec ha
  refine ⟨?_, fun b hb ↦ ?_⟩
  · change ¬ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ knapsackPolytope a (Nat.genFrobenius a 0)
    rw [exists_int_mem_knapsackPolytope_iff]
    exact (Nat.mem_coinNonrepresentableSet_iff.mp hG.1).2
  · change ¬ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ knapsackPolytope a b at hb
    rw [exists_int_mem_knapsackPolytope_iff] at hb
    by_cases hbn : -1 ≤ b
    · exact hG.2 (Nat.mem_coinNonrepresentableSet_iff.mpr ⟨hbn, hb⟩)
    · have hneg1 : (-1 : ℤ) ≤ Nat.genFrobenius a 0 :=
        Nat.neg_one_le_genFrobenius (by rw [Fintype.card_fin]; exact ha.1) ha.2.1 ha.2.2 0
      omega

/-- Existence and finiteness equivalence (Section 1): for a positive vector $\mathbf{a}$ with
$n \ge 2$, the set of integers $b \in \mathbb{Z}$ for which $P(\mathbf{a}, b)$ has no integer
point has a greatest element if and only if `IsPrimitiveVec a`. -/
theorem exists_isGreatest_noIntPoint_knapsackPolytope_iff {n : ℕ} {a : Fin n → ℕ}
    (hn : 2 ≤ n) (hpos : ∀ i, 0 < a i) :
    (∃ M : ℤ,
      IsGreatest {b : ℤ | ¬ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ knapsackPolytope a b} M) ↔
      IsPrimitiveVec a := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨hn, hpos, ?_⟩
    rw [← Nat.finite_coinNonrepresentableSet_iff]
    refine (Set.finite_Icc (-1 : ℤ) M).subset fun b hb ↦ ?_
    rcases Nat.mem_coinNonrepresentableSet_iff.mp hb with ⟨hge, hnot⟩
    refine ⟨hge, hM.2 ?_⟩
    change ¬ ∃ z : Fin n → ℤ, (fun i ↦ (z i : ℝ)) ∈ knapsackPolytope a b
    rwa [exists_int_mem_knapsackPolytope_iff]
  · intro ha
    exact ⟨Nat.genFrobenius a 0, isGreatest_noIntPoint_knapsackPolytope ha⟩

/-- Section 1 witness: $\mathbf{a} = (6, 10, 15)^\top$ satisfies the primitive-vector
condition (1). -/
theorem isPrimitiveVec_six_ten_fifteen : IsPrimitiveVec ![6, 10, 15] := by
  refine ⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- Section 1 witness: $\mathbf{a} = (6, 10, 15)^\top$ does not satisfy the pairwise-coprime
condition (2), since $\gcd(6, 10) = 2 \ne 1$. -/
theorem not_isPairwiseCoprimeVec_six_ten_fifteen : ¬ IsPairwiseCoprimeVec ![6, 10, 15] := by
  intro h
  have h01 := h.coprime (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  exact absurd h01 (by decide)

/-- Sylvester's two-variable Frobenius formula (Eq. (3) of `arXiv:2312.15227`):
for positive coprime $a_1, a_2$, $F(a_1, a_2) = a_1 a_2 - a_1 - a_2 = (a_1 - 1)(a_2 - 1) - 1$. -/
theorem frobenius_pair_eq {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcop : Nat.Coprime a₁ a₂) :
    Nat.genFrobenius ![a₁, a₂] 0 = (a₁ : ℤ) * a₂ - a₁ - a₂ ∧
      Nat.genFrobenius ![a₁, a₂] 0 = ((a₁ : ℤ) - 1) * ((a₂ : ℤ) - 1) - 1 := by
  have h := Nat.genFrobenius_pair_zero ha₁ ha₂ hcop
  exact ⟨h, by linarith⟩

/-! ### 2. Preliminary Parity Lower Bound and Dependency on $a_n$ (Section 2) -/

/-- **Proposition 1** (`Proposition_ODD_Exists`, Section 2):
if $\mathbf{a}$ satisfies condition (1), then at least one entry $a_i$ is odd. -/
theorem exists_odd_of_isPrimitiveVec {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    ∃ i : Fin n, Odd (a i) := by
  by_contra hall
  push Not at hall
  have heven : ∀ i ∈ (Finset.univ : Finset (Fin n)), 2 ∣ a i := fun i _ ↦
    even_iff_two_dvd.mp (hall i)
  have h2dvd : 2 ∣ Finset.univ.gcd a := (Finset.dvd_gcd_iff).mpr heven
  rw [ha.gcd_eq_one] at h2dvd
  omega

/-- The set of odd entries appearing in $\mathbf{a}$. -/
def oddEntries {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  (Finset.univ.image a).filter Odd

/-- Nonemptiness of `oddEntries a` under condition (1). -/
theorem oddEntries_nonempty {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    (oddEntries a).Nonempty := by
  obtain ⟨i, hi⟩ := exists_odd_of_isPrimitiveVec ha
  exact ⟨a i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩⟩

/-- The smallest odd entry $o_1(\mathbf{a})$ of $\mathbf{a}$ (defined as `0` when no entry is
odd, and equal to the minimum of `oddEntries a` whenever an odd entry exists). -/
def leastOdd {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  if h : (oddEntries a).Nonempty then (oddEntries a).min' h else 0

/-- Under condition (1), `leastOdd a` belongs to `oddEntries a`. -/
theorem leastOdd_mem_oddEntries {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    leastOdd a ∈ oddEntries a := by
  have hne := oddEntries_nonempty ha
  rw [leastOdd, dite_eq_left hne]
  exact Finset.min'_mem _ hne

/-- Under condition (1), `leastOdd a` is odd. -/
theorem odd_leastOdd {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) : Odd (leastOdd a) :=
  (Finset.mem_filter.mp (leastOdd_mem_oddEntries ha)).2

/-- Under condition (1), `leastOdd a` is realized by some entry `a i`. -/
theorem exists_eq_leastOdd {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    ∃ i : Fin n, a i = leastOdd a := by
  have hmem := (Finset.mem_filter.mp (leastOdd_mem_oddEntries ha)).1
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

/-- Every odd entry `a i` of `a` satisfies `leastOdd a ≤ a i`. -/
theorem leastOdd_le_of_odd {n : ℕ} {a : Fin n → ℕ} {i : Fin n} (hi : Odd (a i)) :
    leastOdd a ≤ a i := by
  have hmem : a i ∈ oddEntries a :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩
  have hne : (oddEntries a).Nonempty := ⟨a i, hmem⟩
  rw [leastOdd, dite_eq_left hne]
  exact Finset.min'_le _ _ hmem

/-- Every odd integer strictly below `leastOdd a` is not representable as a nonnegative
integer combination of the entries of `a`. -/
theorem not_mem_coinRepresentableSet_of_odd_lt_leastOdd {n : ℕ} {a : Fin n → ℕ}
    {m : ℕ} (hm_odd : Odd m) (hm_lt : m < leastOdd a) :
    (m : ℤ) ∉ Nat.coinRepresentableSet a := by
  rw [Nat.mem_coinRepresentableSet_iff]
  rintro ⟨x, hsum⟩
  have hsumN : ∑ i, a i * x i = m := by exact_mod_cast hsum
  have hex : ∃ i, Odd (a i * x i) := by
    by_contra hall
    push Not at hall
    have hev : Even (∑ i, a i * x i) :=
      Finset.even_sum _ fun i _ ↦ hall i
    rw [hsumN] at hev
    exact (Nat.not_even_iff_odd.mpr hm_odd) hev
  obtain ⟨i, hi⟩ := hex
  have hai_odd : Odd (a i) := (Nat.odd_mul.mp hi).1
  have hxi_pos : 1 ≤ x i := by
    have hxi_odd := (Nat.odd_mul.mp hi).2
    rcases hxi_odd with ⟨k, hk⟩; omega
  have hle_m : a i ≤ m := by
    calc a i = a i * 1 := (mul_one _).symm
      _ ≤ a i * x i := Nat.mul_le_mul_left (a i) hxi_pos
      _ ≤ ∑ j, a j * x j :=
          Finset.single_le_sum (f := fun j ↦ a j * x j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
      _ = m := hsumN
  exact absurd (leastOdd_le_of_odd hai_odd) (by omega)

/-- **Proposition 2** (`Proposition_Lower_Bound`, Section 2):
if $\mathbf{a}$ satisfies condition (1), then $o_1(\mathbf{a}) - 2 \le F(\mathbf{a})$. -/
theorem leastOdd_sub_two_le_frobenius {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    (leastOdd a : ℤ) - 2 ≤ Nat.genFrobenius a 0 := by
  have hodd : Odd (leastOdd a) := odd_leastOdd ha
  rcases hodd with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · have h1 : leastOdd a = 1 := by omega
    rw [h1]
    have hneg1 := Nat.neg_one_le_genFrobenius (by rw [Fintype.card_fin]; exact ha.1) ha.2.1 ha.2.2 0
    omega
  · have hm_lt : leastOdd a - 2 < leastOdd a := by omega
    have hm_odd : Odd (leastOdd a - 2) := ⟨k - 1, by omega⟩
    have hnot : ((leastOdd a - 2 : ℕ) : ℤ) ∉ Nat.coinRepresentableSet a :=
      not_mem_coinRepresentableSet_of_odd_lt_leastOdd hm_odd hm_lt
    have hcast : ((leastOdd a - 2 : ℕ) : ℤ) = (leastOdd a : ℤ) - 2 := by omega
    rw [hcast] at hnot
    have hmem : (leastOdd a : ℤ) - 2 ∈ Nat.coinNonrepresentableSet a :=
      Nat.mem_coinNonrepresentableSet_iff.mpr ⟨by omega, hnot⟩
    exact (isGreatest_coinNonrepresentableSet_of_isPrimitiveVec ha).2 hmem

/-- **Lemma 1** (`dependency_on_maximum`, Section 2):
for any $n \ge 2$, no function $f : \mathbb{R}^{n-1} \to \mathbb{R}$ of the first $n - 1$
entries alone can upper-bound $F(\mathbf{a})$ over all ordered primitive vectors
$\mathbf{a} = (a_1, \dots, a_n)^\top$ satisfying condition (1) and
$a_1 \le a_2 \le \dots \le a_n$. -/
theorem no_upper_bound_independent_of_max {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin (n - 1) → ℝ) → ℝ) :
    ∃ a : Fin n → ℕ, IsPrimitiveVec a ∧ Monotone a ∧
      f (fun i : Fin (n - 1) ↦ (a ⟨i.1, by omega⟩ : ℝ)) < (Nat.genFrobenius a 0 : ℝ) := by
  -- Follow the Section 2 proof: take even entries `a_i = 2` for `i < n - 1` and a sufficiently
  -- large odd `a_n` so that `o_1(a) = a_n` and `a_n - 2 > f(2, ..., 2)`.
  let prefixReal : Fin (n - 1) → ℝ := fun _ ↦ (2 : ℝ)
  let M : ℕ := max 2 (Int.toNat (⌈f prefixReal⌉ + 4))
  let an : ℕ := 2 * M + 1
  let a : Fin n → ℕ := fun i ↦ if i.1 < n - 1 then 2 else an
  have han_odd : Odd an := ⟨M, rfl⟩
  have han_ge2 : 2 ≤ an := by omega
  have hprim : IsPrimitiveVec a := by
    refine ⟨hn, fun i ↦ by dsimp only [a]; split_ifs <;> omega, ?_⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let ilast : Fin n := ⟨n - 1, by omega⟩
    have hd0 : Finset.univ.gcd a ∣ a i0 := Finset.gcd_dvd (Finset.mem_univ i0)
    have hdlast : Finset.univ.gcd a ∣ a ilast := Finset.gcd_dvd (Finset.mem_univ ilast)
    have ha0 : a i0 = 2 := by simp [a, i0, show 0 < n - 1 by omega]
    have halast : a ilast = an := by simp [a, ilast]
    rw [ha0] at hd0; rw [halast] at hdlast
    have hcop : Nat.Coprime 2 an := by
      rw [Nat.coprime_two_left]; exact han_odd
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd0 hdlast)
  have hmono : Monotone a := fun i j hij ↦ by
    dsimp only [a]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact han_ge2
    · exfalso; exact hi (lt_of_le_of_lt hij hj)
    · exact le_rfl
  have hleast : leastOdd a = an := by
    let ilast : Fin n := ⟨n - 1, by omega⟩
    refine le_antisymm ?_ ?_
    · simpa [a, ilast] using
        leastOdd_le_of_odd (a := a) (i := ilast) (by simpa [a, ilast] using han_odd)
    · obtain ⟨i, hi⟩ := exists_eq_leastOdd hprim
      have hiodd : Odd (a i) := hi ▸ odd_leastOdd hprim
      have hnotlt : ¬ i.1 < n - 1 := by
        intro hlt
        have : a i = 2 := by simp [a, hlt]
        rw [this] at hiodd
        exact (by decide : ¬ Odd 2) hiodd
      have heq : a i = an := by simp [a, hnotlt]
      exact le_of_eq (heq.symm.trans hi)
  have hlb : (an : ℤ) - 2 ≤ Nat.genFrobenius a 0 := by
    simpa [hleast] using leastOdd_sub_two_le_frobenius hprim
  have hpref : (fun i : Fin (n - 1) ↦ (a ⟨i.1, by omega⟩ : ℝ)) = prefixReal := by
    ext i; simp [a, prefixReal, i.2]
  refine ⟨a, hprim, hmono, ?_⟩
  rw [hpref]
  have hceil : f prefixReal ≤ (⌈f prefixReal⌉ : ℝ) := Int.le_ceil _
  have hM_ge : (⌈f prefixReal⌉ : ℝ) + 4 ≤ (M : ℝ) := by
    have h1 : (⌈f prefixReal⌉ + 4 : ℤ) ≤ ((Int.toNat (⌈f prefixReal⌉ + 4) : ℕ) : ℤ) :=
      Int.self_le_toNat _
    have h2 : Int.toNat (⌈f prefixReal⌉ + 4) ≤ M := le_max_right _ _
    have h1R : (⌈f prefixReal⌉ : ℝ) + 4 ≤ (Int.toNat (⌈f prefixReal⌉ + 4) : ℝ) := by
      exact_mod_cast h1
    have h2R : (Int.toNat (⌈f prefixReal⌉ + 4) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    linarith
  have hlbR : (an : ℝ) - 2 ≤ (Nat.genFrobenius a 0 : ℝ) := by exact_mod_cast hlb
  have hanR : (an : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast (rfl : an = 2 * M + 1)
  have hM_pos : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left 2 _)
  linarith

/-! ### 3. Sylvester Upper Bounds under Pairwise Coprimality (Section 2) -/

/-- **Lemma 2** (`Upper_Bound_from_Sylvester`, Section 2):
if $\mathbf{a}$ satisfies the pairwise-coprime condition (2), then for any distinct indices
$i \ne j$, $F(\mathbf{a}) \le (a_i - 1)(a_j - 1) - 1$. -/
theorem frobenius_le_sylvester_pair {n : ℕ} {a : Fin n → ℕ} (ha : IsPairwiseCoprimeVec a)
    {i j : Fin n} (hij : i ≠ j) :
    Nat.genFrobenius a 0 ≤ ((a i : ℤ) - 1) * ((a j : ℤ) - 1) - 1 := by
  have hprim := ha.toIsPrimitiveVec
  have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact ha.1
  rw [Nat.genFrobenius_le_iff hcard hprim.2.1 hprim.2.2]
  intro m hm
  have hpair := (frobenius_pair_eq (ha.pos i) (ha.pos j) (ha.coprime hij)).2
  have hgt_pair : Nat.genFrobenius ![a i, a j] 0 < m := hpair.symm ▸ hm
  have hpos_pair : ∀ k : Fin 2, 0 < ![a i, a j] k := fun k ↦ by
    fin_cases k
    · exact ha.pos i
    · exact ha.pos j
  have hgcd_pair : Finset.univ.gcd ![a i, a j] = 1 := by
    have h0 : Finset.univ.gcd ![a i, a j] ∣ a i :=
      Finset.gcd_dvd (f := ![a i, a j]) (Finset.mem_univ (0 : Fin 2))
    have h1 : Finset.univ.gcd ![a i, a j] ∣ a j :=
      Finset.gcd_dvd (f := ![a i, a j]) (Finset.mem_univ (1 : Fin 2))
    exact Nat.eq_one_of_dvd_one (ha.coprime hij ▸ Nat.dvd_gcd h0 h1)
  have hden_pair : 0 < Nat.denumerant ![a i, a j] m :=
    Nat.lt_denumerant_of_genFrobenius_lt (by rw [Fintype.card_fin]) hpos_pair hgcd_pair hgt_pair
  rw [← Nat.mem_coinRepresentableSet_iff_pos_denumerant hpos_pair,
    Nat.mem_coinRepresentableSet_iff] at hden_pair
  obtain ⟨y, hy⟩ := hden_pair
  rw [← Nat.mem_coinRepresentableSet_iff_pos_denumerant hprim.2.1,
    Nat.mem_coinRepresentableSet_iff]
  refine ⟨fun k ↦ if k = i then y 0 else if k = j then y 1 else 0, ?_⟩
  have hsum :
      ∑ k : Fin n, (a k : ℤ) * ((if k = i then y 0 else if k = j then y 1 else 0 : ℕ) : ℤ) =
        (a i : ℤ) * (y 0 : ℤ) + (a j : ℤ) * (y 1 : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest :
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (a k : ℤ) * ((if k = i then y 0 else if k = j then y 1 else 0 : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest, add_zero]
    simp [hij.symm]
  rw [hsum]
  simpa [Fin.sum_univ_two] using hy

/-- **Corollary 1** (`Improved_Upper_Bound_from_Sylvester`, Section 2):
if $\mathbf{a}$ satisfies condition (2), then $F(\mathbf{a}) \le (a_1 - 1)(a_2 - 1) - 1$. -/
theorem frobenius_le_sylvester_first_two {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) :
    Nat.genFrobenius a 0 ≤
      ((a ⟨0, by have := ha.1; omega⟩ : ℤ) - 1) *
        ((a ⟨1, by have := ha.1; omega⟩ : ℤ) - 1) - 1 :=
  frobenius_le_sylvester_pair ha (i := ⟨0, by have := ha.1; omega⟩)
    (j := ⟨1, by have := ha.1; omega⟩) (by simp)

/-- Under the ordering $a_1 \le a_2 \le \dots \le a_n$, the Sylvester bound
$(a_1 - 1)(a_2 - 1) - 1$ of Corollary 1 is the sharpest among all distinct pairs $(i, j)$ in
Lemma 2. -/
theorem sylvester_first_two_le_pair {n : ℕ} {a : Fin n → ℕ} (ha : IsPairwiseCoprimeVec a)
    (hmono : Monotone a) {i j : Fin n} (hij : i ≠ j) :
    ((a ⟨0, by have := ha.1; omega⟩ : ℤ) - 1) * ((a ⟨1, by have := ha.1; omega⟩ : ℤ) - 1) - 1 ≤
      ((a i : ℤ) - 1) * ((a j : ℤ) - 1) - 1 := by
  have h01 : ∀ k : Fin n, 0 < a k := ha.pos
  have ha0_le : ∀ k : Fin n, (a ⟨0, by have := ha.1; omega⟩ : ℤ) ≤ (a k : ℤ) := fun k ↦ by
    exact_mod_cast hmono (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  have ha1_le : ∀ k : Fin n, 1 ≤ k.1 → (a ⟨1, by have := ha.1; omega⟩ : ℤ) ≤ (a k : ℤ) :=
    fun k hk ↦ by exact_mod_cast hmono (Fin.mk_le_mk.mpr hk)
  have h0_pos : (0 : ℤ) ≤ (a ⟨0, by have := ha.1; omega⟩ : ℤ) - 1 := by
    have := h01 ⟨0, by have := ha.1; omega⟩; omega
  have h1_pos : (0 : ℤ) ≤ (a ⟨1, by have := ha.1; omega⟩ : ℤ) - 1 := by
    have := h01 ⟨1, by have := ha.1; omega⟩; omega
  by_cases hi0 : i.1 = 0
  · have hj1 : 1 ≤ j.1 := by
      have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      omega
    have h1 := ha0_le i; have h2 := ha1_le j hj1
    nlinarith
  · have hi1 : 1 ≤ i.1 := by omega
    have h1 := ha0_le j; have h2 := ha1_le i hi1
    nlinarith

end Papers.arxiv_2312_15227
