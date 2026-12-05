module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MultinomialLucas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Carryless Sets and Counting Bounds

This module formalizes the binary carryless sets $B_s^{(r)}$, their cardinalities $b_s^{(r)}$,
and the total monomial counts $N_m^{(r)} = \sum_{s = 0}^{2^m - 1} b_s^{(r)}$ from
Sections 2.2 and 4 of `arXiv:2310.04820v1`: radix-$2^k$ splitting, the `r = 1` recursion
formula, the `r = 1` linear recurrence and closed form in terms of `2 ± √2`, and the
general-`r` exponential upper bound for `n = 2 ^ r + 1`.

## Main declarations

- `bchCarrySet`, `bchCarryCard`, `bchCarrySum`, `mem_bchCarrySet_iff`, `le_of_mem_bchCarrySet`,
  `bchCarrySet_eq_image_multinomial`: binary carryless sets `B_s^{(r)}`, cardinalities
  `b_s^{(r)}`, sums `N_m^{(r)}`, and multinomial modulo-$2$ characterizations.
- `bchCarrySet_split`, `bchCarryCard_split_le`, `bchCarrySet_two_pow_sub_one`,
  `bchCarryCard_two_pow_sub_one`, `bchCarryCard_split_zero`, `bchCarryCard_initial`,
  `bchCarrySum_initial`: radix-$2^k$ splitting, all-ones target sets, and initial values.
- `bchCarrySumExt`, `bchCarrySum_one_rec`, `bchCarrySum_one_linear_rec`, `bchCarrySum_one_eq`:
  the `r = 1` recurrence, second-order linear recurrence, and exact formula for `N_m^{(1)}`.
- `sum_card_carrylessAddLe_eq_four_pow`, `bchCarrySum_eq_four_pow_of_le`, `bchCarrySum_succ_le`,
  `bchCarrySum_add_le`, `bchCarrySum_le_pow_div`, `bchCarrySum_le_real`: exact counts for
  `k ≤ r`, the bound at `r + 1`, and the repaired exponential upper bounds on `N_m^{(r)}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`):
- Section 2.2 (L379–395) and Section 4 (L689–695): `bchCarrySet`, `bchCarryCard`,
  `bchCarrySum`, `bchCarrySet_eq_image_multinomial`.
- Lemma `\label{divide_binary_series_to_disjoint_parts}` (L397–407, L697): `bchCarrySet_split`,
  `bchCarryCard_split_le`.
- Proposition `\label{allone_case}` (L409–419): `bchCarrySet_two_pow_sub_one`,
  `bchCarryCard_two_pow_sub_one`.
- Lemma `\label{divide_segment}` (L421–432): `bchCarryCard_split_zero`.
- Example `\label{initial_term}` (L434–444): `bchCarryCard_initial`, `bchCarrySum_initial`.
- Proposition `\label{recusion_formula}` (L446–480): `bchCarrySumExt`, `bchCarrySum_one_rec`.
- Theorem `\label{general_term}` (L482–532): `bchCarrySum_one_linear_rec`, `bchCarrySum_one_eq`.
- Lemma `\label{basic_count}` (L699–737): `sum_card_carrylessAddLe_eq_four_pow`,
  `bchCarrySum_eq_four_pow_of_le`, `bchCarrySum_succ_le`.
- Theorem (L739–760): `bchCarrySum_le_pow_div`, `bchCarrySum_le_real`.

## Formalization notes

In Section 4 (L739–741, L757), `arXiv:2310.04820v1` writes `N_m ≤ (15 / 16) ^ (m / (r + 1)) * 4 ^ m`
by bounding `(15 / 16) ^ t ≤ (15 / 16) ^ (m / (r + 1))` for `t = ⌊m / (r + 1)⌋`, which reverses
the monotonicity of `(15 / 16) ^ x` whenever `(r + 1) ∤ m` (for instance `r = 1, m = 1` gives
`N_1 = 4 > 4 * √(15 / 16)`). We prove both the exact floor-exponent bound `bchCarrySum_le_pow_div`
and the repaired real-exponent bound `bchCarrySum_le_real` carrying the factor `16 / 15`.
-/

public section

namespace Papers.arxiv_2310_04820

open Finset

/-! ### 1. Definitions and Basic Properties -/

/-- The binary carryless set `B_s^{(r)} := {2^r l₁ + l₂ | l₁ + l₂ ⋖ s}`. -/
def bchCarrySet (r s : ℕ) : Finset ℕ :=
  ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter fun p ↦
    Nat.CarrylessAddLe p.1 p.2 s).image fun p ↦ 2 ^ r * p.1 + p.2

/-- Definitional expansion of `bchCarrySet`. -/
theorem bchCarrySet_def (r s : ℕ) :
    bchCarrySet r s =
      ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter fun p ↦
        Nat.CarrylessAddLe p.1 p.2 s).image fun p ↦ 2 ^ r * p.1 + p.2 := by
  rfl

/-- The cardinality `b_s^{(r)} := |B_s^{(r)}|`. -/
def bchCarryCard (r s : ℕ) : ℕ :=
  (bchCarrySet r s).card

/-- Definitional expansion of `bchCarryCard`. -/
theorem bchCarryCard_def (r s : ℕ) : bchCarryCard r s = (bchCarrySet r s).card := by
  rfl

/-- The total monomial count `N_m^{(r)} := ∑_{s = 0}^{2^m - 1} b_s^{(r)}`. -/
def bchCarrySum (r m : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (2 ^ m), bchCarryCard r s

/-- Definitional expansion of `bchCarrySum`. -/
theorem bchCarrySum_def (r m : ℕ) :
    bchCarrySum r m = ∑ s ∈ Finset.range (2 ^ m), bchCarryCard r s := by
  rfl

/-- Membership characterization of `bchCarrySet r s`: `x ∈ bchCarrySet r s` iff
`x = 2 ^ r * l₁ + l₂` for some `l₁, l₂` with `Nat.CarrylessAddLe l₁ l₂ s`. -/
theorem mem_bchCarrySet_iff {r s x : ℕ} :
    x ∈ bchCarrySet r s ↔ ∃ l₁ l₂, Nat.CarrylessAddLe l₁ l₂ s ∧ x = 2 ^ r * l₁ + l₂ := by
  rw [bchCarrySet_def, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact ⟨p.1, p.2, hp.2, rfl⟩
  · rintro ⟨l₁, l₂, hcal, rfl⟩
    refine ⟨(l₁, l₂), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le hcal.left_le, Nat.lt_succ_of_le hcal.right_le⟩, hcal⟩

/-- Sharp upper bound on elements of `bchCarrySet r s`: `x ≤ 2 ^ r * s`. -/
theorem le_two_pow_mul_of_mem_bchCarrySet {r s x : ℕ} (hx : x ∈ bchCarrySet r s) :
    x ≤ 2 ^ r * s := by
  rw [mem_bchCarrySet_iff] at hx
  rcases hx with ⟨l₁, l₂, hcal, rfl⟩
  have hpow : 1 ≤ 2 ^ r := Nat.two_pow_pos r
  have hl₂ : l₂ ≤ 2 ^ r * l₂ := Nat.le_mul_of_pos_left l₂ hpow
  calc 2 ^ r * l₁ + l₂
      ≤ 2 ^ r * l₁ + 2 ^ r * l₂ := Nat.add_le_add_left hl₂ _
    _ = 2 ^ r * (l₁ + l₂) := by rw [Nat.mul_add]
    _ ≤ 2 ^ r * s := Nat.mul_le_mul_left _ hcal.add_le

/-- Upper bound on elements of `bchCarrySet r s`: `x ≤ (2 ^ r + 1) * s`. -/
theorem le_of_mem_bchCarrySet {r s x : ℕ} (hx : x ∈ bchCarrySet r s) :
    x ≤ (2 ^ r + 1) * s := by
  calc x ≤ 2 ^ r * s := le_two_pow_mul_of_mem_bchCarrySet hx
    _ ≤ (2 ^ r + 1) * s := Nat.mul_le_mul_right s (Nat.le_add_right _ 1)

/-- Multinomial modulo-$2$ membership characterization of `bchCarrySet r s` for `s < 2 ^ m`. -/
theorem mem_bchCarrySet_iff_multinomial {r m s x : ℕ} (hs : s < 2 ^ m) :
    x ∈ bchCarrySet r s ↔
      ∃ l₁ l₂ l₄,
        Nat.multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)
            ![l₁, l₂, 2 ^ m - 1 - s, l₄] % 2 = 1 ∧
          x = 2 ^ r * l₁ + l₂ := by
  rw [mem_bchCarrySet_iff]
  constructor
  · rintro ⟨l₁, l₂, hcal, rfl⟩
    refine ⟨l₁, l₂, s - (l₁ + l₂), ?_, rfl⟩
    exact (Nat.carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two hs).mpr ⟨hcal, rfl⟩
  · rintro ⟨l₁, l₂, l₄, hmod, rfl⟩
    have h := (Nat.carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two hs).mp hmod
    exact ⟨l₁, l₂, h.1, rfl⟩

/-- Explicit multinomial modulo-$2$ image representation of `bchCarrySet r s` for `s < 2 ^ m`. -/
theorem bchCarrySet_eq_image_multinomial {r m s : ℕ} (hs : s < 2 ^ m) :
    bchCarrySet r s =
      ((Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m)).filter fun (p : ℕ × ℕ) ↦
        ∃ l₄ < 2 ^ m,
          Nat.multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)
            ![p.1, p.2, 2 ^ m - 1 - s, l₄] % 2 = 1).image
        fun p ↦ 2 ^ r * p.1 + p.2 := by
  ext x
  rw [mem_bchCarrySet_iff_multinomial hs, Finset.mem_image]
  constructor
  · rintro ⟨l₁, l₂, l₄, hmod, rfl⟩
    have h := (Nat.carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two hs).mp hmod
    refine ⟨(l₁, l₂), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨h.1.lt_two_pow_left hs, h.1.lt_two_pow_right hs⟩, l₄, ?_, hmod⟩
    rw [h.2]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hs
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨l₄, _, hmod⟩
    exact ⟨p.1, p.2, l₄, hmod, rfl⟩

/-! ### 2. Radix Splitting, All-Ones Case, and Initial Terms -/

private lemma mul_add_div_two_pow {q t k : ℕ} (ht : t < 2 ^ k) :
    (q * 2 ^ k + t) / 2 ^ k = q := by
  rw [Nat.mul_comm q _, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ht, Nat.add_zero]

private lemma mul_add_mod_two_pow {q t k : ℕ} (ht : t < 2 ^ k) :
    (q * 2 ^ k + t) % 2 ^ k = t := by
  rw [Nat.mul_comm q _, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- Radix-$2^k$ splitting of `bchCarrySet`: for `s₂ < 2 ^ k`,
`bchCarrySet r (s₁ * 2 ^ k + s₂)` is the image of `bchCarrySet r s₁ ×ˢ bchCarrySet r s₂`
under `(u, v) ↦ u * 2 ^ k + v`. -/
theorem bchCarrySet_split {r k s₁ s₂ : ℕ} (hs₂ : s₂ < 2 ^ k) :
    bchCarrySet r (s₁ * 2 ^ k + s₂) =
      (bchCarrySet r s₁ ×ˢ bchCarrySet r s₂).image fun p ↦ p.1 * 2 ^ k + p.2 := by
  ext x
  rw [mem_bchCarrySet_iff, Finset.mem_image]
  constructor
  · rintro ⟨l₁, l₂, hcal, rfl⟩
    have hsplit := (Nat.carrylessAddLe_split_two_pow hs₂).mp hcal
    refine ⟨(2 ^ r * (l₁ / 2 ^ k) + l₂ / 2 ^ k, 2 ^ r * (l₁ % 2 ^ k) + l₂ % 2 ^ k), ?_, ?_⟩
    · rw [Finset.mem_product, mem_bchCarrySet_iff, mem_bchCarrySet_iff]
      exact ⟨⟨l₁ / 2 ^ k, l₂ / 2 ^ k, hsplit.1, rfl⟩, ⟨l₁ % 2 ^ k, l₂ % 2 ^ k, hsplit.2, rfl⟩⟩
    · have hd1 : (l₁ / 2 ^ k) * 2 ^ k + l₁ % 2 ^ k = l₁ := Nat.div_add_mod' l₁ (2 ^ k)
      have hd2 : (l₂ / 2 ^ k) * 2 ^ k + l₂ % 2 ^ k = l₂ := Nat.div_add_mod' l₂ (2 ^ k)
      calc (2 ^ r * (l₁ / 2 ^ k) + l₂ / 2 ^ k) * 2 ^ k +
            (2 ^ r * (l₁ % 2 ^ k) + l₂ % 2 ^ k)
          = 2 ^ r * ((l₁ / 2 ^ k) * 2 ^ k + l₁ % 2 ^ k) +
              ((l₂ / 2 ^ k) * 2 ^ k + l₂ % 2 ^ k) := by ring
        _ = 2 ^ r * l₁ + l₂ := by rw [hd1, hd2]
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    rw [Finset.mem_product, mem_bchCarrySet_iff, mem_bchCarrySet_iff] at huv
    rcases huv with ⟨⟨q₁, q₂, hq, rfl⟩, ⟨t₁, t₂, ht, rfl⟩⟩
    have ht₁ : t₁ < 2 ^ k := ht.lt_two_pow_left hs₂
    have ht₂ : t₂ < 2 ^ k := ht.lt_two_pow_right hs₂
    refine ⟨q₁ * 2 ^ k + t₁, q₂ * 2 ^ k + t₂,
      (Nat.carrylessAddLe_split_two_pow hs₂).mpr ?_, by ring⟩
    rw [mul_add_div_two_pow ht₁, mul_add_div_two_pow ht₂,
      mul_add_mod_two_pow ht₁, mul_add_mod_two_pow ht₂]
    exact ⟨hq, ht⟩

/-- Multiplicative upper bound on `bchCarryCard` under radix-$2^k$ splitting:
`bchCarryCard r (s₁ * 2 ^ k + s₂) ≤ bchCarryCard r s₁ * bchCarryCard r s₂` when `s₂ < 2 ^ k`. -/
theorem bchCarryCard_split_le {r k s₁ s₂ : ℕ} (hs₂ : s₂ < 2 ^ k) :
    bchCarryCard r (s₁ * 2 ^ k + s₂) ≤ bchCarryCard r s₁ * bchCarryCard r s₂ := by
  rw [bchCarryCard_def, bchCarryCard_def, bchCarryCard_def, bchCarrySet_split hs₂]
  exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

/-- Exact characterization of `bchCarrySet 1 (2 ^ (i - 1) - 1)` for `1 ≤ i`. -/
theorem bchCarrySet_two_pow_sub_one {i : ℕ} (hi : 1 ≤ i) :
    bchCarrySet 1 (2 ^ (i - 1) - 1) = Finset.range (2 ^ i - 1) := by
  rcases i with _ | k
  · omega
  simp only [Nat.add_sub_cancel]
  ext x
  rw [mem_bchCarrySet_iff, Finset.mem_range]
  constructor
  · rintro ⟨l₁, l₂, hcal, rfl⟩
    have h1 := hcal.left_le
    have h2 := hcal.add_le
    have hk : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega
  · intro hx
    have hk : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    by_cases hle : x ≤ 2 ^ k - 1
    · refine ⟨0, x, Nat.carrylessAddLe_zero_left.mpr fun j hj ↦ ?_, by simp⟩
      have hjk : j < k := by
        by_contra hge
        have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
        rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ j)] at hj
        exact Bool.noConfusion hj
      rw [Nat.testBit_two_pow_sub_one]
      simp [hjk]
    · have hx_lt : x < 2 * 2 ^ k - 1 := by rwa [← Nat.pow_succ']
      let l₁ := x - (2 ^ k - 1)
      let l₂ := (2 ^ k - 1) - l₁
      have hl₁_lt : l₁ < 2 ^ k := by omega
      have hl₂_lt : l₂ < 2 ^ k := by omega
      refine ⟨l₁, l₂, Nat.carrylessAddLe_iff.mpr fun j ↦ ?_, by omega⟩
      by_cases hj : j < k
      · have hl₂_eq : l₂ = 2 ^ k - (l₁ + 1) := by omega
        rw [hl₂_eq, Nat.testBit_two_pow_sub_succ hl₁_lt, Nat.testBit_two_pow_sub_one]
        simp only [hj, decide_true, Bool.true_and]
        cases l₁.testBit j <;> decide
      · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hl₁_lt hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hl₂_lt hpow)]
        simp

/-- Cardinality of `bchCarrySet 1 (2 ^ (i - 1) - 1)` for `1 ≤ i`:
`bchCarryCard 1 (2 ^ (i - 1) - 1) = 2 ^ i - 1`. -/
theorem bchCarryCard_two_pow_sub_one {i : ℕ} (hi : 1 ≤ i) :
    bchCarryCard 1 (2 ^ (i - 1) - 1) = 2 ^ i - 1 := by
  rw [bchCarryCard_def, bchCarrySet_two_pow_sub_one hi, Finset.card_range]

/-- Exact multiplicativity of `bchCarryCard 1` across a zero bit: for `s₂ < 2 ^ k`,
`bchCarryCard 1 (s₁ * 2 ^ (k + 1) + s₂) = bchCarryCard 1 s₁ * bchCarryCard 1 s₂`. -/
theorem bchCarryCard_split_zero {k s₁ s₂ : ℕ} (hs₂ : s₂ < 2 ^ k) :
    bchCarryCard 1 (s₁ * 2 ^ (k + 1) + s₂) = bchCarryCard 1 s₁ * bchCarryCard 1 s₂ := by
  have hs₂' : s₂ < 2 ^ (k + 1) := lt_of_lt_of_le hs₂ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [bchCarryCard_def, bchCarryCard_def, bchCarryCard_def, bchCarrySet_split hs₂',
    Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq heq
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at hp hq
  have hp2 : p.2 < 2 ^ (k + 1) := by
    have := le_two_pow_mul_of_mem_bchCarrySet hp.2; rw [pow_one] at this; rw [Nat.pow_succ']; omega
  have hq2 : q.2 < 2 ^ (k + 1) := by
    have := le_two_pow_mul_of_mem_bchCarrySet hq.2; rw [pow_one] at this; rw [Nat.pow_succ']; omega
  have hdiv : p.1 = q.1 := by
    have hd := congrArg (· / 2 ^ (k + 1)) heq; dsimp only at hd
    rwa [mul_add_div_two_pow hp2, mul_add_div_two_pow hq2] at hd
  have hmod : p.2 = q.2 := by
    have hm := congrArg (· % 2 ^ (k + 1)) heq; dsimp only at hm
    rwa [mul_add_mod_two_pow hp2, mul_add_mod_two_pow hq2] at hm
  exact Prod.ext hdiv hmod

/-- Initial cardinalities `b_0^{(1)} = 1`, `b_1^{(1)} = 3`, `b_2^{(1)} = 3`, and
`b_3^{(1)} = 7`. -/
theorem bchCarryCard_initial :
    bchCarryCard 1 0 = 1 ∧ bchCarryCard 1 1 = 3 ∧ bchCarryCard 1 2 = 3 ∧
      bchCarryCard 1 3 = 7 := by
  have hb0 : bchCarryCard 1 0 = 1 := bchCarryCard_two_pow_sub_one (i := 1) (by decide)
  have hb1 : bchCarryCard 1 1 = 3 := bchCarryCard_two_pow_sub_one (i := 2) (by decide)
  have hb2 : bchCarryCard 1 2 = 3 := by
    have h := bchCarryCard_split_zero (k := 0) (s₁ := 1) (s₂ := 0) (by decide)
    simpa [hb1, hb0] using h
  have hb3 : bchCarryCard 1 3 = 7 := bchCarryCard_two_pow_sub_one (i := 3) (by decide)
  exact ⟨hb0, hb1, hb2, hb3⟩

/-- Initial sums `N_0^{(1)} = 1`, `N_1^{(1)} = 4`, and `N_2^{(1)} = 14`. -/
theorem bchCarrySum_initial :
    bchCarrySum 1 0 = 1 ∧ bchCarrySum 1 1 = 4 ∧ bchCarrySum 1 2 = 14 := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := bchCarryCard_initial
  refine ⟨?_, ?_, ?_⟩
  · simp [bchCarrySum_def, hb0]
  · simp [bchCarrySum_def, Finset.sum_range_succ, hb0, hb1]
  · simp [bchCarrySum_def, Finset.sum_range_succ, hb0, hb1, hb2, hb3]

/-! ### 3. Recurrence and Closed Form for `r = 1` -/

/-- Shifted sequence extending `N_m^{(1)}` by `N_{-1} = 1`: `bchCarrySumExt 0 = 1` and
`bchCarrySumExt (k + 1) = bchCarrySum 1 k`. -/
def bchCarrySumExt : ℕ → ℕ
  | 0 => 1
  | k + 1 => bchCarrySum 1 k

/-- Evaluation of `bchCarrySumExt` at `0`. -/
@[simp]
theorem bchCarrySumExt_zero : bchCarrySumExt 0 = 1 := by rfl

/-- Evaluation of `bchCarrySumExt` at `k + 1`. -/
@[simp]
theorem bchCarrySumExt_succ (k : ℕ) : bchCarrySumExt (k + 1) = bchCarrySum 1 k := by rfl

private lemma sum_range_two_pow_partition (f : ℕ → ℕ) :
    ∀ m ≥ 1,
      ∑ s ∈ Finset.range (2 ^ m), f s =
        f (2 ^ m - 1) +
          ∑ j ∈ Finset.Icc 1 m,
            ∑ t ∈ Finset.range (2 ^ (m - j)),
              f ((2 ^ (j - 1) - 1) * 2 ^ (m - j + 1) + t) := by
  intro m hm
  induction m, hm using Nat.le_induction generalizing f with
  | base => simp [Finset.sum_range_succ, Nat.add_comm]
  | succ m hm ih =>
    have hsplit :
        ∑ s ∈ Finset.range (2 ^ (m + 1)), f s =
          (∑ s ∈ Finset.range (2 ^ m), f s) + ∑ s ∈ Finset.range (2 ^ m), f (2 ^ m + s) := by
      rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add]
    have htail := ih (fun s ↦ f (2 ^ m + s))
    have htop : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
      have := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
    have hIcc_ins : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext j; rw [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Icc]; omega
    have hIcc :
        ∑ j ∈ Finset.Icc 1 (m + 1),
            ∑ t ∈ Finset.range (2 ^ (m + 1 - j)),
              f ((2 ^ (j - 1) - 1) * 2 ^ (m + 1 - j + 1) + t) =
          (∑ t ∈ Finset.range (2 ^ m), f t) +
            ∑ j ∈ Finset.Icc 1 m,
              ∑ t ∈ Finset.range (2 ^ (m - j)),
                f (2 ^ m + ((2 ^ (j - 1) - 1) * 2 ^ (m - j + 1) + t)) := by
      rw [hIcc_ins, Finset.sum_insert (by simp)]
      congr 1
      · simp
      · refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [show m + 1 - j = m - (j - 1) by omega]
          refine Finset.sum_congr rfl fun t _ ↦ congrArg f ?_
          have hpow_m : 2 ^ m = 2 ^ (j - 2) * 2 ^ (m - (j - 1) + 1) := by
            rw [← pow_add]; congr 1; omega
          have hpow_j : 2 ^ (j - 2) + (2 ^ (j - 2) - 1) = 2 ^ (j - 1) - 1 := by
            have : 1 ≤ 2 ^ (j - 2) := Nat.two_pow_pos (j - 2)
            have hj_eq : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
              conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, Nat.pow_succ']
            omega
          rw [show j - 1 - 1 = j - 2 by omega]
          calc (2 ^ (j - 1) - 1) * 2 ^ (m - (j - 1) + 1) + t
              = (2 ^ (j - 2) + (2 ^ (j - 2) - 1)) * 2 ^ (m - (j - 1) + 1) + t := by rw [hpow_j]
            _ = 2 ^ m + ((2 ^ (j - 2) - 1) * 2 ^ (m - (j - 1) + 1) + t) := by rw [hpow_m]; ring
    rw [hsplit, htail, htop, hIcc]; ring

/-- Recursive formula for `N_m^{(1)}` (`m ≥ 1`):
`bchCarrySum 1 m = ∑ j ∈ Finset.Icc 1 (m + 1), (2 ^ j - 1) * bchCarrySumExt (m + 1 - j)`. -/
theorem bchCarrySum_one_rec {m : ℕ} (hm : 1 ≤ m) :
    bchCarrySum 1 m =
      ∑ j ∈ Finset.Icc 1 (m + 1), (2 ^ j - 1) * bchCarrySumExt (m + 1 - j) := by
  rw [bchCarrySum_def, sum_range_two_pow_partition (bchCarryCard 1) m hm]
  have htop : bchCarryCard 1 (2 ^ m - 1) = (2 ^ (m + 1) - 1) * bchCarrySumExt 0 := by
    rw [bchCarrySumExt_zero, Nat.mul_one]
    simpa [Nat.add_sub_cancel] using bchCarryCard_two_pow_sub_one (i := m + 1) (by omega)
  have hmid :
      ∑ j ∈ Finset.Icc 1 m,
          ∑ t ∈ Finset.range (2 ^ (m - j)),
            bchCarryCard 1 ((2 ^ (j - 1) - 1) * 2 ^ (m - j + 1) + t) =
        ∑ j ∈ Finset.Icc 1 m, (2 ^ j - 1) * bchCarrySumExt (m + 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hterm :
        ∑ t ∈ Finset.range (2 ^ (m - j)),
            bchCarryCard 1 ((2 ^ (j - 1) - 1) * 2 ^ (m - j + 1) + t) =
          ∑ t ∈ Finset.range (2 ^ (m - j)),
            bchCarryCard 1 (2 ^ (j - 1) - 1) * bchCarryCard 1 t :=
      Finset.sum_congr rfl fun t ht ↦ bchCarryCard_split_zero (Finset.mem_range.mp ht)
    rw [hterm, ← Finset.mul_sum, bchCarryCard_two_pow_sub_one hj.1, ← bchCarrySum_def,
      show m + 1 - j = (m - j) + 1 by omega, bchCarrySumExt_succ]
  have hIcc_top : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; rw [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Icc]; omega
  rw [htop, hmid, hIcc_top, Finset.sum_insert (by simp), Nat.sub_self]

private lemma bchCarrySum_one_partial_rec {m : ℕ} (hm : 1 ≤ m) :
    bchCarrySum 1 m =
      3 * bchCarrySum 1 (m - 1) + ∑ i ∈ Finset.range m, bchCarrySumExt i := by
  have hIcc_bot : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext j; rw [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Icc]; omega
  rw [bchCarrySum_one_rec hm, hIcc_bot, Finset.sum_insert (by simp)]
  have h1 : (2 ^ 1 - 1) * bchCarrySumExt (m + 1 - 1) = bchCarrySum 1 (m - 1) := by
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, bchCarrySumExt_succ]; simp
  have hcoeff : ∀ j ∈ Finset.Icc 2 (m + 1),
      (2 ^ j - 1) * bchCarrySumExt (m + 1 - j) =
        2 * ((2 ^ (j - 1) - 1) * bchCarrySumExt (m - (j - 1))) + bchCarrySumExt (m + 1 - j) := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.pow_succ']
    have hpow_pos : 1 ≤ 2 ^ (j - 1) := Nat.two_pow_pos (j - 1)
    rw [show 2 ^ j - 1 = 2 * (2 ^ (j - 1) - 1) + 1 by omega,
      show m + 1 - j = m - (j - 1) by omega]
    ring
  rw [h1, Finset.sum_congr rfl hcoeff, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift :
      ∑ j ∈ Finset.Icc 2 (m + 1), (2 ^ (j - 1) - 1) * bchCarrySumExt (m - (j - 1)) =
        bchCarrySum 1 (m - 1) := by
    have hreidx :
        ∑ j ∈ Finset.Icc 2 (m + 1), (2 ^ (j - 1) - 1) * bchCarrySumExt (m - (j - 1)) =
          ∑ k ∈ Finset.Icc 1 m, (2 ^ k - 1) * bchCarrySumExt (m - k) := by
      refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro _ _; rfl
    rw [hreidx]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · obtain ⟨hb0, _⟩ := bchCarryCard_initial; simp [bchCarrySum_def, hb0]
    · have hrec := bchCarrySum_one_rec (by omega : 1 ≤ m - 1)
      rw [show m - 1 + 1 = m by omega] at hrec; exact hrec.symm
  have htail :
      ∑ j ∈ Finset.Icc 2 (m + 1), bchCarrySumExt (m + 1 - j) =
        ∑ i ∈ Finset.range m, bchCarrySumExt i := by
    refine Finset.sum_nbij' (fun j ↦ m + 1 - j) (fun i ↦ m + 1 - i) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro i hi; rw [Finset.mem_range] at hi; omega
    · intro _ _; rfl
  rw [hshift, htail]; ring

/-- Second-order linear recurrence for `N_m^{(1)}` (`m ≥ 2`):
`bchCarrySum 1 m + 2 * bchCarrySum 1 (m - 2) = 4 * bchCarrySum 1 (m - 1)`. -/
theorem bchCarrySum_one_linear_rec {m : ℕ} (hm : 2 ≤ m) :
    bchCarrySum 1 m + 2 * bchCarrySum 1 (m - 2) = 4 * bchCarrySum 1 (m - 1) := by
  have h1 := bchCarrySum_one_partial_rec (by omega : 1 ≤ m)
  have h2 := bchCarrySum_one_partial_rec (by omega : 1 ≤ m - 1)
  have hsum :
      ∑ i ∈ Finset.range m, bchCarrySumExt i =
        (∑ i ∈ Finset.range (m - 1), bchCarrySumExt i) + bchCarrySum 1 (m - 2) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
    have hprev : m - 1 = (m - 2) + 1 := by omega
    rw [hprev, bchCarrySumExt_succ]
  have hprev2 : m - 1 - 1 = m - 2 := by omega
  rw [hprev2] at h2
  omega

/-- Closed-form expression for `N_m^{(1)}` (`m ≥ 0`):
`N_m^{(1)} = ((1 + √2) / 2) * (2 + √2) ^ m + ((1 - √2) / 2) * (2 - √2) ^ m`. -/
theorem bchCarrySum_one_eq (m : ℕ) :
    ((bchCarrySum 1 m : ℕ) : ℝ) =
      ((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ m +
        ((1 - Real.sqrt 2) / 2) * (2 - Real.sqrt 2) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rcases m with _ | _ | k
    · obtain ⟨hn0, _⟩ := bchCarrySum_initial
      rw [hn0]
      ring
    · obtain ⟨_, hn1, _⟩ := bchCarrySum_initial
      rw [hn1]
      push_cast
      nlinarith [hsq]
    · have hrec := bchCarrySum_one_linear_rec (m := k + 2) (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      have hcast : ((bchCarrySum 1 (k + 2) : ℕ) : ℝ) =
          4 * ((bchCarrySum 1 (k + 1) : ℕ) : ℝ) - 2 * ((bchCarrySum 1 k : ℕ) : ℝ) := by
        have h : (bchCarrySum 1 (k + 2) : ℝ) + 2 * (bchCarrySum 1 k : ℝ) =
            4 * (bchCarrySum 1 (k + 1) : ℝ) := by exact_mod_cast hrec
        linarith
      rw [hcast, ih (k + 1) (by omega), ih k (by omega)]
      have hα : (2 + Real.sqrt 2) ^ 2 = 4 * (2 + Real.sqrt 2) - 2 := by nlinarith [hsq]
      have hβ : (2 - Real.sqrt 2) ^ 2 = 4 * (2 - Real.sqrt 2) - 2 := by nlinarith [hsq]
      calc 4 * (((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ (k + 1) +
              ((1 - Real.sqrt 2) / 2) * (2 - Real.sqrt 2) ^ (k + 1)) -
            2 * (((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ k +
              ((1 - Real.sqrt 2) / 2) * (2 - Real.sqrt 2) ^ k)
          = ((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ k * (4 * (2 + Real.sqrt 2) - 2) +
              ((1 - Real.sqrt 2) / 2) * (2 - Real.sqrt 2) ^ k *
                (4 * (2 - Real.sqrt 2) - 2) := by
              rw [pow_succ (2 + Real.sqrt 2) k, pow_succ (2 - Real.sqrt 2) k]
              ring
        _ = ((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ (k + 2) +
              ((1 - Real.sqrt 2) / 2) * (2 - Real.sqrt 2) ^ (k + 2) := by
              rw [← hα, ← hβ, pow_add, pow_add]
              ring

/-! ### 4. Counting Lemmas and Exponential Bound for General `r ≥ 1` -/

/-- Total count of binary carryless pairs below `2 ^ k`:
`∑ s < 2 ^ k, #{(l₁, l₂) ∈ range (2 ^ k) ×ˢ range (2 ^ k) | l₁ + l₂ ⋖ s} = 4 ^ k`. -/
theorem sum_card_carrylessAddLe_eq_four_pow (k : ℕ) :
    ∑ s ∈ Finset.range (2 ^ k),
        ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
          fun p ↦ Nat.CarrylessAddLe p.1 p.2 s).card =
      4 ^ k :=
  Nat.card_carrylessAddLe_sum_pow_two k

/-- Exact value of `N_k^{(r)}` for `k ≤ r`: `bchCarrySum r k = 4 ^ k`
(generalizing the paper's `1 ≤ r` assumption to all `r : ℕ` with `k ≤ r`). -/
theorem bchCarrySum_eq_four_pow_of_le {r k : ℕ} (hk : k ≤ r) :
    bchCarrySum r k = 4 ^ k := by
  rw [bchCarrySum_def, ← sum_card_carrylessAddLe_eq_four_pow k]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lt : s < 2 ^ k := Finset.mem_range.mp hs
  have hkr : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hk
  rw [bchCarryCard_def]
  refine Finset.card_nbij' (fun x ↦ (x / 2 ^ r, x % 2 ^ r)) (fun p ↦ 2 ^ r * p.1 + p.2)
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_bchCarrySet_iff] at hx
    rcases hx with ⟨l₁, l₂, hcal, rfl⟩
    have hl₁ : l₁ < 2 ^ k := hcal.lt_two_pow_left hs_lt
    have hl₂r : l₂ < 2 ^ r := lt_of_lt_of_le (hcal.lt_two_pow_right hs_lt) hkr
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range, Nat.mul_comm (2 ^ r) l₁, mul_add_div_two_pow hl₂r,
      mul_add_mod_two_pow hl₂r]
    exact ⟨⟨hl₁, hcal.lt_two_pow_right hs_lt⟩, hcal⟩
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    rw [Finset.mem_coe, mem_bchCarrySet_iff]
    exact ⟨p.1, p.2, hp.2, rfl⟩
  · intro x _; dsimp only; exact Nat.div_add_mod x (2 ^ r)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at hp
    have hp2 : p.2 < 2 ^ r := lt_of_lt_of_le hp.1.2 hkr
    ext <;> dsimp only
    · rw [Nat.mul_comm (2 ^ r) p.1]; exact mul_add_div_two_pow hp2
    · rw [Nat.mul_comm (2 ^ r) p.1]; exact mul_add_mod_two_pow hp2

private lemma bchCarrySet_zero (r : ℕ) : bchCarrySet r 0 = {0} := by
  ext x; rw [mem_bchCarrySet_iff, Finset.mem_singleton]; constructor
  · rintro ⟨l₁, l₂, hcal, rfl⟩
    have := hcal.add_le
    have hl₁ : l₁ = 0 := by omega
    have hl₂ : l₂ = 0 := by omega
    simp [hl₁, hl₂]
  · rintro rfl; exact ⟨0, 0, by decide, by simp⟩

private lemma bchCarrySet_one (r : ℕ) : bchCarrySet r 1 = {0, 1, 2 ^ r} := by
  ext x; rw [mem_bchCarrySet_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨l₁, l₂, hcal, rfl⟩
    have hl₁ : l₁ ≤ 1 := hcal.left_le; have hl₂ : l₂ ≤ 1 := hcal.right_le
    have hsum : l₁ + l₂ ≤ 1 := hcal.add_le
    interval_cases l₁ <;> interval_cases l₂ <;> simp at *
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 0, by decide, by simp⟩
    · exact ⟨0, 1, by decide, by simp⟩
    · exact ⟨1, 0, by decide, by simp⟩

private lemma bchCarryCard_two_mul (r s : ℕ) : bchCarryCard r (2 * s) = bchCarryCard r s := by
  have heq : bchCarrySet r (2 * s) = (bchCarrySet r s).image (· * 2) := by
    rw [show 2 * s = s * 2 ^ 1 + 0 by ring, bchCarrySet_split (by decide : 0 < 2 ^ 1),
      bchCarrySet_zero]
    ext x; simp
  rw [bchCarryCard_def, bchCarryCard_def, heq,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

private lemma bchCarryCard_two_mul_add_one_add_inter {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    bchCarryCard r (2 * s + 1) +
        (bchCarrySet r s ∩ (bchCarrySet r s).image (· + 2 ^ (r - 1))).card =
      3 * bchCarryCard r s := by
  let A := (bchCarrySet r s).image (· * 2)
  let B := (bchCarrySet r s).image (· * 2 + 1)
  let C := (bchCarrySet r s).image (· * 2 + 2 ^ r)
  have heq : bchCarrySet r (2 * s + 1) = (A ∪ C) ∪ B := by
    rw [show 2 * s + 1 = s * 2 ^ 1 + 1 by ring, bchCarrySet_split (by decide : 1 < 2 ^ 1),
      bchCarrySet_one]
    ext x
    simp only [A, B, C, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, rfl | rfl | rfl⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨u, hu, by ring⟩)
      · exact Or.inr ⟨u, hu, by ring⟩
      · exact Or.inl (Or.inr ⟨u, hu, by ring⟩)
    · rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
      · exact ⟨(u, 0), ⟨hu, Or.inl rfl⟩, by ring⟩
      · exact ⟨(u, 2 ^ r), ⟨hu, Or.inr (Or.inr rfl)⟩, by ring⟩
      · exact ⟨(u, 1), ⟨hu, Or.inr (Or.inl rfl)⟩, by ring⟩
  have hpow_even : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  have hdisj : Disjoint (A ∪ C) B := by
    rw [Finset.disjoint_left]; intro x hx hxb
    rcases Finset.mem_image.mp hxb with ⟨u, _, rfl⟩
    rcases Finset.mem_union.mp hx with hxa | hxc
    · rcases Finset.mem_image.mp hxa with ⟨v, _, hv⟩; omega
    · rcases Finset.mem_image.mp hxc with ⟨v, _, hv⟩; rcases hpow_even with ⟨k, hk⟩; omega
  have hinter :
      A ∩ C = (bchCarrySet r s ∩ (bchCarrySet r s).image (· + 2 ^ (r - 1))).image (· * 2) := by
    have h2r : 2 ^ r = 2 ^ (r - 1) * 2 := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]
    ext x; simp only [A, C, Finset.mem_inter, Finset.mem_image]; constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hv_eq⟩⟩; exact ⟨u, ⟨hu, v, hv, by omega⟩, rfl⟩
    · rintro ⟨u, ⟨hu, v, hv, hv_eq⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, by omega⟩⟩
  have hcard_inter :
      (A ∩ C).card = (bchCarrySet r s ∩ (bchCarrySet r s).image (· + 2 ^ (r - 1))).card := by
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  have hA : A.card = bchCarryCard r s := by
    rw [bchCarryCard_def]; exact Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
  have hB : B.card = bchCarryCard r s := by
    rw [bchCarryCard_def]; exact Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
  have hC : C.card = bchCarryCard r s := by
    rw [bchCarryCard_def]; exact Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
  have hsum := Finset.card_union_add_card_inter A C
  rw [bchCarryCard_def, heq, Finset.card_union_of_disjoint hdisj]; linarith

private lemma bchCarryCard_le_inter_add_two_pow {r s' : ℕ} (hs' : s' < 2 ^ (r - 1)) :
    bchCarryCard r s' ≤
      (bchCarrySet r (2 ^ (r - 1) + s') ∩
        (bchCarrySet r (2 ^ (r - 1) + s')).image (· + 2 ^ (r - 1))).card := by
  have hsub :
      (bchCarrySet r s').image (· + 2 ^ (r - 1)) ⊆
        bchCarrySet r (2 ^ (r - 1) + s') ∩
          (bchCarrySet r (2 ^ (r - 1) + s')).image (· + 2 ^ (r - 1)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_bchCarrySet_iff] at hx
    rcases hx with ⟨l₁, l₂, hcal, rfl⟩
    have hl₁ : l₁ < 2 ^ (r - 1) := hcal.lt_two_pow_left hs'
    have hl₂ : l₂ < 2 ^ (r - 1) := hcal.lt_two_pow_right hs'
    have hs_eq : 2 ^ (r - 1) + s' = 1 * 2 ^ (r - 1) + s' := by ring
    have hx_mem : 2 ^ r * l₁ + l₂ ∈ bchCarrySet r (2 ^ (r - 1) + s') := by
      rw [mem_bchCarrySet_iff, hs_eq]
      refine ⟨l₁, l₂, (Nat.carrylessAddLe_split_two_pow hs').mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.div_eq_of_lt hl₁, Nat.div_eq_of_lt hl₂]; decide
      · rwa [Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂]
    have hy_mem : 2 ^ r * l₁ + l₂ + 2 ^ (r - 1) ∈ bchCarrySet r (2 ^ (r - 1) + s') := by
      rw [mem_bchCarrySet_iff, hs_eq]
      refine ⟨l₁, 1 * 2 ^ (r - 1) + l₂,
        (Nat.carrylessAddLe_split_two_pow hs').mpr ⟨?_, ?_⟩, by ring⟩
      · rw [Nat.div_eq_of_lt hl₁, mul_add_div_two_pow hl₂]; decide
      · rw [Nat.mod_eq_of_lt hl₁, mul_add_mod_two_pow hl₂]; exact hcal
    exact Finset.mem_inter.mpr ⟨hy_mem, Finset.mem_image_of_mem _ hx_mem⟩
  calc bchCarryCard r s'
      = ((bchCarrySet r s').image (· + 2 ^ (r - 1))).card := by
          rw [bchCarryCard_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
    _ ≤ _ := Finset.card_le_card hsub

private lemma sum_range_two_pow_mul (k₁ k₂ : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.range (2 ^ k₁ * 2 ^ k₂), f s =
      ∑ q ∈ Finset.range (2 ^ k₁) ×ˢ Finset.range (2 ^ k₂), f (q.1 * 2 ^ k₂ + q.2) := by
  have hk₂_pos : 0 < 2 ^ k₂ := Nat.two_pow_pos k₂
  refine Finset.sum_nbij' (fun s ↦ (s / 2 ^ k₂, s % 2 ^ k₂)) (fun q ↦ q.1 * 2 ^ k₂ + q.2)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_range] at hs
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt s hk₂_pos⟩
  · intro q hq; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    rw [Finset.mem_range]; nlinarith
  · intro s _; dsimp only; exact Nat.div_add_mod' s (2 ^ k₂)
  · intro q hq; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    ext <;> dsimp only
    · exact mul_add_div_two_pow hq.2
    · exact mul_add_mod_two_pow hq.2
  · intro s _; dsimp only; exact congrArg f (Nat.div_add_mod' s (2 ^ k₂)).symm

/-- Upper bound on `N_{r + 1}^{(r)}` for `1 ≤ r`: `bchCarrySum r (r + 1) ≤ 15 * 4 ^ (r - 1)`. -/
theorem bchCarrySum_succ_le {r : ℕ} (hr : 1 ≤ r) :
    bchCarrySum r (r + 1) ≤ 15 * 4 ^ (r - 1) := by
  let interCard : ℕ → ℕ := fun s ↦
    (bchCarrySet r s ∩ (bchCarrySet r s).image (· + 2 ^ (r - 1))).card
  have hsum_even_odd :
      bchCarrySum r (r + 1) =
        ∑ s ∈ Finset.range (2 ^ r), (bchCarryCard r (2 * s) + bchCarryCard r (2 * s + 1)) := by
    rw [bchCarrySum_def, show 2 ^ (r + 1) = 2 ^ r * 2 ^ 1 by simp [Nat.pow_succ],
      sum_range_two_pow_mul r 1 (bchCarryCard r), Finset.sum_product]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.sum_range_succ, Nat.mul_comm s 2]
  have hcomb :
      bchCarrySum r (r + 1) + ∑ s ∈ Finset.range (2 ^ r), interCard s = 4 * bchCarrySum r r := by
    rw [hsum_even_odd, ← Finset.sum_add_distrib, bchCarrySum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have he := bchCarryCard_two_mul r s
    have ho := bchCarryCard_two_mul_add_one_add_inter hr s
    dsimp only [interCard]; omega
  have hinter_ge : 4 ^ (r - 1) ≤ ∑ s ∈ Finset.range (2 ^ r), interCard s := by
    have hsplit_r : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_two]
    rw [hsplit_r, Finset.sum_range_add, ← bchCarrySum_eq_four_pow_of_le (Nat.sub_le r 1),
      bchCarrySum_def]
    calc ∑ s' ∈ Finset.range (2 ^ (r - 1)), bchCarryCard r s'
        ≤ ∑ s' ∈ Finset.range (2 ^ (r - 1)), interCard (2 ^ (r - 1) + s') :=
          Finset.sum_le_sum fun s' hs' ↦
            bchCarryCard_le_inter_add_two_pow (Finset.mem_range.mp hs')
      _ ≤ _ := Nat.le_add_left _ _
  have hNr : bchCarrySum r r = 4 ^ r := bchCarrySum_eq_four_pow_of_le le_rfl
  have hpow4 : 4 ^ r = 4 * 4 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.pow_succ']
  rw [hNr, hpow4] at hcomb
  omega

/-- Submultiplicativity of `bchCarrySum r` under exponent addition:
`bchCarrySum r (k₁ + k₂) ≤ bchCarrySum r k₁ * bchCarrySum r k₂`. -/
theorem bchCarrySum_add_le (r k₁ k₂ : ℕ) :
    bchCarrySum r (k₁ + k₂) ≤ bchCarrySum r k₁ * bchCarrySum r k₂ := by
  rw [bchCarrySum_def, bchCarrySum_def, bchCarrySum_def, Nat.pow_add,
    sum_range_two_pow_mul k₁ k₂ (bchCarryCard r), Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum fun q hq ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
  exact bchCarryCard_split_le hq.2

/-- Integer-division exponential upper bound on `N_m^{(r)}` for `1 ≤ r`:
`((bchCarrySum r m : ℕ) : ℝ) ≤ (15 / 16 : ℝ) ^ (m / (r + 1)) * (4 : ℝ) ^ m`. -/
theorem bchCarrySum_le_pow_div {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ((bchCarrySum r m : ℕ) : ℝ) ≤ (15 / 16 : ℝ) ^ (m / (r + 1)) * (4 : ℝ) ^ m := by
  let t := m / (r + 1)
  let a := m % (r + 1)
  have hm_eq : m = t * (r + 1) + a := by
    rw [Nat.mul_comm t _, Nat.div_add_mod m (r + 1)]
  have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Nat.mod_lt m (Nat.succ_pos r))
  have hsub : ∀ k : ℕ,
      bchCarrySum r (k * (r + 1) + a) ≤ (bchCarrySum r (r + 1)) ^ k * bchCarrySum r a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * (r + 1) + a = (r + 1) + (k * (r + 1) + a) by ring,
        pow_succ', Nat.mul_assoc]
      exact (bchCarrySum_add_le r (r + 1) _).trans (Nat.mul_le_mul_left _ ih)
  have hnat : bchCarrySum r m ≤ (15 * 4 ^ (r - 1)) ^ t * 4 ^ a := by
    rw [hm_eq]
    refine (hsub t).trans ?_
    rw [bchCarrySum_eq_four_pow_of_le ha_le]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bchCarrySum_succ_le hr) t)
  have hreal : ((bchCarrySum r m : ℕ) : ℝ) ≤
      ((15 : ℝ) * (4 : ℝ) ^ (r - 1)) ^ t * (4 : ℝ) ^ a := by exact_mod_cast hnat
  have h16 : (4 : ℝ) ^ (r - 1) * 16 = (4 : ℝ) ^ (r + 1) := by
    calc (4 : ℝ) ^ (r - 1) * 16 = (4 : ℝ) ^ (r - 1) * (4 : ℝ) ^ 2 := by norm_num
      _ = (4 : ℝ) ^ (r - 1 + 2) := (pow_add (4 : ℝ) (r - 1) 2).symm
      _ = (4 : ℝ) ^ (r + 1) := by congr 1; omega
  have hstep : (15 : ℝ) * (4 : ℝ) ^ (r - 1) = (15 / 16 : ℝ) * (4 : ℝ) ^ (r + 1) := by
    rw [← h16]; ring
  refine hreal.trans_eq ?_
  rw [hstep, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.mul_comm (r + 1) t, ← hm_eq]

/-- Repaired real-exponent upper bound on `N_m^{(r)}` for `1 ≤ r`:
`((bchCarrySum r m : ℕ) : ℝ) ≤
  (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ m`. -/
theorem bchCarrySum_le_real {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ((bchCarrySum r m : ℕ) : ℝ) ≤
      (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ m := by
  let t := m / (r + 1)
  have hdiv : m < (r + 1) * (t + 1) := by
    have h1 : (r + 1) * t + m % (r + 1) = m := Nat.div_add_mod m (r + 1)
    have h2 : m % (r + 1) < r + 1 := Nat.mod_lt m (Nat.succ_pos r)
    nlinarith
  have hexp : (m : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show m ≤ (t + 1) * (r + 1) by nlinarith)
  have hrpow :
      (15 / 16 : ℝ) ^ ((t + 1 : ℕ) : ℝ) ≤ (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  have hpow :
      (15 / 16 : ℝ) ^ t ≤ (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
    calc (15 / 16 : ℝ) ^ t
        = (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ (t + 1) := by rw [pow_succ']; ring
      _ = (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((t + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (by norm_num)
  exact (bchCarrySum_le_pow_div hr m).trans
    (mul_le_mul_of_nonneg_right hpow (by positivity))

end Papers.arxiv_2310_04820
