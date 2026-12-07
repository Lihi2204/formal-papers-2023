module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.PolicyIteration

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# The Bland MDP Family, Canonical Policies, Observation 7, and Lemma 8

This module formalizes Section 2 ("Notation" bit operations), Section 3 (the deterministic MDP
family `blandMDP`, Bland edge numbering `blandOrder`, and vertex numbering `blandVertexOrder`),
Definition 6 (`canonicalPolicy`, `IsCanonicalPolicy`), Observation 7 (`pi0_isWeakUnichain`), and
Lemma 8 (`optBlandPolicy_isWeakUnichain`, `optBlandPolicy_isOptimalPolicy`) from Disser and Mosis
(`arXiv:2309.14034v2`), under standard Lean axioms.

## Main declarations

* `bitOf`, `msb`, `lsb`, `luz`, `prevSetBit` and increment/bit characterization lemmas.
* `BlandVertex`, `card_blandVertex`, `blandVertexOrder`, `blandVertexOrder_injective`,
  `aNext`, `bNext`, `blandMDP`, `card_agentEdges_blandMDP`, `isSink_blandMDP`, `policyNext`,
  `isWeakUnichain_blandMDP_of_vertexOrder_lt`, `blandOrder`, `blandOrder_injective`.
* `IsCanonicalPolicy`, `canonicalPolicy`, `isCanonicalPolicy_iff_eq_canonicalPolicy`,
  `canonicalPolicy_injective`, `pi0_isWeakUnichain`, `policyValue_pi0`, `optBlandPolicy`,
  `optBlandPolicy_isWeakUnichain`, `optBlandVal`, `policyValue_optBlandPolicy`,
  `optBlandPolicy_isOptimalPolicy`.

## Source correspondence

* `main_arXiv.tex`: Section 2 Notation (lines 258-264),
  Section 3 construction of `\mathcal{B}_n` and Table 1 `\mathcal{N}_{\mathcal{B}_n}`
  (lines 272-453), Definition 6 (`\label{canonical policy}`, lines 476-494), Observation 7
  (`\label{pi0 is wu for B}`, lines 503-505), Lemma 8 (`\label{opt for B}`, lines 509-521),
  and vertex numbering `\mathcal{N}_V` (line 1621).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

open Filter Set
open scoped BigOperators Matrix

/-! ### Part 1: Bit Operations (Section 2 Notation) -/

section BitOperations

/-- `bitOf x j` is the `0`-indexed `j`-th bit of `x : ℕ` (`x_{j+1}` in `1`-indexed notation). -/
def bitOf (x j : ℕ) : Bool := x.testBit j

theorem bitOf_def (x j : ℕ) : bitOf x j = x.testBit j := by rfl

@[simp, grind =] theorem bitOf_zero (j : ℕ) : bitOf 0 j = false := by
  rw [bitOf_def, Nat.zero_testBit]
@[simp, grind =] theorem bitOf_two_mul_zero (k : ℕ) : bitOf (2 * k) 0 = false := by
  rw [bitOf_def, show 2 * k = Nat.bit false k from (congrFun Nat.bit_false k).symm]
  exact Nat.testBit_bit_zero false k
@[simp, grind =] theorem bitOf_two_mul_add_one_zero (k : ℕ) : bitOf (2 * k + 1) 0 = true := by
  rw [bitOf_def, show 2 * k + 1 = Nat.bit true k from (congrFun Nat.bit_true k).symm]
  exact Nat.testBit_bit_zero true k
@[simp, grind =] theorem bitOf_two_mul_succ (k j : ℕ) : bitOf (2 * k) (j + 1) = bitOf k j := by
  rw [bitOf_def, bitOf_def, show 2 * k = Nat.bit false k from (congrFun Nat.bit_false k).symm]
  exact Nat.testBit_bit_succ j false k
@[simp, grind =] theorem bitOf_two_mul_add_one_succ (k j : ℕ) :
    bitOf (2 * k + 1) (j + 1) = bitOf k j := by
  rw [bitOf_def, bitOf_def, show 2 * k + 1 = Nat.bit true k from (congrFun Nat.bit_true k).symm]
  exact Nat.testBit_bit_succ j true k

theorem bitOf_eq_false_of_le {n x j : ℕ} (hx : x < 2 ^ n) (hjn : n ≤ j) : bitOf x j = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hjn))

theorem eq_of_forall_bitOf_eq {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ i : Fin n, bitOf x i.1 = bitOf y i.1) : x = y := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  by_cases hj : j < n
  · exact h ⟨j, hj⟩
  · have hnj : n ≤ j := Nat.le_of_not_lt hj
    rw [← bitOf_def, ← bitOf_def, bitOf_eq_false_of_le hx hnj, bitOf_eq_false_of_le hy hnj]

theorem sum_bitOf_two_pow {n x : ℕ} (hx : x < 2 ^ n) :
    x = ∑ i : Fin n, if bitOf x i.1 then 2 ^ i.1 else 0 := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hx; subst hx; simp
  | succ n ih =>
    have hx' : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    rw [Fin.sum_univ_succ]
    have htail :
        (∑ i : Fin n, if bitOf x (i.succ).1 then 2 ^ (i.succ).1 else 0) =
          2 * ∑ i : Fin n, if bitOf (x / 2) i.1 then 2 ^ i.1 else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbit : bitOf x (i.1 + 1) = bitOf (x / 2) i.1 := by
        rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
        · rw [show 2 * k / 2 = k by omega, bitOf_two_mul_succ]
        · rw [show (2 * k + 1) / 2 = k by omega, bitOf_two_mul_add_one_succ]
      simp only [Fin.val_succ, hbit, pow_succ']; split_ifs <;> ring
    rw [htail, ← ih hx']
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · simp [show 2 * k / 2 = k by omega]
    · simp [show (2 * k + 1) / 2 = k by omega]; omega

theorem pos_of_bitOf {x j : ℕ} (hj : bitOf x j = true) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at hj
  · exact hx

/-- `msb x` is the `0`-indexed most significant set bit of `x` (`m₁(x) = msb x + 1`). -/
def msb (x : ℕ) : ℕ := Nat.log2 x

theorem msb_def (x : ℕ) : msb x = Nat.log2 x := by rfl
@[simp, grind =] theorem msb_zero : msb 0 = 0 := by rw [msb_def, Nat.log2_zero]
@[simp, grind =] theorem msb_one : msb 1 = 0 := by rw [msb_def]; decide

theorem two_pow_msb_le {x : ℕ} (hx : 0 < x) : 2 ^ msb x ≤ x := by
  rw [msb_def, Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hx.ne'

theorem lt_two_pow_msb_succ (x : ℕ) : x < 2 ^ (msb x + 1) := by
  rw [msb_def, Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) x

theorem bitOf_msb {x : ℕ} (hx : 0 < x) : bitOf x (msb x) = true := by
  rw [bitOf_def, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : 1 ≤ x / 2 ^ msb x :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using two_pow_msb_le hx)
  have h2 : x / 2 ^ msb x < 2 :=
    Nat.div_lt_of_lt_mul (by simpa [pow_succ] using lt_two_pow_msb_succ x)
  rw [show x / 2 ^ msb x = 1 by omega]; decide

theorem bitOf_eq_false_of_msb_lt {x j : ℕ} (hj : msb x < j) : bitOf x j = false := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact bitOf_eq_false_of_le (lt_two_pow_msb_succ x) hj

theorem msb_lt_of_lt_two_pow {n x : ℕ} (hx₀ : 0 < x) (hx : x < 2 ^ n) : msb x < n :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (two_pow_msb_le hx₀) hx)

theorem le_msb_of_bitOf {x j : ℕ} (hj : bitOf x j = true) : j ≤ msb x := by
  by_contra hlt; have hf := bitOf_eq_false_of_msb_lt (lt_of_not_ge hlt)
  rw [hj] at hf; exact absurd hf (by decide)

/-- `lsb x` is the `0`-indexed least significant set bit of `x` (`ℓ₁(x) = lsb x + 1`). -/
def lsb (x : ℕ) : ℕ :=
  if x = 0 then 0 else if x % 2 = 1 then 0 else lsb (x / 2) + 1
termination_by x
decreasing_by omega

@[simp, grind =] theorem lsb_zero : lsb 0 = 0 := by rw [lsb]; simp
@[simp, grind =] theorem lsb_two_mul_add_one (k : ℕ) : lsb (2 * k + 1) = 0 := by
  rw [lsb]; split_ifs <;> omega
@[simp, grind =] theorem lsb_two_mul {k : ℕ} (hk : 0 < k) : lsb (2 * k) = lsb k + 1 := by
  rw [lsb]; split_ifs <;> try omega
  rw [show (2 * k) / 2 = k by omega]

theorem bitOf_eq_false_of_lt_lsb {x j : ℕ} (hj : j < lsb x) : bitOf x j = false := by
  induction x using Nat.strong_induction_on generalizing j with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx; · simp
    · rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · rw [lsb_two_mul (by omega)] at hj
        rcases j with _ | j; · exact bitOf_two_mul_zero k
        · rw [bitOf_two_mul_succ]; exact ih k (by omega) (by omega)
      · rw [lsb_two_mul_add_one] at hj; omega

theorem bitOf_lsb {x : ℕ} (hx : 0 < x) : bitOf x (lsb x) = true := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · rw [lsb_two_mul (by omega), bitOf_two_mul_succ]; exact ih k (by omega) (by omega)
    · rw [lsb_two_mul_add_one, bitOf_two_mul_add_one_zero]

theorem lsb_le_msb {x : ℕ} (hx : 0 < x) : lsb x ≤ msb x := le_msb_of_bitOf (bitOf_lsb hx)

theorem lsb_lt_of_lt_two_pow {n x : ℕ} (hn : 1 ≤ n) (hx : x < 2 ^ n) : lsb x < n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx₀
  · rw [lsb_zero]; omega
  · exact lt_of_le_of_lt (lsb_le_msb hx₀) (msb_lt_of_lt_two_pow hx₀ hx)

theorem lsb_le_of_bitOf {x j : ℕ} (hj : bitOf x j = true) : lsb x ≤ j := by
  by_contra hlt; have hf := bitOf_eq_false_of_lt_lsb (lt_of_not_ge hlt)
  rw [hj] at hf; exact absurd hf (by decide)

theorem lsb_eq_zero_iff {x : ℕ} (hx : 0 < x) : lsb x = 0 ↔ x % 2 = 1 := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [lsb_two_mul (by omega)]; omega
  · rw [lsb_two_mul_add_one]; omega

/-- `luz x` is the `0`-indexed least unset bit of `x` (`ℓ₀(x) = luz x + 1`). -/
def luz (x : ℕ) : ℕ := lsb (x + 1)

theorem luz_def (x : ℕ) : luz x = lsb (x + 1) := by rfl
theorem lsb_add_one_eq_luz (x : ℕ) : lsb (x + 1) = luz x := by rfl

theorem luz_eq_zero_of_even {x : ℕ} (hx : x % 2 = 0) : luz x = 0 :=
  (lsb_eq_zero_iff (by omega)).mpr (by omega)

theorem luz_pos_of_odd {x : ℕ} (hx : x % 2 = 1) : 0 < luz x := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · omega
  · rw [luz_def, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, lsb_two_mul (by omega)]; omega

theorem luz_lt_of_lt_two_pow_sub_one {n x : ℕ} (hx : x < 2 ^ n - 1) : luz x < n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hx
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact lsb_lt_of_lt_two_pow hn (by omega)

private theorem bit_add_one_spec (x : ℕ) :
    (∀ j < luz x, bitOf x j = true) ∧ bitOf x (luz x) = false ∧
      (∀ j < luz x, bitOf (x + 1) j = false) ∧ bitOf (x + 1) (luz x) = true ∧
      (∀ j, luz x < j → bitOf (x + 1) j = bitOf x j) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · rw [luz_eq_zero_of_even (by omega)]
      refine ⟨fun _ h ↦ by omega, bitOf_two_mul_zero k, fun _ h ↦ by omega,
        bitOf_two_mul_add_one_zero k, fun j hj ↦ ?_⟩
      rcases j with _ | j'
      · omega
      · rw [bitOf_two_mul_add_one_succ, bitOf_two_mul_succ]
    · have hluz : luz (2 * k + 1) = luz k + 1 := by
        rw [luz_def, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, lsb_two_mul (by omega), luz_def]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih k (by omega)
      have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hluz]
      refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
      · rcases j with _ | j; · exact bitOf_two_mul_add_one_zero k
        · rw [bitOf_two_mul_add_one_succ]; exact h1 j (by omega)
      · rw [bitOf_two_mul_add_one_succ]; exact h2
      · rcases j with _ | j
        · rw [heq]; exact bitOf_two_mul_zero (k + 1)
        · rw [heq, bitOf_two_mul_succ]; exact h3 j (by omega)
      · rw [heq, bitOf_two_mul_succ]; exact h4
      · rcases j with _ | j'; · omega
        · rw [heq, bitOf_two_mul_succ, bitOf_two_mul_add_one_succ]; exact h5 j' (by omega)

theorem bitOf_of_lt_luz {x j : ℕ} (hj : j < luz x) : bitOf x j = true :=
  (bit_add_one_spec x).1 j hj
theorem bitOf_luz (x : ℕ) : bitOf x (luz x) = false := (bit_add_one_spec x).2.1
theorem bitOf_add_one_of_lt_luz {x j : ℕ} (hj : j < luz x) : bitOf (x + 1) j = false :=
  (bit_add_one_spec x).2.2.1 j hj
theorem bitOf_add_one_luz (x : ℕ) : bitOf (x + 1) (luz x) = true := (bit_add_one_spec x).2.2.2.1
theorem bitOf_add_one_of_luz_lt {x j : ℕ} (hj : luz x < j) : bitOf (x + 1) j = bitOf x j :=
  (bit_add_one_spec x).2.2.2.2 j hj

theorem bitOf_add_one_zero_of_even {x : ℕ} (hx : x % 2 = 0) :
    bitOf x 0 = false ∧ bitOf (x + 1) 0 = true := by
  have hl : luz x = 0 := luz_eq_zero_of_even hx
  exact ⟨hl ▸ bitOf_luz x, hl ▸ bitOf_add_one_luz x⟩

theorem bitOf_add_one_succ_of_even {x j : ℕ} (hx : x % 2 = 0) :
    bitOf (x + 1) (j + 1) = bitOf x (j + 1) :=
  bitOf_add_one_of_luz_lt (by rw [luz_eq_zero_of_even hx]; omega)

theorem msb_le_msb_add_one (x : ℕ) : msb x ≤ msb (x + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx; · simp
  · by_contra hlt
    have h1 := lt_two_pow_msb_succ (x + 1); have h3 := two_pow_msb_le hx
    have h2 : 2 ^ (msb (x + 1) + 1) ≤ 2 ^ msb x :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem msb_add_one_of_even {x : ℕ} (hx₀ : 0 < x) (hx : x % 2 = 0) : msb (x + 1) = msb x := by
  refine le_antisymm ?_ (msb_le_msb_add_one x)
  by_contra hlt; have hlt' : msb x < msb (x + 1) := lt_of_not_ge hlt
  have hbit := bitOf_msb (show 0 < x + 1 by omega)
  rw [bitOf_add_one_of_luz_lt (by rw [luz_eq_zero_of_even hx]; omega)] at hbit
  have hf := bitOf_eq_false_of_msb_lt hlt'; rw [hbit] at hf; exact absurd hf (by decide)

theorem msb_lt_luz_or_luz_lt_msb {x : ℕ} (hx : 0 < x) : msb x < luz x ∨ luz x < msb x := by
  refine lt_or_gt_of_ne fun heq ↦ ?_
  have h1 := bitOf_msb hx; rw [heq, bitOf_luz] at h1; exact absurd h1 (by decide)

theorem msb_add_one_of_luz_lt {x : ℕ} (h : luz x < msb x) : msb (x + 1) = msb x := by
  refine le_antisymm ?_ (msb_le_msb_add_one x)
  by_contra hlt; have hlt' : msb x < msb (x + 1) := lt_of_not_ge hlt
  have hbit := bitOf_msb (show 0 < x + 1 by omega)
  rw [bitOf_add_one_of_luz_lt (lt_trans h hlt')] at hbit
  have hf := bitOf_eq_false_of_msb_lt hlt'; rw [hbit] at hf; exact absurd hf (by decide)

theorem luz_eq_msb_add_one_of_msb_lt {x : ℕ} (hx : 0 < x) (h : msb x < luz x) :
    luz x = msb x + 1 ∧ msb (x + 1) = luz x := by
  have hle : x + 1 ≤ 2 ^ (msb x + 1) := lt_two_pow_msb_succ x
  have hge : 2 ^ luz x ≤ x + 1 := by
    by_contra hlt; have hfb := bitOf_eq_false_of_le (lt_of_not_ge hlt) le_rfl
    rw [bitOf_add_one_luz x] at hfb; exact absurd hfb (by decide)
  have hluz_le : luz x ≤ msb x + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans hge hle)
  have hluz_eq : luz x = msb x + 1 := by omega
  have hmsb_le : msb (x + 1) ≤ luz x := by
    by_contra hgt; have hlt' : msb x + 1 < msb (x + 1) := hluz_eq ▸ lt_of_not_ge hgt
    have hfalse := bitOf_eq_false_of_le
      (lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by decide) hlt')) le_rfl
    rw [bitOf_msb (by omega)] at hfalse; exact absurd hfalse (by decide)
  exact ⟨hluz_eq, le_antisymm hmsb_le (le_msb_of_bitOf (bitOf_add_one_luz x))⟩

/-- `prevSetBit x i` is the `0`-indexed counterpart of `L(i + 1, x)` (`main_arXiv.tex:262`). -/
def prevSetBit (x i : ℕ) : ℕ :=
  ((Finset.range (i - 1)).filter fun j ↦ bitOf x j = true).sup id

theorem prevSetBit_def (x i : ℕ) :
    prevSetBit x i = ((Finset.range (i - 1)).filter fun j ↦ bitOf x j = true).sup id := by rfl

theorem prevSetBit_le (x : ℕ) {i : ℕ} (hi : 2 ≤ i) : prevSetBit x i ≤ i - 2 := by
  rw [prevSetBit_def, Finset.sup_le_iff]; intro j hj
  have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; dsimp; omega

theorem le_prevSetBit {x i j : ℕ} (hj : j + 1 < i) (hbit : bitOf x j = true) :
    j ≤ prevSetBit x i := by
  rw [prevSetBit_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbit⟩)

theorem bitOf_prevSetBit {x i : ℕ} (hpos : 0 < prevSetBit x i) :
    bitOf x (prevSetBit x i) = true := by
  let S := (Finset.range (i - 1)).filter fun j ↦ bitOf x j = true
  have hS : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : prevSetBit x i = 0 := by simp [prevSetBit_def, S, hemp]
    omega
  obtain ⟨j, hjS, hmax⟩ := S.exists_mem_eq_sup hS id
  change prevSetBit x i = j at hmax; rw [hmax]; exact (Finset.mem_filter.mp hjS).2

theorem bitOf_eq_false_of_prevSetBit_lt {x i j : ℕ} (h1 : prevSetBit x i < j) (h2 : j + 1 < i) :
    bitOf x j = false := by
  by_contra htrue
  have hbit : bitOf x j = true := by cases h : bitOf x j <;> simp_all
  have := le_prevSetBit h2 hbit; omega

theorem prevSetBit_eq_zero_iff {x i : ℕ} :
    prevSetBit x i = 0 ↔ ∀ j, 0 < j → j + 1 < i → bitOf x j = false := by
  constructor
  · intro h0 j hj1 hj2; exact bitOf_eq_false_of_prevSetBit_lt (h0 ▸ hj1) hj2
  · intro hall; rw [prevSetBit_def, show (0 : ℕ) = ⊥ from rfl, Finset.sup_eq_bot_iff]
    intro j hj; have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hjbit := (Finset.mem_filter.mp hj).2; by_contra hne
    have hf := hall j (Nat.pos_of_ne_zero hne) (by omega)
    rw [hjbit] at hf; exact absurd hf (by decide)

theorem prevSetBit_eq_max' {x i : ℕ} (hi : 2 ≤ i) :
    prevSetBit x i =
      ((Finset.range (i - 1)).filter fun j ↦ j = 0 ∨ bitOf x j = true).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩ := by
  let T := (Finset.range (i - 1)).filter fun j ↦ j = 0 ∨ bitOf x j = true
  have hT : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [prevSetBit_def, Finset.sup_le_iff]; intro j hj
    exact Finset.le_max' T j (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1, Or.inr (Finset.mem_filter.mp hj).2⟩)
  · rw [Finset.max'_le_iff T hT]; intro j hj
    rcases (Finset.mem_filter.mp hj).2 with rfl | hbit
    · exact Nat.zero_le _
    · exact le_prevSetBit (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega) hbit

end BitOperations

/-! ### Part 2: Vertices, Vertex Order, `blandMDP`, and `blandOrder` (Section 3, Table 1) -/

section BlandConstruction

/-- Vertices of the deterministic Bland MDP `mathcal{B}_n`. -/
inductive BlandVertex (n : ℕ) where
  | t | a (i : Fin n) | b (i : Fin n) | d | s
  deriving DecidableEq, Repr

/-- Equivalence between `BlandVertex n` and a sum of standard finite types. -/
def blandVertexEquiv (n : ℕ) : BlandVertex n ≃ Unit ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Unit where
  toFun
    | .t => Sum.inl () | .a i => Sum.inr (Sum.inl i) | .b i => Sum.inr (Sum.inr (Sum.inl i))
    | .d => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl () => .t | Sum.inr (Sum.inl i) => .a i | Sum.inr (Sum.inr (Sum.inl i)) => .b i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | i | ⟨⟩ | ⟨⟩ <;> rfl

instance instFintypeBlandVertex (n : ℕ) : Fintype (BlandVertex n) :=
  Fintype.ofEquiv _ (blandVertexEquiv n).symm

/-- `|V_{mathcal{B}_n}| = 2n + 3`. -/
theorem card_blandVertex (n : ℕ) : Fintype.card (BlandVertex n) = 2 * n + 3 := by
  rw [Fintype.card_congr (blandVertexEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

/-- Vertex numbering `mathcal{N}_V : V_{mathcal{B}_n} → {1, ..., 2n + 3}` (`main_arXiv.tex:1621`).
-/
def blandVertexOrder (n : ℕ) : BlandVertex n → ℕ
  | .t => 1 | .a i => 2 * i.1 + 2 | .b i => 2 * i.1 + 3 | .d => 2 * n + 2 | .s => 2 * n + 3

theorem blandVertexOrder_def (n : ℕ) :
    blandVertexOrder n = fun v ↦ match v with
      | .t => 1 | .a i => 2 * i.1 + 2 | .b i => 2 * i.1 + 3
      | .d => 2 * n + 2 | .s => 2 * n + 3 := by rfl

@[simp, grind =] theorem blandVertexOrder_t (n : ℕ) : blandVertexOrder n .t = 1 := by rfl
@[simp, grind =] theorem blandVertexOrder_a (n : ℕ) (i : Fin n) :
    blandVertexOrder n (.a i) = 2 * i.1 + 2 := by rfl
@[simp, grind =] theorem blandVertexOrder_b (n : ℕ) (i : Fin n) :
    blandVertexOrder n (.b i) = 2 * i.1 + 3 := by rfl
@[simp, grind =] theorem blandVertexOrder_d (n : ℕ) : blandVertexOrder n .d = 2 * n + 2 := by rfl
@[simp, grind =] theorem blandVertexOrder_s (n : ℕ) : blandVertexOrder n .s = 2 * n + 3 := by rfl

theorem blandVertexOrder_injective (n : ℕ) : Function.Injective (blandVertexOrder n) := by
  intro u v huv
  cases u with
  | t | d | s =>
    cases v <;> simp only [blandVertexOrder_t, blandVertexOrder_a, blandVertexOrder_b,
      blandVertexOrder_d, blandVertexOrder_s] at huv
    all_goals
      first
      | rfl
      | (rename_i j; have := j.isLt; omega)
      | omega
  | a i | b i =>
    cases v <;> simp only [blandVertexOrder_t, blandVertexOrder_a, blandVertexOrder_b,
      blandVertexOrder_d, blandVertexOrder_s] at huv
    all_goals
      first
      | (rename_i j
         first
         | exact congrArg BlandVertex.a (Fin.ext (by omega))
         | exact congrArg BlandVertex.b (Fin.ext (by omega))
         | (have := i.isLt; have := j.isLt; omega))
      | (have := i.isLt; omega)

theorem blandVertexOrder_bounds (n : ℕ) (v : BlandVertex n) :
    1 ≤ blandVertexOrder n v ∧ blandVertexOrder n v ≤ 2 * n + 3 := by
  cases v with
  | t => simp
  | a i | b i => have := i.isLt; simp only [blandVertexOrder_a, blandVertexOrder_b]; omega
  | d | s => simp only [blandVertexOrder_d, blandVertexOrder_s]; omega

theorem blandVertexOrder_le_of_ne_s {n : ℕ} {v : BlandVertex n} (hv : v ≠ .s) :
    blandVertexOrder n v ≤ 2 * n + 2 := by
  cases v with
  | s => exact absurd rfl hv
  | a i | b i => have := i.isLt; simp only [blandVertexOrder_a, blandVertexOrder_b]; omega
  | t | d => simp

/-- Next `a`-chain vertex `a_{i+1}` (`a_{n+1} := s`). -/
def aNext {n : ℕ} (i : Fin n) : BlandVertex n :=
  if h : i.1 + 1 < n then .a ⟨i.1 + 1, h⟩ else .s

/-- Next `b`-chain vertex `b_{i+1}` (`b_{n+1} := d`). -/
def bNext {n : ℕ} (i : Fin n) : BlandVertex n :=
  if h : i.1 + 1 < n then .b ⟨i.1 + 1, h⟩ else .d

theorem aNext_def {n : ℕ} (i : Fin n) :
    aNext i = if h : i.1 + 1 < n then .a ⟨i.1 + 1, h⟩ else .s := by rfl
theorem bNext_def {n : ℕ} (i : Fin n) :
    bNext i = if h : i.1 + 1 < n then .b ⟨i.1 + 1, h⟩ else .d := by rfl

theorem aNext_of_lt {n : ℕ} {i : Fin n} (h : i.1 + 1 < n) : aNext i = .a ⟨i.1 + 1, h⟩ := by
  simp [aNext_def, h]
theorem aNext_of_eq {n : ℕ} {i : Fin n} (h : ¬ i.1 + 1 < n) : aNext i = .s := by
  simp [aNext_def, h]
theorem bNext_of_lt {n : ℕ} {i : Fin n} (h : i.1 + 1 < n) : bNext i = .b ⟨i.1 + 1, h⟩ := by
  simp [bNext_def, h]
theorem bNext_of_eq {n : ℕ} {i : Fin n} (h : ¬ i.1 + 1 < n) : bNext i = .d := by
  simp [bNext_def, h]

@[simp] theorem aNext_ne_t {n : ℕ} (i : Fin n) : aNext i ≠ .t := by
  rw [aNext_def]; split_ifs <;> simp
@[simp] theorem bNext_ne_t {n : ℕ} (i : Fin n) : bNext i ≠ .t := by
  rw [bNext_def]; split_ifs <;> simp
@[simp] theorem aNext_ne_b {n : ℕ} (i j : Fin n) : aNext i ≠ .b j := by
  rw [aNext_def]; split_ifs <;> simp
@[simp] theorem bNext_ne_a {n : ℕ} (i j : Fin n) : bNext i ≠ .a j := by
  rw [bNext_def]; split_ifs <;> simp
@[simp] theorem aNext_ne_bNext {n : ℕ} (i : Fin n) : aNext i ≠ bNext i := by
  rw [aNext_def, bNext_def]; split_ifs <;> simp

theorem blandVertexOrder_a_lt_aNext {n : ℕ} (i : Fin n) :
    blandVertexOrder n (.a i) < blandVertexOrder n (aNext i) := by
  have := i.isLt; rw [aNext_def]; split_ifs <;>
    simp only [blandVertexOrder_a, blandVertexOrder_s] <;> omega

theorem blandVertexOrder_b_lt_aNext {n : ℕ} (i : Fin n) :
    blandVertexOrder n (.b i) < blandVertexOrder n (aNext i) := by
  have := i.isLt; rw [aNext_def]; split_ifs <;>
    simp only [blandVertexOrder_b, blandVertexOrder_a, blandVertexOrder_s] <;> omega

theorem blandVertexOrder_b_lt_bNext {n : ℕ} (i : Fin n) :
    blandVertexOrder n (.b i) < blandVertexOrder n (bNext i) := by
  have := i.isLt; rw [bNext_def]; split_ifs <;>
    simp only [blandVertexOrder_b, blandVertexOrder_d] <;> omega

private inductive BlandEdgeTag (n : ℕ) where
  | travel (i : Fin n) | enter (i : Fin n) | skip (i : Fin n) | board (i : Fin n)
  | stay (i : Fin n) | leave (i : Fin n) | dummy | sink
  deriving DecidableEq

private def blandEdgeTagEquiv (n : ℕ) : BlandEdgeTag n ≃ (Fin 6 × Fin n) ⊕ Bool where
  toFun
    | .travel i => Sum.inl (0, i) | .enter i => Sum.inl (1, i) | .skip i => Sum.inl (2, i)
    | .board i => Sum.inl (3, i) | .stay i => Sum.inl (4, i) | .leave i => Sum.inl (5, i)
    | .dummy => Sum.inr false | .sink => Sum.inr true
  invFun
    | Sum.inl (0, i) => .travel i | Sum.inl (1, i) => .enter i | Sum.inl (2, i) => .skip i
    | Sum.inl (3, i) => .board i | Sum.inl (4, i) => .stay i | Sum.inl (5, i) => .leave i
    | Sum.inr false => .dummy | Sum.inr true => .sink
  left_inv e := by cases e <;> rfl
  right_inv x := by
    rcases x with ⟨k, i⟩ | b
    · fin_cases k <;> rfl
    · cases b <;> rfl

private instance (n : ℕ) : Fintype (BlandEdgeTag n) :=
  Fintype.ofEquiv _ (blandEdgeTagEquiv n).symm

private lemma card_blandEdgeTag (n : ℕ) : Fintype.card (BlandEdgeTag n) = 6 * n + 2 := by
  rw [Fintype.card_congr (blandEdgeTagEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

private def blandEdgePair {n : ℕ} : BlandEdgeTag n → BlandVertex n × (BlandVertex n ⊕ Empty)
  | .travel i => (.t, Sum.inl (.a i)) | .enter i => (.a i, Sum.inl (.b i))
  | .skip i => (.a i, Sum.inl (aNext i)) | .board i => (.a i, Sum.inl .t)
  | .stay i => (.b i, Sum.inl (bNext i)) | .leave i => (.b i, Sum.inl (aNext i))
  | .dummy => (.d, Sum.inl .s) | .sink => (.s, Sum.inl .s)

private def blandOrderFun (n : ℕ) : BlandVertex n × (BlandVertex n ⊕ Empty) → ℕ
  | (.t, Sum.inl (.a i)) => i.1 + 1 | (.a i, Sum.inl (.b _)) => n + 1 + 5 * i.1
  | (.a i, Sum.inl (.a _)) | (.a i, Sum.inl .s) => n + 2 + 5 * i.1
  | (.a i, Sum.inl .t) => n + 3 + 5 * i.1
  | (.b i, Sum.inl (.b _)) | (.b i, Sum.inl .d) => n + 4 + 5 * i.1
  | (.b i, Sum.inl (.a _)) | (.b i, Sum.inl .s) => n + 5 + 5 * i.1
  | (.d, Sum.inl .s) => 6 * n + 1 | (.s, Sum.inl .s) => 6 * n + 2 | _ => 0

private def blandOrderTagVal (n : ℕ) : BlandEdgeTag n → ℕ
  | .travel i => i.1 + 1 | .enter i => n + 1 + 5 * i.1 | .skip i => n + 2 + 5 * i.1
  | .board i => n + 3 + 5 * i.1 | .stay i => n + 4 + 5 * i.1 | .leave i => n + 5 + 5 * i.1
  | .dummy => 6 * n + 1 | .sink => 6 * n + 2

private lemma blandOrderFun_blandEdgePair (n : ℕ) (t : BlandEdgeTag n) :
    blandOrderFun n (blandEdgePair t) = blandOrderTagVal n t := by
  cases t with
  | skip i | leave i => dsimp [blandEdgePair]; rw [aNext_def]; split_ifs <;> rfl
  | stay i => dsimp [blandEdgePair]; rw [bNext_def]; split_ifs <;> rfl
  | _ => rfl

private lemma blandOrderTagVal_injective (n : ℕ) : Function.Injective (blandOrderTagVal n) := by
  intro t₁ t₂ heq
  cases t₁ with
  | dummy | sink =>
    cases t₂ <;> simp only [blandOrderTagVal] at heq
    all_goals
      first
      | rfl
      | (rename_i j; have := j.isLt; omega)
      | omega
  | _ =>
    rename_i i
    cases t₂ <;> simp only [blandOrderTagVal] at heq
    all_goals
      first
      | (rename_i j
         first
         | exact congrArg BlandEdgeTag.travel (Fin.ext (by omega))
         | exact congrArg BlandEdgeTag.enter (Fin.ext (by omega))
         | exact congrArg BlandEdgeTag.skip (Fin.ext (by omega))
         | exact congrArg BlandEdgeTag.board (Fin.ext (by omega))
         | exact congrArg BlandEdgeTag.stay (Fin.ext (by omega))
         | exact congrArg BlandEdgeTag.leave (Fin.ext (by omega))
         | (have := i.isLt; have := j.isLt; omega))
      | (have := i.isLt; omega)

private lemma blandEdgePair_injective (n : ℕ) :
    Function.Injective (blandEdgePair (n := n)) := fun e₁ e₂ h ↦
  blandOrderTagVal_injective n (by
    rw [← blandOrderFun_blandEdgePair, ← blandOrderFun_blandEdgePair, h])

private def blandAgentEdges (n : ℕ) : Finset (BlandVertex n × (BlandVertex n ⊕ Empty)) :=
  Finset.univ.image (blandEdgePair (n := n))

private noncomputable def blandReward (n : ℕ) (u : BlandVertex n) (v : BlandVertex n ⊕ Empty) :
    ℝ :=
  match u, v with
  | .a i, Sum.inl (.b _) => (2 : ℝ) ^ (i.1 + 1)
  | .a i, Sum.inl .t => -(2 : ℝ) ^ (i.1 + 1) + 5 / 4
  | .b _, Sum.inl (.b _) | .b _, Sum.inl .d => 3 / 4
  | _, _ => 0

/-- The deterministic Bland Markov decision process `mathcal{B}_n`
(`n ≥ 1`, `main_arXiv.tex:272-427`). -/
noncomputable def blandMDP (n : ℕ) (hn : 1 ≤ n) : MDP (BlandVertex n) Empty where
  agentEdges := blandAgentEdges n
  randEdges := ∅
  reward := blandReward n
  prob r _ := r.elim
  agent_out_nonempty u := by
    cases u with
    | t => exact ⟨_, Finset.mem_image.mpr ⟨BlandEdgeTag.travel ⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    | a i => exact ⟨_, Finset.mem_image.mpr ⟨BlandEdgeTag.enter i, Finset.mem_univ _, rfl⟩⟩
    | b i => exact ⟨_, Finset.mem_image.mpr ⟨BlandEdgeTag.leave i, Finset.mem_univ _, rfl⟩⟩
    | d => exact ⟨_, Finset.mem_image.mpr ⟨BlandEdgeTag.dummy, Finset.mem_univ _, rfl⟩⟩
    | s => exact ⟨_, Finset.mem_image.mpr ⟨BlandEdgeTag.sink, Finset.mem_univ _, rfl⟩⟩
  rand_out_nonempty r := r.elim
  prob_nonneg r _ := r.elim
  prob_eq_zero_of_notMem r _ _ := r.elim
  prob_sum_one r := r.elim

section BlandMDPAPI

variable {n : ℕ} {hn : 1 ≤ n}

@[simp] theorem travel_mem_agentEdges (i : Fin n) :
    (.t, Sum.inl (.a i)) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.travel i, Finset.mem_univ _, rfl⟩
@[simp] theorem enter_mem_agentEdges (i : Fin n) :
    (.a i, Sum.inl (.b i)) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.enter i, Finset.mem_univ _, rfl⟩
@[simp] theorem skip_mem_agentEdges (i : Fin n) :
    (.a i, Sum.inl (aNext i)) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.skip i, Finset.mem_univ _, rfl⟩
@[simp] theorem board_mem_agentEdges (i : Fin n) :
    (.a i, Sum.inl .t) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.board i, Finset.mem_univ _, rfl⟩
@[simp] theorem stay_mem_agentEdges (i : Fin n) :
    (.b i, Sum.inl (bNext i)) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.stay i, Finset.mem_univ _, rfl⟩
@[simp] theorem leave_mem_agentEdges (i : Fin n) :
    (.b i, Sum.inl (aNext i)) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.leave i, Finset.mem_univ _, rfl⟩
@[simp] theorem dummy_mem_agentEdges : (.d, Sum.inl .s) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.dummy, Finset.mem_univ _, rfl⟩
@[simp] theorem sink_mem_agentEdges : (.s, Sum.inl .s) ∈ (blandMDP n hn).agentEdges :=
  Finset.mem_image.mpr ⟨BlandEdgeTag.sink, Finset.mem_univ _, rfl⟩

/-- Travel pointer edge `(.t, .a i)`. -/
def travelEdge (i : Fin n) : (blandMDP n hn).AgentEdge :=
  ⟨(.t, Sum.inl (.a i)), travel_mem_agentEdges i⟩
/-- Enter edge `(.a i, .b i)`. -/
def enterEdge (i : Fin n) : (blandMDP n hn).AgentEdge :=
  ⟨(.a i, Sum.inl (.b i)), enter_mem_agentEdges i⟩
/-- Skip edge `(.a i, aNext i)`. -/
def skipEdge (i : Fin n) : (blandMDP n hn).AgentEdge :=
  ⟨(.a i, Sum.inl (aNext i)), skip_mem_agentEdges i⟩
/-- Board edge `(.a i, .t)`. -/
def boardEdge (i : Fin n) : (blandMDP n hn).AgentEdge :=
  ⟨(.a i, Sum.inl .t), board_mem_agentEdges i⟩
/-- Stay edge `(.b i, bNext i)`. -/
def stayEdge (i : Fin n) : (blandMDP n hn).AgentEdge :=
  ⟨(.b i, Sum.inl (bNext i)), stay_mem_agentEdges i⟩
/-- Leave edge `(.b i, aNext i)`. -/
def leaveEdge (i : Fin n) : (blandMDP n hn).AgentEdge :=
  ⟨(.b i, Sum.inl (aNext i)), leave_mem_agentEdges i⟩
/-- Dummy edge `(.d, .s)`. -/
def dummyEdge : (blandMDP n hn).AgentEdge := ⟨(.d, Sum.inl .s), dummy_mem_agentEdges⟩
/-- Sink self-loop `(.s, .s)`. -/
def sinkLoop : (blandMDP n hn).AgentEdge := ⟨(.s, Sum.inl .s), sink_mem_agentEdges⟩

@[simp, grind =] theorem travelEdge_val (i : Fin n) :
    (travelEdge (hn := hn) i).1 = (.t, Sum.inl (.a i)) := by rfl
@[simp, grind =] theorem enterEdge_val (i : Fin n) :
    (enterEdge (hn := hn) i).1 = (.a i, Sum.inl (.b i)) := by rfl
@[simp, grind =] theorem skipEdge_val (i : Fin n) :
    (skipEdge (hn := hn) i).1 = (.a i, Sum.inl (aNext i)) := by rfl
@[simp, grind =] theorem boardEdge_val (i : Fin n) :
    (boardEdge (hn := hn) i).1 = (.a i, Sum.inl .t) := by rfl
@[simp, grind =] theorem stayEdge_val (i : Fin n) :
    (stayEdge (hn := hn) i).1 = (.b i, Sum.inl (bNext i)) := by rfl
@[simp, grind =] theorem leaveEdge_val (i : Fin n) :
    (leaveEdge (hn := hn) i).1 = (.b i, Sum.inl (aNext i)) := by rfl
@[simp, grind =] theorem dummyEdge_val : (dummyEdge (hn := hn)).1 = (.d, Sum.inl .s) := by rfl
@[simp, grind =] theorem sinkLoop_val : (sinkLoop (hn := hn)).1 = (.s, Sum.inl .s) := by rfl

theorem mem_agentEdges_t_iff (v : BlandVertex n ⊕ Empty) :
    (.t, v) ∈ (blandMDP n hn).agentEdges ↔ ∃ i : Fin n, v = Sum.inl (.a i) := by
  refine ⟨fun hv ↦ ?_, fun ⟨i, h⟩ ↦ h ▸ travel_mem_agentEdges i⟩
  rcases Finset.mem_image.mp hv with ⟨tag, _, htag⟩
  cases tag <;> simp only [blandEdgePair, Prod.mk.injEq] at htag
  · exact ⟨_, htag.2.symm⟩
  all_goals exact absurd htag.1 (by simp)

theorem mem_agentEdges_a_iff (i : Fin n) (v : BlandVertex n ⊕ Empty) :
    (.a i, v) ∈ (blandMDP n hn).agentEdges ↔
      v = Sum.inl (.b i) ∨ v = Sum.inl (aNext i) ∨ v = Sum.inl .t := by
  refine ⟨fun hv ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  rcases Finset.mem_image.mp hv with ⟨tag, _, htag⟩
  cases tag <;> simp only [blandEdgePair, Prod.mk.injEq] at htag
  · exact absurd htag.1 (by simp)
  · cases BlandVertex.a.inj htag.1; exact Or.inl htag.2.symm
  · cases BlandVertex.a.inj htag.1; exact Or.inr (Or.inl htag.2.symm)
  · cases BlandVertex.a.inj htag.1; exact Or.inr (Or.inr htag.2.symm)
  all_goals exact absurd htag.1 (by simp)

theorem mem_agentEdges_b_iff (i : Fin n) (v : BlandVertex n ⊕ Empty) :
    (.b i, v) ∈ (blandMDP n hn).agentEdges ↔
      v = Sum.inl (bNext i) ∨ v = Sum.inl (aNext i) := by
  refine ⟨fun hv ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rcases Finset.mem_image.mp hv with ⟨tag, _, htag⟩
  cases tag <;> simp only [blandEdgePair, Prod.mk.injEq] at htag
  case stay j => cases BlandVertex.b.inj htag.1; exact Or.inl htag.2.symm
  case leave j => cases BlandVertex.b.inj htag.1; exact Or.inr htag.2.symm
  all_goals exact absurd htag.1 (by simp)

theorem mem_agentEdges_d_iff (v : BlandVertex n ⊕ Empty) :
    (.d, v) ∈ (blandMDP n hn).agentEdges ↔ v = Sum.inl .s := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ dummy_mem_agentEdges⟩
  rcases Finset.mem_image.mp hv with ⟨tag, _, htag⟩
  cases tag <;> simp only [blandEdgePair, Prod.mk.injEq] at htag
  case dummy => exact htag.2.symm
  all_goals exact absurd htag.1 (by simp)

theorem mem_agentEdges_s_iff (v : BlandVertex n ⊕ Empty) :
    (.s, v) ∈ (blandMDP n hn).agentEdges ↔ v = Sum.inl .s := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ sink_mem_agentEdges⟩
  rcases Finset.mem_image.mp hv with ⟨tag, _, htag⟩
  cases tag <;> simp only [blandEdgePair, Prod.mk.injEq] at htag
  case sink => exact htag.2.symm
  all_goals exact absurd htag.1 (by simp)

@[simp, grind =] theorem reward_travel (i : Fin n) :
    (blandMDP n hn).reward .t (Sum.inl (.a i)) = 0 := by rfl
@[simp, grind =] theorem reward_enter (i : Fin n) :
    (blandMDP n hn).reward (.a i) (Sum.inl (.b i)) = (2 : ℝ) ^ (i.1 + 1) := by rfl
@[simp, grind =] theorem reward_skip (i : Fin n) :
    (blandMDP n hn).reward (.a i) (Sum.inl (aNext i)) = 0 := by
  change blandReward n (.a i) (Sum.inl (aNext i)) = 0; rw [aNext_def]; split_ifs <;> rfl
@[simp, grind =] theorem reward_board (i : Fin n) :
    (blandMDP n hn).reward (.a i) (Sum.inl .t) = -(2 : ℝ) ^ (i.1 + 1) + 5 / 4 := by rfl
@[simp, grind =] theorem reward_stay (i : Fin n) :
    (blandMDP n hn).reward (.b i) (Sum.inl (bNext i)) = 3 / 4 := by
  change blandReward n (.b i) (Sum.inl (bNext i)) = 3 / 4; rw [bNext_def]; split_ifs <;> rfl
@[simp, grind =] theorem reward_leave (i : Fin n) :
    (blandMDP n hn).reward (.b i) (Sum.inl (aNext i)) = 0 := by
  change blandReward n (.b i) (Sum.inl (aNext i)) = 0; rw [aNext_def]; split_ifs <;> rfl
@[simp, grind =] theorem reward_dummy : (blandMDP n hn).reward .d (Sum.inl .s) = 0 := by rfl
@[simp, grind =] theorem reward_sink : (blandMDP n hn).reward .s (Sum.inl .s) = 0 := by rfl

private noncomputable def blandEdgeEquiv (n : ℕ) (hn : 1 ≤ n) :
    BlandEdgeTag n ≃ (blandMDP n hn).AgentEdge where
  toFun t := ⟨blandEdgePair t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  invFun e := Classical.choose (Finset.mem_image.mp e.2)
  left_inv t := blandEdgePair_injective n (Classical.choose_spec (Finset.mem_image.mp
    (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩ :
      blandEdgePair t ∈ (blandMDP n hn).agentEdges))).2
  right_inv e := Subtype.ext (Classical.choose_spec (Finset.mem_image.mp e.2)).2

/-- `|E_{mathcal{B}_n}| = 6n + 2`. -/
theorem card_agentEdges_blandMDP (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (blandMDP n hn).AgentEdge = 6 * n + 2 :=
  (Fintype.card_congr (blandEdgeEquiv n hn)).symm.trans (card_blandEdgeTag n)

private lemma reaches_of_mem {u : BlandVertex n} {v : BlandVertex n ⊕ Empty}
    (h : (u, v) ∈ (blandMDP n hn).agentEdges) :
    Relation.ReflTransGen (fun x y ↦ y ∈ (blandMDP n hn).outNeighbors x) (Sum.inl u) v :=
  Relation.ReflTransGen.single ((MDP.mem_outNeighbors_inl (blandMDP n hn) u v).mpr h)

/-- `.s` is the sink of `blandMDP n hn`. -/
theorem isSink_blandMDP (n : ℕ) (hn : 1 ≤ n) : (blandMDP n hn).IsSink .s := by
  rw [MDP.isSink_iff, MDP.graphReaches_def]
  refine ⟨mem_agentEdges_s_iff, reward_sink, fun u ↦ ?_⟩
  rcases u with v | e
  · have ha : ∀ k : ℕ, ∀ i : Fin n, n - i.1 ≤ k →
        Relation.ReflTransGen (fun x y ↦ y ∈ (blandMDP n hn).outNeighbors x)
          (Sum.inl (.a i)) (Sum.inl .s) := by
      intro k; induction k with
      | zero => intro i hi; have := i.isLt; omega
      | succ k ih =>
        intro i hi; have hstep := reaches_of_mem (hn := hn) (skip_mem_agentEdges i)
        rw [aNext_def] at hstep; split_ifs at hstep with hlt
        · exact hstep.trans (ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega))
        · exact hstep
    cases v with
    | s => exact Relation.ReflTransGen.refl
    | d => exact reaches_of_mem (hn := hn) dummy_mem_agentEdges
    | a i => exact ha n i (by omega)
    | b i =>
      have hstep := reaches_of_mem (hn := hn) (leave_mem_agentEdges i)
      rw [aNext_def] at hstep; split_ifs at hstep with hlt
      · exact hstep.trans (ha n ⟨i.1 + 1, hlt⟩ (by dsimp; omega))
      · exact hstep
    | t =>
      exact (reaches_of_mem (hn := hn) (travel_mem_agentEdges ⟨0, hn⟩)).trans (ha n _ (by omega))
  · exact e.elim

/-- Deterministic successor map induced by a policy on `blandMDP n hn`. -/
def policyNext {n : ℕ} {hn : 1 ≤ n} (π : Policy (blandMDP n hn)) (v : BlandVertex n) :
    BlandVertex n :=
  match π v with | Sum.inl w => w | Sum.inr e => e.elim

theorem policyNext_def {n : ℕ} {hn : 1 ≤ n} (π : Policy (blandMDP n hn)) (v : BlandVertex n) :
    policyNext π v = match π v with | Sum.inl w => w | Sum.inr e => e.elim := by rfl

@[simp, grind =] theorem sum_inl_policyNext {n : ℕ} {hn : 1 ≤ n} (π : Policy (blandMDP n hn))
    (v : BlandVertex n) : Sum.inl (policyNext π v) = π v := by
  rw [policyNext_def]
  rcases h : π v with w | e
  · rfl
  · exact e.elim

theorem policyNext_eq_of_eq_inl {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    {v w : BlandVertex n} (h : π v = Sum.inl w) : policyNext π v = w :=
  Sum.inl.inj (by rw [sum_inl_policyNext, h])

theorem policyMatrix_pow_blandMDP {n : ℕ} {hn : 1 ≤ n} (π : Policy (blandMDP n hn))
    (t : ℕ) (u w : BlandVertex n) :
    (((blandMDP n hn).policyMatrix π) ^ t) (Sum.inl u) (Sum.inl w) =
      if (policyNext π)^[t] u = w then 1 else 0 := by
  induction t generalizing u with
  | zero => by_cases huw : u = w <;> simp [huw]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (π u)]
    · simp only [MDP.policyMatrix_inl, ↓reduceIte, one_mul]
      rw [← sum_inl_policyNext π u, ih (policyNext π u), Function.iterate_succ_apply]
    · intro x _ hne; simp [MDP.policyMatrix_inl, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs

theorem isWeakUnichain_blandMDP_of_forall_iterate {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)}
    (hreach : ∀ u : BlandVertex n, ∃ t : ℕ, (policyNext π)^[t] u = .s) :
    (blandMDP n hn).IsWeakUnichain π := by
  rw [MDP.isWeakUnichain_iff_exists_sink_pow_pos]
  refine ⟨.s, isSink_blandMDP n hn, fun u ↦ ?_⟩
  rcases u with u | e
  · obtain ⟨t, ht⟩ := hreach u; exact ⟨t, by rw [policyMatrix_pow_blandMDP, ht]; simp⟩
  · exact e.elim

theorem isWeakUnichain_blandMDP_of_vertexOrder_lt {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)}
    (hlt : ∀ u : BlandVertex n, u ≠ .s →
      blandVertexOrder n u < blandVertexOrder n (policyNext π u)) :
    (blandMDP n hn).IsWeakUnichain π := by
  refine isWeakUnichain_blandMDP_of_forall_iterate fun u ↦ ?_
  have haux : ∀ k : ℕ, ∀ v : BlandVertex n, 2 * n + 3 - blandVertexOrder n v ≤ k →
      ∃ t : ℕ, (policyNext π)^[t] v = .s := by
    intro k; induction k with
    | zero =>
      intro v hv; have hle := (blandVertexOrder_bounds n v).2
      by_cases hvs : v = .s
      · exact ⟨0, hvs⟩
      · have := blandVertexOrder_le_of_ne_s hvs; omega
    | succ k ih =>
      intro v hv; by_cases hvs : v = .s
      · exact ⟨0, hvs⟩
      · have hstep := hlt v hvs; have hle := (blandVertexOrder_bounds n v).2
        obtain ⟨t, ht⟩ := ih (policyNext π v) (by omega)
        exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
  exact haux (2 * n + 3) u (by omega)

end BlandMDPAPI

/-- The Bland edge numbering `mathcal{N}_{mathcal{B}_n}` from Table 1 (`main_arXiv.tex:428-453`).
-/
def blandOrder (n : ℕ) (hn : 1 ≤ n) (e : (blandMDP n hn).AgentEdge) : ℕ :=
  let _ := hn; blandOrderFun n e.1

section BlandOrderAPI

variable {n : ℕ} {hn : 1 ≤ n}

theorem blandOrder_travel (i : Fin n)
    (h : (.t, Sum.inl (.a i)) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.t, Sum.inl (.a i)), h⟩ = i.1 + 1 := by rfl
theorem blandOrder_enter (i : Fin n)
    (h : (.a i, Sum.inl (.b i)) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.a i, Sum.inl (.b i)), h⟩ = n + 1 + 5 * i.1 := by rfl
theorem blandOrder_skip (i : Fin n)
    (h : (.a i, Sum.inl (aNext i)) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.a i, Sum.inl (aNext i)), h⟩ = n + 2 + 5 * i.1 :=
  blandOrderFun_blandEdgePair n (.skip i)
theorem blandOrder_board (i : Fin n)
    (h : (.a i, Sum.inl .t) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.a i, Sum.inl .t), h⟩ = n + 3 + 5 * i.1 := by rfl
theorem blandOrder_stay (i : Fin n)
    (h : (.b i, Sum.inl (bNext i)) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.b i, Sum.inl (bNext i)), h⟩ = n + 4 + 5 * i.1 :=
  blandOrderFun_blandEdgePair n (.stay i)
theorem blandOrder_leave (i : Fin n)
    (h : (.b i, Sum.inl (aNext i)) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.b i, Sum.inl (aNext i)), h⟩ = n + 5 + 5 * i.1 :=
  blandOrderFun_blandEdgePair n (.leave i)
theorem blandOrder_dummy (h : (.d, Sum.inl .s) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.d, Sum.inl .s), h⟩ = 6 * n + 1 := by rfl
theorem blandOrder_sink (h : (.s, Sum.inl .s) ∈ (blandMDP n hn).agentEdges) :
    blandOrder n hn ⟨(.s, Sum.inl .s), h⟩ = 6 * n + 2 := by rfl

@[simp, grind =] theorem blandOrder_travelEdge (i : Fin n) :
    blandOrder n hn (travelEdge (hn := hn) i) = i.1 + 1 := by rfl
@[simp, grind =] theorem blandOrder_enterEdge (i : Fin n) :
    blandOrder n hn (enterEdge (hn := hn) i) = n + 1 + 5 * i.1 := by rfl
@[simp, grind =] theorem blandOrder_skipEdge (i : Fin n) :
    blandOrder n hn (skipEdge (hn := hn) i) = n + 2 + 5 * i.1 :=
  blandOrder_skip i _
@[simp, grind =] theorem blandOrder_boardEdge (i : Fin n) :
    blandOrder n hn (boardEdge (hn := hn) i) = n + 3 + 5 * i.1 := by rfl
@[simp, grind =] theorem blandOrder_stayEdge (i : Fin n) :
    blandOrder n hn (stayEdge (hn := hn) i) = n + 4 + 5 * i.1 :=
  blandOrder_stay i _
@[simp, grind =] theorem blandOrder_leaveEdge (i : Fin n) :
    blandOrder n hn (leaveEdge (hn := hn) i) = n + 5 + 5 * i.1 :=
  blandOrder_leave i _
@[simp, grind =] theorem blandOrder_dummyEdge :
    blandOrder n hn (dummyEdge (hn := hn)) = 6 * n + 1 := by rfl
@[simp, grind =] theorem blandOrder_sinkLoop :
    blandOrder n hn (sinkLoop (hn := hn)) = 6 * n + 2 := by rfl

theorem blandOrder_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (blandOrder n hn) := by
  intro e₁ e₂ heq
  obtain ⟨t₁, rfl⟩ := (blandEdgeEquiv n hn).surjective e₁
  obtain ⟨t₂, rfl⟩ := (blandEdgeEquiv n hn).surjective e₂
  change blandOrderFun n (blandEdgePair t₁) = blandOrderFun n (blandEdgePair t₂) at heq
  rw [blandOrderFun_blandEdgePair, blandOrderFun_blandEdgePair] at heq
  rw [blandOrderTagVal_injective n heq]

theorem blandOrder_bounds (e : (blandMDP n hn).AgentEdge) :
    1 ≤ blandOrder n hn e ∧ blandOrder n hn e ≤ 6 * n + 2 := by
  obtain ⟨t, rfl⟩ := (blandEdgeEquiv n hn).surjective e
  change 1 ≤ blandOrderFun n (blandEdgePair t) ∧ blandOrderFun n (blandEdgePair t) ≤ 6 * n + 2
  rw [blandOrderFun_blandEdgePair]
  cases t with
  | dummy | sink => simp [blandOrderTagVal]
  | _ => rename_i i; have := i.isLt; simp [blandOrderTagVal]; omega

end BlandOrderAPI

end BlandConstruction

/-! ### Part 3: Canonical Policies (Definition 6), Observation 7, and Lemma 8 -/

section CanonicalPolicies

/-- Literal specification of **Definition 6** (`\label{canonical policy}`,
`main_arXiv.tex:476-494`). -/
def IsCanonicalPolicy (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n)
    (π : Policy (blandMDP n hn)) : Prop :=
  if hx0 : x = 0 then
    π .t = Sum.inl (.a ⟨0, hn⟩) ∧ (∀ i : Fin n, π (.a i) = Sum.inl (aNext i)) ∧
      (∀ i : Fin n, π (.b i) = Sum.inl (aNext i))
  else
    have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    π .t = Sum.inl (.a ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩) ∧
      π (.b ⟨msb x, msb_lt_of_lt_two_pow hpos hx⟩) =
        Sum.inl (aNext ⟨msb x, msb_lt_of_lt_two_pow hpos hx⟩) ∧
      (∀ i : Fin n, msb x < i.1 →
        π (.a i) = Sum.inl (aNext i) ∧ π (.b i) = Sum.inl (aNext i)) ∧
      (∀ i : Fin n, bitOf x i.1 = true →
        π (.a i) = Sum.inl (.b i) ∧
        (i.1 = 1 → π (.b ⟨0, hn⟩) = Sum.inl (aNext ⟨0, hn⟩) ∧
          (bitOf x 0 = false → π (.a ⟨0, hn⟩) = Sum.inl (aNext ⟨0, hn⟩))) ∧
        (2 ≤ i.1 → bitOf x (i.1 - 1) = true →
          π (.b ⟨i.1 - 1, by omega⟩) = Sum.inl (aNext ⟨i.1 - 1, by omega⟩)) ∧
        (2 ≤ i.1 → bitOf x (i.1 - 1) = false →
          π (.b ⟨i.1 - 1, by omega⟩) = Sum.inl (bNext ⟨i.1 - 1, by omega⟩) ∧
          π (.a ⟨i.1 - 1, by omega⟩) = Sum.inl (aNext ⟨i.1 - 1, by omega⟩) ∧
          π (.b ⟨i.1 - 2, by omega⟩) = Sum.inl (aNext ⟨i.1 - 2, by omega⟩) ∧
          (prevSetBit x i.1 + 1 < i.1 - 1 → ∀ j : Fin n,
            prevSetBit x i.1 < j.1 → j.1 ≤ i.1 - 2 →
              π (.a j) = Sum.inl .t ∧
              π (.b ⟨j.1 - 1, by omega⟩) = Sum.inl (bNext ⟨j.1 - 1, by omega⟩)) ∧
          (prevSetBit x i.1 = 0 → bitOf x 0 = false → π (.a ⟨0, hn⟩) = Sum.inl .t)))

theorem isCanonicalPolicy_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n)
    (π : Policy (blandMDP n hn)) :
    IsCanonicalPolicy n hn x hx π =
      (if hx0 : x = 0 then
        π .t = Sum.inl (.a ⟨0, hn⟩) ∧ (∀ i : Fin n, π (.a i) = Sum.inl (aNext i)) ∧
          (∀ i : Fin n, π (.b i) = Sum.inl (aNext i))
      else
        have hpos : 0 < x := Nat.pos_of_ne_zero hx0
        π .t = Sum.inl (.a ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩) ∧
          π (.b ⟨msb x, msb_lt_of_lt_two_pow hpos hx⟩) =
            Sum.inl (aNext ⟨msb x, msb_lt_of_lt_two_pow hpos hx⟩) ∧
          (∀ i : Fin n, msb x < i.1 →
            π (.a i) = Sum.inl (aNext i) ∧ π (.b i) = Sum.inl (aNext i)) ∧
          (∀ i : Fin n, bitOf x i.1 = true →
            π (.a i) = Sum.inl (.b i) ∧
            (i.1 = 1 → π (.b ⟨0, hn⟩) = Sum.inl (aNext ⟨0, hn⟩) ∧
              (bitOf x 0 = false → π (.a ⟨0, hn⟩) = Sum.inl (aNext ⟨0, hn⟩))) ∧
            (2 ≤ i.1 → bitOf x (i.1 - 1) = true →
              π (.b ⟨i.1 - 1, by omega⟩) = Sum.inl (aNext ⟨i.1 - 1, by omega⟩)) ∧
            (2 ≤ i.1 → bitOf x (i.1 - 1) = false →
              π (.b ⟨i.1 - 1, by omega⟩) = Sum.inl (bNext ⟨i.1 - 1, by omega⟩) ∧
              π (.a ⟨i.1 - 1, by omega⟩) = Sum.inl (aNext ⟨i.1 - 1, by omega⟩) ∧
              π (.b ⟨i.1 - 2, by omega⟩) = Sum.inl (aNext ⟨i.1 - 2, by omega⟩) ∧
              (prevSetBit x i.1 + 1 < i.1 - 1 → ∀ j : Fin n,
                prevSetBit x i.1 < j.1 → j.1 ≤ i.1 - 2 →
                  π (.a j) = Sum.inl .t ∧
                  π (.b ⟨j.1 - 1, by omega⟩) = Sum.inl (bNext ⟨j.1 - 1, by omega⟩)) ∧
              (prevSetBit x i.1 = 0 → bitOf x 0 = false → π (.a ⟨0, hn⟩) = Sum.inl .t)))) := by
  rfl

/-- Explicit construction of the canonical policy `π_x` for `x < 2 ^ n` (`Definition 6`). -/
def canonicalPolicy (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n) : Policy (blandMDP n hn) where
  toFun
    | .t => Sum.inl (.a ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩)
    | .a i =>
      if bitOf x i.1 then Sum.inl (.b i)
      else if msb x ≤ i.1 ∨ bitOf x (i.1 + 1) then Sum.inl (aNext i) else Sum.inl .t
    | .b i =>
      if i.1 < msb x ∧ ((0 < i.1 ∧ bitOf x i.1 = false ∧ bitOf x (i.1 + 1) = true) ∨
          (bitOf x (i.1 + 1) = false ∧ bitOf x (i.1 + 2) = false)) then
        Sum.inl (bNext i)
      else Sum.inl (aNext i)
    | .d => Sum.inl .s
    | .s => Sum.inl .s
  mem_agentEdges v := by
    cases v with
    | t => exact travel_mem_agentEdges _
    | a i | b i => dsimp only; split_ifs <;> simp
    | d => exact dummy_mem_agentEdges
    | s => exact sink_mem_agentEdges

section CanonicalPolicyEval

variable {n : ℕ} {hn : 1 ≤ n} {x : ℕ} {hx : x < 2 ^ n}

@[simp, grind =] theorem canonicalPolicy_t :
    canonicalPolicy n hn x hx .t = Sum.inl (.a ⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩) := by rfl
@[simp, grind =] theorem canonicalPolicy_a (i : Fin n) :
    canonicalPolicy n hn x hx (.a i) =
      if bitOf x i.1 then Sum.inl (.b i)
      else if msb x ≤ i.1 ∨ bitOf x (i.1 + 1) then Sum.inl (aNext i) else Sum.inl .t := by rfl
@[simp, grind =] theorem canonicalPolicy_b (i : Fin n) :
    canonicalPolicy n hn x hx (.b i) =
      if i.1 < msb x ∧ ((0 < i.1 ∧ bitOf x i.1 = false ∧ bitOf x (i.1 + 1) = true) ∨
          (bitOf x (i.1 + 1) = false ∧ bitOf x (i.1 + 2) = false)) then
        Sum.inl (bNext i)
      else Sum.inl (aNext i) := by rfl
@[simp, grind =] theorem canonicalPolicy_d : canonicalPolicy n hn x hx .d = Sum.inl .s := by rfl
@[simp, grind =] theorem canonicalPolicy_s : canonicalPolicy n hn x hx .s = Sum.inl .s := by rfl

theorem canonicalPolicy_zero_t (hx0 : x = 0) :
    canonicalPolicy n hn x hx .t = Sum.inl (.a ⟨0, hn⟩) := by subst hx0; simp
theorem canonicalPolicy_zero_a (hx0 : x = 0) (i : Fin n) :
    canonicalPolicy n hn x hx (.a i) = Sum.inl (aNext i) := by subst hx0; simp
theorem canonicalPolicy_zero_b (hx0 : x = 0) (i : Fin n) :
    canonicalPolicy n hn x hx (.b i) = Sum.inl (aNext i) := by subst hx0; simp

theorem canonicalPolicy_a_enter {i : Fin n} (hi : bitOf x i.1 = true) :
    canonicalPolicy n hn x hx (.a i) = Sum.inl (.b i) := by simp [hi]
theorem canonicalPolicy_a_skip_of_msb_le {i : Fin n} (hbit : bitOf x i.1 = false)
    (hle : msb x ≤ i.1) : canonicalPolicy n hn x hx (.a i) = Sum.inl (aNext i) := by
  simp [hbit, hle]
theorem canonicalPolicy_a_skip_of_succ {i : Fin n} (hbit : bitOf x i.1 = false)
    (hsucc : bitOf x (i.1 + 1) = true) :
    canonicalPolicy n hn x hx (.a i) = Sum.inl (aNext i) := by simp [hbit, hsucc]
theorem canonicalPolicy_a_board {i : Fin n} (hbit : bitOf x i.1 = false)
    (hlt : i.1 < msb x) (hsucc : bitOf x (i.1 + 1) = false) :
    canonicalPolicy n hn x hx (.a i) = Sum.inl .t := by simp [hbit, hlt, hsucc]
theorem canonicalPolicy_b_leave_of_msb_le {i : Fin n} (hle : msb x ≤ i.1) :
    canonicalPolicy n hn x hx (.b i) = Sum.inl (aNext i) := by simp [hle]

end CanonicalPolicyEval

theorem isCanonicalPolicy_canonicalPolicy (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n) :
    IsCanonicalPolicy n hn x hx (canonicalPolicy n hn x hx) := by
  rw [isCanonicalPolicy_def]
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceDIte]
    refine ⟨canonicalPolicy_t, canonicalPolicy_b_leave_of_msb_le le_rfl, fun i hi ↦
      ⟨canonicalPolicy_a_skip_of_msb_le (bitOf_eq_false_of_msb_lt hi) hi.le,
        canonicalPolicy_b_leave_of_msb_le hi.le⟩, fun i hi ↦ ?_⟩
    have himsb : i.1 ≤ msb x := le_msb_of_bitOf hi
    refine ⟨canonicalPolicy_a_enter hi, fun hi1 ↦ ⟨?_, fun h0 ↦ ?_⟩, fun hi2 him1 ↦ ?_,
      fun hi2 him1 ↦ ⟨?_, ?_, ?_, fun hprev j hj1 hj2 ↦ ⟨?_, ?_⟩, fun hprev h0 ↦ ?_⟩⟩
    · simp [show bitOf x 1 = true from hi1 ▸ hi]
    · exact canonicalPolicy_a_skip_of_succ h0 (by simpa [hi1] using hi)
    · have hs : bitOf x (i.1 - 1 + 1) = true := by rwa [Nat.sub_add_cancel (by omega)]
      simp [him1, hs]
    · have hs : bitOf x (i.1 - 1 + 1) = true := by rwa [Nat.sub_add_cancel (by omega)]
      simp [show i.1 - 1 < msb x by omega, show 0 < i.1 - 1 by omega, him1, hs]
    · exact canonicalPolicy_a_skip_of_succ him1 (by rwa [Nat.sub_add_cancel (by omega)])
    · have hs1 : bitOf x (i.1 - 2 + 1) = false := by rwa [show i.1 - 2 + 1 = i.1 - 1 by omega]
      have hs2 : bitOf x (i.1 - 2 + 2) = true := by rwa [Nat.sub_add_cancel (by omega)]
      simp [show i.1 - 2 < msb x by omega, hs1, hs2]
    · have hjt := bitOf_eq_false_of_prevSetBit_lt (x := x) (i := i.1) (j := j.1) hj1 (by omega)
      have hjs : bitOf x (j.1 + 1) = false := by
        by_cases hjeq : j.1 = i.1 - 2
        · rwa [show j.1 + 1 = i.1 - 1 by omega]
        · exact bitOf_eq_false_of_prevSetBit_lt (x := x) (i := i.1) (j := j.1 + 1)
            (by omega) (by omega)
      exact canonicalPolicy_a_board hjt (by omega) hjs
    · have h1 : bitOf x (j.1 - 1 + 1) = false := by
        rw [Nat.sub_add_cancel (by omega)]
        exact bitOf_eq_false_of_prevSetBit_lt (x := x) (i := i.1) (j := j.1) hj1 (by omega)
      have h2 : bitOf x (j.1 - 1 + 2) = false := by
        rw [show j.1 - 1 + 2 = j.1 + 1 by omega]
        by_cases hjeq : j.1 = i.1 - 2
        · rwa [show j.1 + 1 = i.1 - 1 by omega]
        · exact bitOf_eq_false_of_prevSetBit_lt (x := x) (i := i.1) (j := j.1 + 1)
            (by omega) (by omega)
      simp [show j.1 - 1 < msb x by omega, h1, h2]
    · have h1 : bitOf x 1 = false := by
        by_cases hi2' : i.1 = 2
        · rwa [show i.1 - 1 = 1 by omega] at him1
        · exact bitOf_eq_false_of_prevSetBit_lt (x := x) (i := i.1) (j := 1)
            (hprev ▸ Nat.zero_lt_one) (by omega)
      exact canonicalPolicy_a_board h0 (by dsimp; omega) h1

theorem eq_canonicalPolicy_of_isCanonicalPolicy {n : ℕ} {hn : 1 ≤ n} {x : ℕ} {hx : x < 2 ^ n}
    {π : Policy (blandMDP n hn)} (hπ : IsCanonicalPolicy n hn x hx π) :
    π = canonicalPolicy n hn x hx := by
  rw [isCanonicalPolicy_def] at hπ; ext v
  by_cases hx0 : x = 0
  · simp only [hx0, ↓reduceDIte] at hπ; rcases hπ with ⟨ht, ha, hb⟩
    cases v with
    | t => exact ht.trans (canonicalPolicy_zero_t hx0).symm
    | a i => exact (ha i).trans (canonicalPolicy_zero_a hx0 i).symm
    | b i => exact (hb i).trans (canonicalPolicy_zero_b hx0 i).symm
    | d => simpa using (mem_agentEdges_d_iff (π .d)).mp (π.mem_agentEdges .d)
    | s => exact π.apply_sink (isSink_blandMDP n hn)
  · simp only [hx0, ↓reduceDIte] at hπ
    have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    rcases hπ with ⟨ht, hbm, habove, hset⟩
    have hnext_set (k : ℕ) (hk : k < msb x) : ∃ i : Fin n, k < i.1 ∧ bitOf x i.1 = true ∧
        ∀ r, k < r → r < i.1 → bitOf x r = false := by
      let S : Finset ℕ := (Finset.range n).filter fun r ↦ k < r ∧ bitOf x r = true
      have hS : S.Nonempty := ⟨msb x, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (msb_lt_of_lt_two_pow hpos hx), hk, bitOf_msb hpos⟩⟩
      let m := S.min' hS; have hmf := Finset.mem_filter.mp (Finset.min'_mem S hS)
      refine ⟨⟨m, Finset.mem_range.mp hmf.1⟩, hmf.2.1, hmf.2.2, fun r hr1 hr2 ↦ ?_⟩
      by_contra htrue; have hbit : bitOf x r = true := by cases h : bitOf x r <;> simp_all
      have hle := S.min'_le r (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans hr2 (Finset.mem_range.mp hmf.1)), hr1, hbit⟩)
      change m ≤ r at hle; dsimp at hr2; omega
    cases v with
    | t => exact ht.trans canonicalPolicy_t.symm
    | d => simpa using (mem_agentEdges_d_iff (π .d)).mp (π.mem_agentEdges .d)
    | s => exact π.apply_sink (isSink_blandMDP n hn)
    | a j =>
      by_cases hjbit : bitOf x j.1 = true
      · exact (hset j hjbit).1.trans (canonicalPolicy_a_enter hjbit).symm
      · have hjfalse : bitOf x j.1 = false := by cases h : bitOf x j.1 <;> simp_all
        by_cases hjgt : msb x < j.1
        · exact (habove j hjgt).1.trans (canonicalPolicy_a_skip_of_msb_le hjfalse hjgt.le).symm
        · have hjlt : j.1 < msb x := by
            have hne : j.1 ≠ msb x := fun heq ↦ by
              have h1 := bitOf_msb hpos; rw [← heq, hjfalse] at h1; exact absurd h1 (by decide)
            omega
          obtain ⟨i, hji, hibit, hbetween⟩ := hnext_set j.1 hjlt; have hcond := hset i hibit
          by_cases hisucc : i.1 = j.1 + 1
          · rw [canonicalPolicy_a_skip_of_succ hjfalse (hisucc ▸ hibit)]
            by_cases hj0 : j.1 = 0
            · exact (Fin.ext hj0.symm : (⟨0, hn⟩ : Fin n) = j) ▸
                (hcond.2.1 (by omega)).2 (hj0 ▸ hjfalse)
            · have him1 : bitOf x (i.1 - 1) = false := by rwa [show i.1 - 1 = j.1 by omega]
              exact (Fin.ext (by dsimp; omega) : (⟨i.1 - 1, by omega⟩ : Fin n) = j) ▸
                (hcond.2.2.2 (by omega) him1).2.1
          · have hi2 : 2 ≤ i.1 := by omega
            have him1 : bitOf x (i.1 - 1) = false := hbetween (i.1 - 1) (by omega) (by omega)
            rw [canonicalPolicy_a_board hjfalse hjlt (hbetween (j.1 + 1) (by omega) (by omega))]
            have hprev_le : prevSetBit x i.1 ≤ j.1 := by
              by_contra hgt; have hlt_p := prevSetBit_le x hi2
              have hbit_p := bitOf_prevSetBit (x := x) (i := i.1) (by omega)
              have hpf := hbetween (prevSetBit x i.1) (by omega) (by omega)
              rw [hbit_p] at hpf; exact absurd hpf (by decide)
            by_cases hj0 : j.1 = 0
            · exact (Fin.ext hj0.symm : (⟨0, hn⟩ : Fin n) = j) ▸
                (hcond.2.2.2 hi2 him1).2.2.2.2 (by omega) (hj0 ▸ hjfalse)
            · have hprev_lt : prevSetBit x i.1 < j.1 := by
                by_contra hge; have hbit_p := bitOf_prevSetBit (x := x) (i := i.1) (by omega)
                rw [show prevSetBit x i.1 = j.1 by omega, hjfalse] at hbit_p
                exact absurd hbit_p (by decide)
              exact ((hcond.2.2.2 hi2 him1).2.2.2.1 (by omega) j hprev_lt (by omega)).1
    | b j =>
      by_cases hjmsb : j.1 = msb x
      · exact ((Fin.ext hjmsb.symm : (⟨msb x, msb_lt_of_lt_two_pow hpos hx⟩ : Fin n) = j) ▸
          hbm).trans (canonicalPolicy_b_leave_of_msb_le hjmsb.ge).symm
      · by_cases hjgt : msb x < j.1
        · exact (habove j hjgt).2.trans (canonicalPolicy_b_leave_of_msb_le hjgt.le).symm
        · have hjlt : j.1 < msb x := by omega
          obtain ⟨i, hji, hibit, hbetween⟩ := hnext_set j.1 hjlt; have hcond := hset i hibit
          by_cases hisucc : i.1 = j.1 + 1
          · by_cases hj0 : j.1 = 0
            · have hc : canonicalPolicy n hn x hx (.b j) = Sum.inl (aNext j) := by
                simp [hj0, hibit, show (0 : ℕ) + 1 = i.1 by omega]
              exact ((Fin.ext hj0.symm : (⟨0, hn⟩ : Fin n) = j) ▸ (hcond.2.1 (by omega)).1).trans
                hc.symm
            · have hi2 : 2 ≤ i.1 := by omega
              have hj' : (⟨i.1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
              by_cases hjbit : bitOf x j.1 = true
              · have hc : canonicalPolicy n hn x hx (.b j) = Sum.inl (aNext j) := by
                  simp [hjbit, show j.1 + 1 = i.1 by omega, hibit]
                exact (hj' ▸ hcond.2.2.1 hi2 (by rwa [show i.1 - 1 = j.1 by omega])).trans hc.symm
              · have hjfalse : bitOf x j.1 = false := by cases h : bitOf x j.1 <;> simp_all
                have hc : canonicalPolicy n hn x hx (.b j) = Sum.inl (bNext j) := by
                  simp [hjlt, show 0 < j.1 by omega, hjfalse, show j.1 + 1 = i.1 by omega, hibit]
                exact (hj' ▸ (hcond.2.2.2 hi2 (by rwa [show i.1 - 1 = j.1 by omega])).1).trans
                  hc.symm
          · have hi2 : 2 ≤ i.1 := by omega
            have him1 : bitOf x (i.1 - 1) = false := hbetween (i.1 - 1) (by omega) (by omega)
            by_cases hi2j : i.1 = j.1 + 2
            · have hc : canonicalPolicy n hn x hx (.b j) = Sum.inl (aNext j) := by
                simp [show bitOf x (j.1 + 1) = false by rwa [show j.1 + 1 = i.1 - 1 by omega],
                  show bitOf x (j.1 + 2) = true by rwa [← hi2j]]
              exact ((Fin.ext (by dsimp; omega) : (⟨i.1 - 2, by omega⟩ : Fin n) = j) ▸
                (hcond.2.2.2 hi2 him1).2.2.1).trans hc.symm
            · have hc : canonicalPolicy n hn x hx (.b j) = Sum.inl (bNext j) := by
                simp [hjlt, hbetween (j.1 + 1) (by omega) (by omega),
                  hbetween (j.1 + 2) (by omega) (by omega)]
              have hprev_le : prevSetBit x i.1 < j.1 + 1 := by
                by_contra hge; have hlt_p := prevSetBit_le x hi2
                have hbit_p := bitOf_prevSetBit (x := x) (i := i.1) (by omega)
                have hpf := hbetween (prevSetBit x i.1) (by omega) (by omega)
                rw [hbit_p] at hpf; exact absurd hpf (by decide)
              have hj1' : (⟨(⟨j.1 + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = j :=
                Fin.ext (by simp)
              exact (hj1' ▸ ((hcond.2.2.2 hi2 him1).2.2.2.1 (by omega) ⟨j.1 + 1, by omega⟩
                (by dsimp; omega) (by dsimp; omega)).2).trans hc.symm

theorem isCanonicalPolicy_iff_eq_canonicalPolicy (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx : x < 2 ^ n)
    (π : Policy (blandMDP n hn)) :
    IsCanonicalPolicy n hn x hx π ↔ π = canonicalPolicy n hn x hx :=
  ⟨eq_canonicalPolicy_of_isCanonicalPolicy, fun h ↦ h ▸ isCanonicalPolicy_canonicalPolicy n hn x hx⟩

theorem canonicalPolicy_enter_iff {n : ℕ} {hn : 1 ≤ n} {x : ℕ} {hx : x < 2 ^ n} (i : Fin n) :
    canonicalPolicy n hn x hx (.a i) = Sum.inl (.b i) ↔ bitOf x i.1 = true := by
  simp only [canonicalPolicy_a]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd (Sum.inl.inj h) (aNext_ne_b i i), fun ht ↦ by simp [ht] at h1⟩
  · exact ⟨fun h ↦ by simp at h, fun ht ↦ by simp [ht] at h1⟩

theorem canonicalPolicy_injective {n : ℕ} {hn : 1 ≤ n} {x₁ x₂ : ℕ}
    (hx₁ : x₁ < 2 ^ n) (hx₂ : x₂ < 2 ^ n)
    (heq : canonicalPolicy n hn x₁ hx₁ = canonicalPolicy n hn x₂ hx₂) : x₁ = x₂ := by
  refine eq_of_forall_bitOf_eq hx₁ hx₂ fun i ↦ ?_
  have h1 : canonicalPolicy n hn x₁ hx₁ (.a i) = canonicalPolicy n hn x₂ hx₂ (.a i) :=
    congrFun (congrArg Policy.toFun heq) (.a i)
  have hiff : bitOf x₁ i.1 = true ↔ bitOf x₂ i.1 = true := by
    rw [← canonicalPolicy_enter_iff (hn := hn) (x := x₁) (hx := hx₁) i,
      ← canonicalPolicy_enter_iff (hn := hn) (x := x₂) (hx := hx₂) i, h1]
  cases hb1 : bitOf x₁ i.1 <;> cases hb2 : bitOf x₂ i.1 <;> simp_all

/-- **Observation 7**: `π₀` is weak unichain on `blandMDP n hn`. -/
theorem pi0_isWeakUnichain (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).IsWeakUnichain (canonicalPolicy n hn 0 (by positivity)) := by
  refine isWeakUnichain_blandMDP_of_vertexOrder_lt fun u hus ↦ ?_
  have hnext := sum_inl_policyNext (canonicalPolicy n hn 0 (by positivity)) u
  cases u with
  | s => exact absurd rfl hus
  | d => simp only [canonicalPolicy_d, Sum.inl.injEq] at hnext; rw [hnext]; simp
  | t => simp only [canonicalPolicy_t, lsb_zero, Sum.inl.injEq] at hnext; rw [hnext]; simp
  | a i =>
    simp only [canonicalPolicy_zero_a rfl i, Sum.inl.injEq] at hnext
    rw [hnext]; exact blandVertexOrder_a_lt_aNext i
  | b i =>
    simp only [canonicalPolicy_zero_b rfl i, Sum.inl.injEq] at hnext
    rw [hnext]; exact blandVertexOrder_b_lt_aNext i

/-- Every vertex value under `π₀` is `0`. -/
theorem policyValue_pi0 (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).policyValue (canonicalPolicy n hn 0 (by positivity)) = 0 := by
  have hbell : (blandMDP n hn).SatisfiesBellman (canonicalPolicy n hn 0 (by positivity)) 0 := by
    rw [MDP.satisfiesBellman_iff]
    refine ⟨fun u ↦ ?_, fun r ↦ r.elim, fun _ _ ↦ rfl⟩
    cases u with
    | t | d | s => simp
    | a i => simp [canonicalPolicy_zero_a rfl i]
    | b i => simp [canonicalPolicy_zero_b rfl i]
  exact (MDP.eq_policyValue_of_satisfiesBellman (pi0_isWeakUnichain n hn) hbell).symm

/-- The optimal policy `π_*` from **Lemma 8** (`\label{opt for B}`, `main_arXiv.tex:509-513`). -/
def optBlandPolicy (n : ℕ) (hn : 1 ≤ n) : Policy (blandMDP n hn) where
  toFun
    | .t => Sum.inl (.a ⟨0, hn⟩) | .a i => Sum.inl (.b i)
    | .b i => if i.1 + 1 < n then Sum.inl (aNext i) else Sum.inl (bNext i)
    | .d => Sum.inl .s | .s => Sum.inl .s
  mem_agentEdges v := by
    cases v with
    | t => exact travel_mem_agentEdges _ | a i => exact enter_mem_agentEdges i
    | b i => dsimp only; split_ifs <;> simp
    | d => exact dummy_mem_agentEdges | s => exact sink_mem_agentEdges

@[simp, grind =] theorem optBlandPolicy_t (n : ℕ) (hn : 1 ≤ n) :
    optBlandPolicy n hn .t = Sum.inl (.a ⟨0, hn⟩) := by rfl
@[simp, grind =] theorem optBlandPolicy_a (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    optBlandPolicy n hn (.a i) = Sum.inl (.b i) := by rfl
@[simp, grind =] theorem optBlandPolicy_b (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    optBlandPolicy n hn (.b i) =
      if i.1 + 1 < n then Sum.inl (aNext i) else Sum.inl (bNext i) := by rfl
@[simp, grind =] theorem optBlandPolicy_d (n : ℕ) (hn : 1 ≤ n) :
    optBlandPolicy n hn .d = Sum.inl .s := by rfl
@[simp, grind =] theorem optBlandPolicy_s (n : ℕ) (hn : 1 ≤ n) :
    optBlandPolicy n hn .s = Sum.inl .s := by rfl

/-- **Lemma 8, Part 1**: `optBlandPolicy n hn` is weak unichain. -/
theorem optBlandPolicy_isWeakUnichain (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).IsWeakUnichain (optBlandPolicy n hn) := by
  refine isWeakUnichain_blandMDP_of_vertexOrder_lt fun u hus ↦ ?_
  have hnext := sum_inl_policyNext (optBlandPolicy n hn) u
  cases u with
  | s => exact absurd rfl hus
  | d => simp only [optBlandPolicy_d, Sum.inl.injEq] at hnext; rw [hnext]; simp
  | t => simp only [optBlandPolicy_t, Sum.inl.injEq] at hnext; rw [hnext]; simp
  | a i => simp only [optBlandPolicy_a, Sum.inl.injEq] at hnext; rw [hnext]; simp
  | b i =>
    rw [optBlandPolicy_b] at hnext; split_ifs at hnext
    · rw [Sum.inl.inj hnext]; exact blandVertexOrder_b_lt_aNext i
    · rw [Sum.inl.inj hnext]; exact blandVertexOrder_b_lt_bNext i

/-- Exact Bellman values for `optBlandPolicy n hn`. -/
noncomputable def optBlandVal (n : ℕ) : BlandVertex n ⊕ Empty → ℝ
  | Sum.inl .t => (2 : ℝ) ^ (n + 1) - 5 / 4
  | Sum.inl (.a i) => (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (i.1 + 1) + 3 / 4
  | Sum.inl (.b i) => (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (i.1 + 2) + 3 / 4
  | Sum.inl .d => 0 | Sum.inl .s => 0 | Sum.inr e => e.elim

@[simp, grind =] theorem optBlandVal_t (n : ℕ) :
    optBlandVal n (Sum.inl .t) = (2 : ℝ) ^ (n + 1) - 5 / 4 := by rfl
@[simp, grind =] theorem optBlandVal_a (n : ℕ) (i : Fin n) :
    optBlandVal n (Sum.inl (.a i)) = (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (i.1 + 1) + 3 / 4 := by rfl
@[simp, grind =] theorem optBlandVal_b (n : ℕ) (i : Fin n) :
    optBlandVal n (Sum.inl (.b i)) = (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (i.1 + 2) + 3 / 4 := by rfl
@[simp, grind =] theorem optBlandVal_d (n : ℕ) : optBlandVal n (Sum.inl .d) = 0 := by rfl
@[simp, grind =] theorem optBlandVal_s (n : ℕ) : optBlandVal n (Sum.inl .s) = 0 := by rfl

/-- `optBlandVal n` satisfies the Bellman equations for `optBlandPolicy n hn`. -/
theorem satisfiesBellman_optBlandPolicy (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).SatisfiesBellman (optBlandPolicy n hn) (optBlandVal n) := by
  rw [MDP.satisfiesBellman_iff]
  refine ⟨fun u ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
  · cases u with
    | t => simp [pow_one]; ring
    | a i =>
      simp only [optBlandPolicy_a, reward_enter, optBlandVal_a, optBlandVal_b]
      rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, pow_succ]; ring
    | b i =>
      rw [optBlandPolicy_b]; split_ifs with hlt
      · rw [reward_leave, aNext_of_lt hlt, optBlandVal_b, optBlandVal_a]
        simp [show i.1 + 2 = (i.1 + 1) + 1 by omega]
      · have heq : i.1 + 1 = n := by have := i.isLt; omega
        rw [reward_stay, bNext_of_eq hlt, optBlandVal_b, optBlandVal_d,
          show i.1 + 2 = n + 1 by omega]; ring
    | d | s => simp
  · cases hs'.eq (isSink_blandMDP n hn); exact optBlandVal_s n

theorem policyValue_optBlandPolicy (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).policyValue (optBlandPolicy n hn) = optBlandVal n :=
  (MDP.eq_policyValue_of_satisfiesBellman (optBlandPolicy_isWeakUnichain n hn)
    (satisfiesBellman_optBlandPolicy n hn)).symm

/-- **Lemma 8, Part 2**: `optBlandPolicy n hn` is optimal on `blandMDP n hn`.
-/
theorem optBlandPolicy_isOptimalPolicy (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).IsOptimalPolicy (optBlandPolicy n hn) := by
  have hwu := optBlandPolicy_isWeakUnichain n hn
  have hval := policyValue_optBlandPolicy n hn
  refine MDP.isOptimalPolicy_of_reducedCost_nonpos hwu (fun x ↦ ?_) (fun u v he ↦ ?_)
  · rw [hval]; rcases x with v | e
    · cases v with
      | t =>
        have hp : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [optBlandVal_t]; norm_num at hp ⊢; linarith
      | a i =>
        have hp : (2 : ℝ) ^ (i.1 + 1) ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
        simp only [optBlandVal_a]; linarith
      | b i =>
        have hp : (2 : ℝ) ^ (i.1 + 2) ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
        simp only [optBlandVal_b]; linarith
      | d | s => simp
    · exact e.elim
  · rw [MDP.reducedCost_def, hval]
    cases u with
    | t =>
      obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff v).mp he
      have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [reward_travel, optBlandVal_a, optBlandVal_t]; norm_num at hp ⊢; linarith
    | a i =>
      rcases (mem_agentEdges_a_iff i v).mp he with rfl | rfl | rfl
      · have hp : (2 : ℝ) ^ (i.1 + 2) = 2 * (2 : ℝ) ^ (i.1 + 1) := by
          rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, pow_succ]; ring
        simp only [reward_enter, optBlandVal_b, optBlandVal_a]; linarith
      · simp only [reward_skip, optBlandVal_a, zero_add]; rw [aNext_def]; split_ifs with hlt
        · have hp : (2 : ℝ) ^ (i.1 + 2) = 2 * (2 : ℝ) ^ (i.1 + 1) := by
            rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, pow_succ]; ring
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (i.1 + 1) := by positivity
          simp only [optBlandVal_a]; rw [show (⟨i.1 + 1, hlt⟩ : Fin n).1 + 1 = i.1 + 2 by rfl]
          linarith
        · have heq : i.1 + 1 = n := by have := i.isLt; omega
          have hp : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
          have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          simp only [optBlandVal_s, heq]; linarith
      · simp only [reward_board, optBlandVal_t, optBlandVal_a]; linarith
    | b i =>
      rcases (mem_agentEdges_b_iff i v).mp he with rfl | rfl
      · simp only [reward_stay, optBlandVal_b]; rw [bNext_def]; split_ifs with hlt
        · have hp1 : (2 : ℝ) ^ (i.1 + 3) = 2 * (2 : ℝ) ^ (i.1 + 2) := by
            rw [show i.1 + 3 = (i.1 + 2) + 1 by omega, pow_succ]; ring
          have hp2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (i.1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          simp only [optBlandVal_b]; rw [show (⟨i.1 + 1, hlt⟩ : Fin n).1 + 2 = i.1 + 3 by rfl]
          norm_num at hp2 ⊢; linarith
        · have heq : i.1 + 1 = n := by have := i.isLt; omega
          simp only [optBlandVal_d, add_zero, show i.1 + 2 = n + 1 by omega]; linarith
      · simp only [reward_leave, optBlandVal_b, zero_add]; rw [aNext_def]; split_ifs with hlt
        · simp only [optBlandVal_a]; rw [show (⟨i.1 + 1, hlt⟩ : Fin n).1 + 1 = i.1 + 2 by rfl]
          linarith
        · have heq : i.1 + 1 = n := by have := i.isLt; omega
          simp only [optBlandVal_s, show i.1 + 2 = n + 1 by omega]; linarith
    | d => rw [(mem_agentEdges_d_iff v).mp he]; simp
    | s => rw [(mem_agentEdges_s_iff v).mp he]; simp

end CanonicalPolicies

end Papers.arxiv_2309_14034
