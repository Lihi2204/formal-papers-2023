module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davit Baramidze, Lars-Erik Persson, George
   Tephnadze, "Some new restricted maximal operators of Fej\'er means of Walsh-Fourier series in
   the space $H_{1/2}$", arXiv:2302.12997, https://arxiv.org/abs/2302.12997. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Representation Characters and Block Endpoint Sets `A_s`

Formalizes the binary digit characters `[n]`, `|n|`, `d(n)`, and `V(n)`, contiguous `1`-bit
block decompositions, dyadic shell endpoint sets `A_s`, the shell cardinality bound
`≤ 2^{|A_s|(|A_s|+1)/2} - 1`, the characterization of `sup_s |A_s| < ∞`, and the explicit
evaluations for `2^k`, `2^k + 1`, `2^k + 2^{⌊k/2⌋}`, `α_k^s`, and `β_k^s` from Section 2 and
Remarks 1–2 of Baramidze–Persson–Tephnadze (`arXiv:2302.12997`).
-/

public section

namespace Papers.arxiv_2302_12997

open Finset

/-! ### 1. Binary Digits and Variation Characters -/

/-- The `i`-th binary digit `(n / 2 ^ i) % 2` of `n : ℕ`. -/
@[expose] def binDigit (n i : ℕ) : ℕ := (n / 2 ^ i) % 2
theorem binDigit_def (n i : ℕ) : binDigit n i = (n / 2 ^ i) % 2 := rfl

theorem binDigit_eq_ite_testBit (n i : ℕ) : binDigit n i = if n.testBit i then 1 else 0 := by
  induction i generalizing n with
  | zero =>
    rw [binDigit_def, pow_zero, Nat.div_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ j ih =>
    rw [binDigit_def, pow_succ', ← Nat.div_div_eq_div_mul, Nat.testBit_succ]; exact ih (n / 2)

@[simp] theorem binDigit_eq_one_iff_testBit (n i : ℕ) : binDigit n i = 1 ↔ n.testBit i = true := by
  rw [binDigit_eq_ite_testBit]; cases n.testBit i <;> simp

@[simp] theorem binDigit_eq_zero_iff_testBit (n i : ℕ) :
    binDigit n i = 0 ↔ n.testBit i = false := by
  rw [binDigit_eq_ite_testBit]; cases n.testBit i <;> simp

theorem binDigit_eq_zero_or_one (n i : ℕ) : binDigit n i = 0 ∨ binDigit n i = 1 := by
  rw [binDigit_eq_ite_testBit]; cases n.testBit i <;> simp

@[simp] theorem binDigit_zero (i : ℕ) : binDigit 0 i = 0 := by simp [binDigit_def]

theorem binDigit_eq_zero_of_lt {n i : ℕ} (hn : n < 2 ^ i) : binDigit n i = 0 := by
  rw [binDigit_def, Nat.div_eq_of_lt hn, Nat.zero_mod]

/-- Finite binary expansion of `n < 2 ^ m`. -/
theorem eq_sum_binDigit_mul_two_pow (n m : ℕ) (hn : n < 2 ^ m) :
    n = ∑ i ∈ Finset.range m, binDigit n i * 2 ^ i := by
  induction m generalizing n with
  | zero => simp at hn; simp [hn]
  | succ m ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_one, binDigit_def, pow_zero, Nat.div_one]
    have hq : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    have hsum : ∑ i ∈ Finset.range m, binDigit n (i + 1) * 2 ^ (i + 1) =
        2 * ∑ i ∈ Finset.range m, binDigit (n / 2) i * 2 ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [binDigit_def, pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [hsum, ← ih (n / 2) hq]; omega

/-- The highest nonzero bit index `|n| = ⌊log₂ n⌋` (totalized to `0` at `n = 0`). -/
@[expose] def highBit (n : ℕ) : ℕ := Nat.log 2 n
theorem highBit_def (n : ℕ) : highBit n = Nat.log 2 n := rfl
@[simp] theorem highBit_zero : highBit 0 = 0 := Nat.log_zero_right 2
theorem two_pow_highBit_le {n : ℕ} (hn : n ≠ 0) : 2 ^ highBit n ≤ n := Nat.pow_log_le_self 2 hn
theorem lt_two_pow_highBit_succ (n : ℕ) : n < 2 ^ (highBit n + 1) :=
  Nat.lt_pow_succ_log_self (by omega) n

theorem testBit_highBit_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n.testBit (highBit n) = true := by
  rw [← binDigit_eq_one_iff_testBit, binDigit_def]
  have hlo := two_pow_highBit_le hn
  have hhi : n < (1 + 1) * 2 ^ highBit n := by simpa [pow_succ'] using lt_two_pow_highBit_succ n
  simp [Nat.div_eq_of_lt_le (by linarith) hhi]

theorem eq_false_of_highBit_lt {n i : ℕ} (hi : highBit n < i) : n.testBit i = false := by
  rw [← binDigit_eq_zero_iff_testBit]; apply binDigit_eq_zero_of_lt
  have h1 := lt_two_pow_highBit_succ n
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi; omega

theorem highBit_eq_of_pow_le_of_lt {n s : ℕ} (hlo : 2 ^ s ≤ n) (hhi : n < 2 ^ (s + 1)) :
    highBit n = s := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi

private theorem exists_le_testBit_iff_ne_zero (n : ℕ) :
    (∃ i ≤ n, n.testBit i = true) ↔ n ≠ 0 := by
  refine ⟨fun ⟨_, _, hi⟩ h ↦ by simp [h] at hi,
    fun hn ↦ ⟨highBit n, ?_, testBit_highBit_of_ne_zero hn⟩⟩
  have h1 : highBit n < 2 ^ highBit n := Nat.lt_two_pow_self
  have h2 := two_pow_highBit_le hn; omega

/-- The lowest nonzero bit index `[n] = min {j ∈ ℕ : n_j ≠ 0}` (totalized to `0` at `n = 0`). -/
@[expose] def lowBit (n : ℕ) : ℕ :=
  if h : ∃ i ≤ n, n.testBit i = true then Nat.find h else 0
theorem lowBit_def (n : ℕ) :
    lowBit n = if h : ∃ i ≤ n, n.testBit i = true then Nat.find h else 0 := rfl
@[simp] theorem lowBit_zero : lowBit 0 = 0 := by simp [lowBit_def]

theorem testBit_lowBit_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n.testBit (lowBit n) = true := by
  have h := (exists_le_testBit_iff_ne_zero n).mpr hn
  simp only [lowBit_def, h, ↓reduceDIte]; exact (Nat.find_spec h).2

theorem testBit_eq_false_of_lt_lowBit {n i : ℕ} (hi : i < lowBit n) : n.testBit i = false := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h := (exists_le_testBit_iff_ne_zero n).mpr hn
    simp only [lowBit_def, h, ↓reduceDIte] at hi
    cases htb : n.testBit i
    · rfl
    · have hle_n : i ≤ n := by
        have h1 : i < 2 ^ i := Nat.lt_two_pow_self
        have h2 : 2 ^ i ≤ n := by
          by_contra hlt; push Not at hlt
          have hz := binDigit_eq_zero_of_lt hlt
          rw [binDigit_eq_zero_iff_testBit, htb] at hz; cases hz
        omega
      exact absurd hi (not_lt.mpr (Nat.find_min' h ⟨hle_n, htb⟩))

theorem eq_zero_of_lt_lowBit {n i : ℕ} (hi : i < lowBit n) : binDigit n i = 0 :=
  (binDigit_eq_zero_iff_testBit n i).mpr (testBit_eq_false_of_lt_lowBit hi)

theorem two_pow_lowBit_dvd (n : ℕ) : 2 ^ lowBit n ∣ n := by
  suffices ∀ k, (∀ i < k, binDigit n i = 0) → 2 ^ k ∣ n from
    this _ fun _ hi ↦ eq_zero_of_lt_lowBit hi
  intro k; induction k generalizing n with
  | zero => simp
  | succ k ih =>
    intro hk
    have h0 : n % 2 = 0 := by simpa [binDigit_def] using hk 0 (Nat.zero_lt_succ k)
    rcases ih (n := n / 2) (fun i hi ↦ by
      simpa [binDigit_def, pow_succ', ← Nat.div_div_eq_div_mul] using hk (i + 1) (by omega))
      with ⟨q, hq⟩
    refine ⟨q, ?_⟩; have : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ']; ring
    omega

/-- The dyadic spread `d(n) = |n| - [n]`. -/
@[expose] def dyadicSpread (n : ℕ) : ℕ := highBit n - lowBit n
theorem dyadicSpread_def (n : ℕ) : dyadicSpread n = highBit n - lowBit n := rfl

/-- The dyadic variation `V(n) = n_0 + ∑_{k=1}^∞ |n_k - n_{k-1}|`. -/
@[expose] def dyadicVariation (n : ℕ) : ℕ :=
  binDigit n 0 + ∑ k ∈ Finset.range (highBit n + 1),
    Int.natAbs ((binDigit n (k + 1) : ℤ) - (binDigit n k : ℤ))
theorem dyadicVariation_def (n : ℕ) :
    dyadicVariation n = binDigit n 0 + ∑ k ∈ Finset.range (highBit n + 1),
      Int.natAbs ((binDigit n (k + 1) : ℤ) - (binDigit n k : ℤ)) := rfl
@[simp] theorem dyadicVariation_zero : dyadicVariation 0 = 0 := by simp [dyadicVariation_def]

/-! ### 2. Contiguous 1-Bit Block Decompositions -/

/-- `[l, t]` is a maximal contiguous block of `1`-bits in the binary expansion of `n`. -/
@[expose] def IsBlockPair (n l t : ℕ) : Prop :=
  l ≤ t ∧ (∀ k ∈ Finset.Icc l t, n.testBit k = true) ∧
    (l = 0 ∨ n.testBit (l - 1) = false) ∧ n.testBit (t + 1) = false
instance (n l t : ℕ) : Decidable (IsBlockPair n l t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
theorem isBlockPair_def (n l t : ℕ) :
    IsBlockPair n l t = (l ≤ t ∧ (∀ k ∈ Finset.Icc l t, n.testBit k = true) ∧
      (l = 0 ∨ n.testBit (l - 1) = false) ∧ n.testBit (t + 1) = false) := rfl
theorem isBlockPair_iff {n l t : ℕ} :
    IsBlockPair n l t ↔ l ≤ t ∧ (∀ k ∈ Finset.Icc l t, n.testBit k = true) ∧
      (l = 0 ∨ n.testBit (l - 1) = false) ∧ n.testBit (t + 1) = false := Iff.rfl

/-- The finite set of maximal contiguous `1`-bit block pairs `(l, t)` of `n`. -/
@[expose] def blockPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 0 (highBit n)) ×ˢ (Finset.Icc 0 (highBit n))).filter
    (fun p ↦ IsBlockPair n p.1 p.2)
theorem blockPairs_def (n : ℕ) :
    blockPairs n = ((Finset.Icc 0 (highBit n)) ×ˢ (Finset.Icc 0 (highBit n))).filter
      (fun p ↦ IsBlockPair n p.1 p.2) := rfl

@[simp] theorem mem_blockPairs_iff {n l t : ℕ} : (l, t) ∈ blockPairs n ↔ IsBlockPair n l t := by
  rw [blockPairs_def, Finset.mem_filter, Finset.mem_product]
  refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
  have ht := h.2.1 t (Finset.right_mem_Icc.mpr h.1)
  have htle : t ≤ highBit n := by
    by_contra hlt; push Not at hlt; rw [eq_false_of_highBit_lt hlt] at ht; cases ht
  exact ⟨⟨Finset.mem_Icc.mpr ⟨Nat.zero_le l, h.1.trans htle⟩,
    Finset.mem_Icc.mpr ⟨Nat.zero_le t, htle⟩⟩, h⟩

/-- The set of lower block endpoints of `n`. -/
@[expose] def lowerEndpoints (n : ℕ) : Finset ℕ := (blockPairs n).image Prod.fst
theorem lowerEndpoints_def (n : ℕ) : lowerEndpoints n = (blockPairs n).image Prod.fst := rfl
/-- The set of upper block endpoints of `n`. -/
@[expose] def upperEndpoints (n : ℕ) : Finset ℕ := (blockPairs n).image Prod.snd
theorem upperEndpoints_def (n : ℕ) : upperEndpoints n = (blockPairs n).image Prod.snd := rfl

theorem blockPairs_separation {n l₁ t₁ l₂ t₂ : ℕ} (h₁ : (l₁, t₁) ∈ blockPairs n)
    (h₂ : (l₂, t₂) ∈ blockPairs n) (hlt : t₂ < t₁) : t₂ + 2 ≤ l₁ := by
  rw [mem_blockPairs_iff] at h₁ h₂
  by_contra hle; push Not at hle
  by_cases heq : l₁ = t₂ + 1
  · have ht₂ := h₂.2.1 t₂ (Finset.right_mem_Icc.mpr h₂.1)
    rcases h₁.2.2.1 with hl0 | hl1
    · omega
    · have hsub : l₁ - 1 = t₂ := by omega
      rw [hsub, ht₂] at hl1; cases hl1
  · have htrue := h₁.2.1 (t₂ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [h₂.2.2.2] at htrue; cases htrue

private theorem blockPairs_fst_injOn (n : ℕ) : Set.InjOn Prod.fst (blockPairs n : Set (ℕ × ℕ)) := by
  rintro ⟨l₁, t₁⟩ h₁ ⟨l₂, t₂⟩ h₂ (rfl : l₁ = l₂)
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have := blockPairs_separation h₂ h₁ hlt; have := (mem_blockPairs_iff.mp h₁).1; omega
  · rfl
  · have := blockPairs_separation h₁ h₂ hgt; have := (mem_blockPairs_iff.mp h₂).1; omega

private theorem blockPairs_snd_injOn (n : ℕ) : Set.InjOn Prod.snd (blockPairs n : Set (ℕ × ℕ)) := by
  have haux : ∀ {l₁ l₂ t : ℕ},
      (l₁, t) ∈ blockPairs n → (l₂, t) ∈ blockPairs n → l₁ < l₂ → False :=
    fun {l₁ l₂ t} h₁ h₂ hlt ↦ by
      have hle := (mem_blockPairs_iff.mp h₂).1
      have htrue := (mem_blockPairs_iff.mp h₁).2.1 (l₂ - 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases (mem_blockPairs_iff.mp h₂).2.2.1 with hl0 | hfalse
      · omega
      · rw [htrue] at hfalse; cases hfalse
  rintro ⟨l₁, t₁⟩ h₁ ⟨l₂, t₂⟩ h₂ (rfl : t₁ = t₂)
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h ↦ haux h₁ h₂ h)
  · rfl
  · exact absurd hgt (fun h ↦ haux h₂ h₁ h)

theorem card_lowerEndpoints (n : ℕ) : (lowerEndpoints n).card = (blockPairs n).card :=
  Finset.card_image_of_injOn (blockPairs_fst_injOn n)
theorem card_upperEndpoints (n : ℕ) : (upperEndpoints n).card = (blockPairs n).card :=
  Finset.card_image_of_injOn (blockPairs_snd_injOn n)

private theorem exists_mem_blockPairs_of_testBit {n k : ℕ} (hk : n.testBit k = true) :
    ∃ p ∈ blockPairs n, k ∈ Finset.Icc p.1 p.2 := by
  have hk_hi : k ≤ highBit n := by
    by_contra hlt; push Not at hlt; rw [eq_false_of_highBit_lt hlt] at hk; cases hk
  let L := (Finset.Icc 0 k).filter (fun l ↦ ∀ m ∈ Finset.Icc l k, n.testBit m = true)
  have hkL : k ∈ L := Finset.mem_filter.mpr ⟨Finset.right_mem_Icc.mpr (Nat.zero_le k),
    fun m hm ↦ by
      obtain rfl := le_antisymm (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hm).1; exact hk⟩
  let l := L.min' ⟨k, hkL⟩
  have hl_mem := Finset.min'_mem L ⟨k, hkL⟩
  have hlk : l ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl_mem).1).2
  have hl_all := (Finset.mem_filter.mp hl_mem).2
  let T := (Finset.Icc k (highBit n)).filter (fun t ↦ ∀ m ∈ Finset.Icc k t, n.testBit m = true)
  have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr hk_hi,
    fun m hm ↦ by
      obtain rfl := le_antisymm (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hm).1; exact hk⟩
  let t := T.max' ⟨k, hkT⟩
  have ht_mem := Finset.max'_mem T ⟨k, hkT⟩
  have hkt : k ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).1
  have ht_hi : t ≤ highBit n := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).2
  have ht_all := (Finset.mem_filter.mp ht_mem).2
  refine ⟨(l, t), mem_blockPairs_iff.mpr ⟨hlk.trans hkt, ?_, ?_, ?_⟩, Finset.mem_Icc.mpr ⟨hlk, hkt⟩⟩
  · intro m hm; rcases le_or_gt m k with hmk | hkm
    · exact hl_all m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hmk⟩)
    · exact ht_all m (Finset.mem_Icc.mpr ⟨hkm.le, (Finset.mem_Icc.mp hm).2⟩)
  · by_cases hl0 : l = 0
    · exact Or.inl hl0
    · right; cases hb : n.testBit (l - 1)
      · rfl
      · exfalso
        have := Finset.min'_le L (l - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, fun m hm ↦ by
            rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).1 with rfl | _
            · exact hb
            · exact hl_all m (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm).2⟩)⟩); omega
  · by_cases hthi : t = highBit n
    · rw [hthi]; exact eq_false_of_highBit_lt (Nat.lt_succ_self _)
    · cases hb : n.testBit (t + 1)
      · rfl
      · exfalso
        have := Finset.le_max' T (t + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun m hm ↦ by
            rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | _
            · exact hb
            · exact ht_all m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by omega⟩)⟩); omega

theorem sum_blockPairs_eq (n : ℕ) :
    ∑ p ∈ blockPairs n, ∑ k ∈ Finset.Icc p.1 p.2, 2 ^ k = n := by
  have hdisj : (blockPairs n : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ Finset.Icc p.1 p.2) := by
    rintro ⟨l₁, t₁⟩ h₁ ⟨l₂, t₂⟩ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    obtain ⟨hl₁, ht₁⟩ := Finset.mem_Icc.mp hk₁; obtain ⟨hl₂, ht₂⟩ := Finset.mem_Icc.mp hk₂
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have := blockPairs_separation h₂ h₁ hlt; omega
    · subst heq; exact hne (blockPairs_snd_injOn n h₁ h₂ rfl)
    · have := blockPairs_separation h₁ h₂ hgt; omega
  rw [← Finset.sum_biUnion hdisj]
  have hbiU : (blockPairs n).biUnion (fun p ↦ Finset.Icc p.1 p.2) =
      (Finset.range (highBit n + 1)).filter (fun k ↦ n.testBit k = true) := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, fun ⟨_, hk_tb⟩ ↦ exists_mem_blockPairs_of_testBit hk_tb⟩
    rintro ⟨⟨l, t⟩, hp, hk_icc⟩; have htb := (mem_blockPairs_iff.mp hp).2.1 k hk_icc
    refine ⟨?_, htb⟩
    by_contra hge; push Not at hge; rw [eq_false_of_highBit_lt hge] at htb; cases htb
  rw [hbiU]
  calc
    ∑ k ∈ (Finset.range (highBit n + 1)).filter (fun k ↦ n.testBit k = true), 2 ^ k
      = ∑ k ∈ Finset.range (highBit n + 1), if n.testBit k = true then 2 ^ k else 0 :=
          Finset.sum_filter _ _
    _ = ∑ k ∈ Finset.range (highBit n + 1), binDigit n k * 2 ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [binDigit_eq_ite_testBit]; cases n.testBit k <;> simp
    _ = n := (eq_sum_binDigit_mul_two_pow n (highBit n + 1) (lt_two_pow_highBit_succ n)).symm

theorem blockPairs_inj : Function.Injective blockPairs := fun n₁ n₂ h ↦ by
  rw [← sum_blockPairs_eq n₁, ← sum_blockPairs_eq n₂, h]

theorem highBit_mem_upperEndpoints {n : ℕ} (hn : 1 ≤ n) : highBit n ∈ upperEndpoints n := by
  obtain ⟨⟨l, t⟩, hp, hk⟩ :=
    exists_mem_blockPairs_of_testBit (testBit_highBit_of_ne_zero (Nat.pos_iff_ne_zero.mp hn))
  have ht_le := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
  exact Finset.mem_image.mpr ⟨(l, t), hp, le_antisymm ht_le (Finset.mem_Icc.mp hk).2⟩

theorem lowBit_mem_lowerEndpoints {n : ℕ} (hn : 1 ≤ n) : lowBit n ∈ lowerEndpoints n := by
  obtain ⟨⟨l, t⟩, hp, hk⟩ :=
    exists_mem_blockPairs_of_testBit (testBit_lowBit_of_ne_zero (Nat.pos_iff_ne_zero.mp hn))
  have hl_tb :=
    (mem_blockPairs_iff.mp hp).2.1 l (Finset.left_mem_Icc.mpr (mem_blockPairs_iff.mp hp).1)
  have hlo_le : lowBit n ≤ l := by
    by_contra hlt; push Not at hlt; rw [testBit_eq_false_of_lt_lowBit hlt] at hl_tb; cases hl_tb
  exact Finset.mem_image.mpr ⟨(l, t), hp, le_antisymm (Finset.mem_Icc.mp hk).1 hlo_le⟩

/-- Exact relation `V(n) = 2 * #(blockPairs n)`. -/
theorem dyadicVariation_eq_two_mul_card_blockPairs (n : ℕ) :
    dyadicVariation n = 2 * (blockPairs n).card := by
  let N := highBit n + 1
  let Up := (Finset.range N).filter (fun k ↦ n.testBit k = false ∧ n.testBit (k + 1) = true)
  let Down := (Finset.range N).filter (fun k ↦ n.testBit k = true ∧ n.testBit (k + 1) = false)
  have hsum_split : ∑ k ∈ Finset.range N,
      Int.natAbs ((binDigit n (k + 1) : ℤ) - (binDigit n k : ℤ)) = Up.card + Down.card := by
    have hterm : ∀ k : ℕ, Int.natAbs ((binDigit n (k + 1) : ℤ) - (binDigit n k : ℤ)) =
        (if n.testBit k = false ∧ n.testBit (k + 1) = true then 1 else 0) +
        (if n.testBit k = true ∧ n.testBit (k + 1) = false then 1 else 0) := fun k ↦ by
      rw [binDigit_eq_ite_testBit, binDigit_eq_ite_testBit]
      cases n.testBit k <;> cases n.testBit (k + 1) <;> decide
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.card_filter]; rfl
  have hDown : Down = upperEndpoints n := by
    ext x
    simp only [Down, upperEndpoints_def, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hx, hx1⟩; obtain ⟨⟨l, t'⟩, hp, hk⟩ := exists_mem_blockPairs_of_testBit hx
      have hp' := mem_blockPairs_iff.mp hp
      have ht'_le : t' ≤ x := by
        by_contra hlt; push Not at hlt
        have htrue := hp'.2.1 (x + 1)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1.trans (Nat.le_succ x), hlt⟩)
        rw [hx1] at htrue; cases htrue
      obtain rfl : t' = x := le_antisymm ht'_le (Finset.mem_Icc.mp hk).2
      exact ⟨(l, t'), hp, rfl⟩
    · rintro ⟨⟨l, t'⟩, hp, rfl⟩; have hp' := mem_blockPairs_iff.mp hp
      have ht_hi : t' < N := by
        have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
        dsimp only [N]; omega
      exact ⟨ht_hi, hp'.2.1 t' (Finset.right_mem_Icc.mpr hp'.1), hp'.2.2.2⟩
  have hUp : Up.image (· + 1) = (lowerEndpoints n).erase 0 := by
    ext x; simp only [Up, lowerEndpoints_def, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, ⟨_, hk, hk1⟩, rfl⟩
      obtain ⟨⟨l, t⟩, hp, hmem⟩ := exists_mem_blockPairs_of_testBit hk1
      have hp' := mem_blockPairs_iff.mp hp
      have hk_le : k ≤ t := by have := (Finset.mem_Icc.mp hmem).2; omega
      have hge : k + 1 ≤ l := by
        by_contra hlt; push Not at hlt
        have htrue := hp'.2.1 k (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩)
        rw [hk] at htrue; cases htrue
      obtain rfl : l = k + 1 := le_antisymm (Finset.mem_Icc.mp hmem).1 hge
      exact ⟨Nat.succ_ne_zero k, ⟨(k + 1, t), hp, rfl⟩⟩
    · rintro ⟨hx0, ⟨⟨l, t⟩, hp, hfl⟩⟩; subst hfl
      have hp' := mem_blockPairs_iff.mp hp
      have hl_hi : l - 1 < N := by
        have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        dsimp only [N]; omega
      have hl_false : n.testBit (l - 1) = false := by
        rcases hp'.2.2.1 with h0 | hf
        · exact absurd h0 hx0
        · exact hf
      have hsucc : l - 1 + 1 = l := Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)
      exact ⟨l - 1, ⟨hl_hi, hl_false, hsucc ▸ hp'.2.1 l (Finset.left_mem_Icc.mpr hp'.1)⟩, hsucc⟩
  have hUp_card : Up.card = ((lowerEndpoints n).erase 0).card := by
    rw [← hUp, Finset.card_image_of_injective Up (fun _ _ h ↦ Nat.succ.inj h)]
  have h0_iff : 0 ∈ lowerEndpoints n ↔ n.testBit 0 = true := by
    simp only [lowerEndpoints_def, Finset.mem_image]
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rintro ⟨⟨l, t⟩, hp, h0⟩; rw [← h0]
      exact (mem_blockPairs_iff.mp hp).2.1 l
        (Finset.left_mem_Icc.mpr (mem_blockPairs_iff.mp hp).1)
    · obtain ⟨⟨l, t⟩, hp, hmem⟩ := exists_mem_blockPairs_of_testBit h0
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Icc.mp hmem).1
      exact ⟨(0, t), hp, rfl⟩
  rw [dyadicVariation_def, hsum_split, hDown, card_upperEndpoints, hUp_card]
  rw [binDigit_eq_ite_testBit]
  by_cases h0 : n.testBit 0 = true
  · have hcard0 := Finset.card_erase_add_one (h0_iff.mpr h0)
    rw [card_lowerEndpoints] at hcard0; simp only [h0, ↓reduceIte]; omega
  · have hnot : 0 ∉ lowerEndpoints n := fun hm ↦ h0 (h0_iff.mp hm)
    rw [Finset.erase_eq_of_notMem hnot, card_lowerEndpoints]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]; omega

theorem two_mul_card_blockPairs_le_dyadicVariation_add_one (n : ℕ) :
    2 * (blockPairs n).card ≤ dyadicVariation n + 1 := by
  rw [dyadicVariation_eq_two_mul_card_blockPairs]; omega

theorem dyadicVariation_le_two_mul_card_blockPairs (n : ℕ) :
    dyadicVariation n ≤ 2 * (blockPairs n).card := by
  rw [dyadicVariation_eq_two_mul_card_blockPairs]

/-! ### 3. Dyadic Shell Endpoint Sets `A_s` -/

/-- The set of values of `seq` lying in the `s`-th dyadic shell `[2^s, 2^{s+1})`. -/
@[expose] def shellValues (seq : ℕ → ℕ) (s : ℕ) : Set ℕ :=
  {m | (∃ k, seq k = m) ∧ 2 ^ s ≤ m ∧ m < 2 ^ (s + 1)}
theorem shellValues_def (seq : ℕ → ℕ) (s : ℕ) :
    shellValues seq s = {m | (∃ k, seq k = m) ∧ 2 ^ s ≤ m ∧ m < 2 ^ (s + 1)} := rfl

/-- The union of lower block endpoints over `shellValues seq s`. -/
@[expose] def shellLowerSet (seq : ℕ → ℕ) (s : ℕ) : Set ℕ :=
  ⋃ m ∈ shellValues seq s, (lowerEndpoints m : Set ℕ)
theorem shellLowerSet_def (seq : ℕ → ℕ) (s : ℕ) :
    shellLowerSet seq s = ⋃ m ∈ shellValues seq s, (lowerEndpoints m : Set ℕ) := rfl
/-- The union of upper block endpoints over `shellValues seq s`. -/
@[expose] def shellUpperSet (seq : ℕ → ℕ) (s : ℕ) : Set ℕ :=
  ⋃ m ∈ shellValues seq s, (upperEndpoints m : Set ℕ)
theorem shellUpperSet_def (seq : ℕ → ℕ) (s : ℕ) :
    shellUpperSet seq s = ⋃ m ∈ shellValues seq s, (upperEndpoints m : Set ℕ) := rfl

/-- The `s`-th shell endpoint set `A_s`. -/
@[expose] noncomputable def shellEndpointSet (seq : ℕ → ℕ) (s : ℕ) : Finset ℕ :=
  ((Finset.Icc 0 s).finite_toSet.inter_of_left
    {u | u ∈ shellLowerSet seq s ∨ u ∈ shellUpperSet seq s}).toFinset
theorem shellEndpointSet_def (seq : ℕ → ℕ) (s : ℕ) :
    shellEndpointSet seq s =
      ((Finset.Icc 0 s).finite_toSet.inter_of_left
        {u | u ∈ shellLowerSet seq s ∨ u ∈ shellUpperSet seq s}).toFinset := rfl

theorem mem_shellEndpointSet_iff {seq : ℕ → ℕ} {s u : ℕ} :
    u ∈ shellEndpointSet seq s ↔
      ∃ m ∈ shellValues seq s, u ∈ lowerEndpoints m ∨ u ∈ upperEndpoints m := by
  rw [shellEndpointSet_def, Set.Finite.mem_toFinset]
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq,
    shellLowerSet_def, shellUpperSet_def, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨m, hm, hu⟩ | ⟨m, hm, hu⟩ <;> exact ⟨m, hm, by tauto⟩, ?_⟩
  rintro ⟨m, hm, hu⟩
  have hs : highBit m = s := highBit_eq_of_pow_le_of_lt hm.2.1 hm.2.2
  have hus : u ≤ s := by
    rcases hu with hlo | hup
    · obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hlo
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2; omega
    · obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hup
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2; omega
  exact ⟨⟨Nat.zero_le u, hus⟩, hu.elim (fun h ↦ Or.inl ⟨m, hm, h⟩) (fun h ↦ Or.inr ⟨m, hm, h⟩)⟩

theorem card_shellEndpointSet_le_add (seq : ℕ → ℕ) (s : ℕ) :
    (shellEndpointSet seq s).card ≤
      ((Finset.Icc 0 s).finite_toSet.inter_of_left (shellLowerSet seq s)).toFinset.card +
      ((Finset.Icc 0 s).finite_toSet.inter_of_left (shellUpperSet seq s)).toFinset.card := by
  have hsub : shellEndpointSet seq s ⊆
      ((Finset.Icc 0 s).finite_toSet.inter_of_left (shellLowerSet seq s)).toFinset ∪
      ((Finset.Icc 0 s).finite_toSet.inter_of_left (shellUpperSet seq s)).toFinset :=
    fun u hu ↦ by
      rw [shellEndpointSet_def, Set.Finite.mem_toFinset] at hu
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Set.mem_ofPred_eq] at hu ⊢
      tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_upperTriangular_prod (A : Finset ℕ) :
    ((A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2)).card = A.card * (A.card + 1) / 2 := by
  let T := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2)
  let D := A.image (fun x ↦ (x, x))
  have hunion : T ∪ T.image Prod.swap = A ×ˢ A := by
    ext ⟨x, y⟩; simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    refine ⟨?_, fun ⟨hx, hy⟩ ↦ ?_⟩
    · rintro (⟨hxy, _⟩ | ⟨_, _, ⟨⟨ha, hb⟩, _⟩, rfl, rfl⟩)
      · exact hxy
      · exact ⟨hb, ha⟩
    · rcases le_total x y with hle | hge
      · exact Or.inl ⟨⟨hx, hy⟩, hle⟩
      · exact Or.inr ⟨y, x, ⟨⟨hy, hx⟩, hge⟩, rfl, rfl⟩
  have hinter : T ∩ T.image Prod.swap = D := by
    ext ⟨x, y⟩; simp only [T, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨hx, _⟩, hxy⟩, ⟨a, b, ⟨_, hba⟩, rfl, rfl⟩⟩
      obtain rfl : a = b := le_antisymm hba hxy; exact ⟨a, hx, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨x, x, ⟨⟨hx, hx⟩, le_rfl⟩, rfl, rfl⟩⟩
  have hsum := Finset.card_union_add_card_inter T (T.image Prod.swap)
  rw [hunion, hinter, Finset.card_product, Finset.card_image_of_injective T Prod.swap_injective,
    Finset.card_image_of_injective A fun _ _ h ↦ (Prod.mk.inj h).1] at hsum
  have h2 : 2 * T.card = A.card * (A.card + 1) := by linarith
  change T.card = _; omega

/-- Finiteness and cardinality bound `≤ 2^{|A_s|(|A_s|+1)/2} - 1` for `shellValues seq s`. -/
theorem shellValues_finite_and_ncard_le (seq : ℕ → ℕ) (s : ℕ) :
    (shellValues seq s).Finite ∧
      (shellValues seq s).ncard ≤
        2 ^ ((shellEndpointSet seq s).card * ((shellEndpointSet seq s).card + 1) / 2) - 1 := by
  classical
  have hfin : (shellValues seq s).Finite :=
    (Finset.Icc (2 ^ s) (2 ^ (s + 1))).finite_toSet.subset fun _ hm ↦
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm.2.1, hm.2.2.le⟩)
  refine ⟨hfin, ?_⟩
  let A := shellEndpointSet seq s
  let T := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2)
  let S := hfin.toFinset
  have hS_ncard : (shellValues seq s).ncard = S.card := by
    rw [← Set.ncard_coe_finset S]; congr 1; ext m; simp [S]
  rw [hS_ncard]
  have hmap : ∀ m ∈ S, blockPairs m ∈ T.powerset.erase ∅ := fun m hm ↦ by
    have hm' := hfin.mem_toFinset.mp hm
    rw [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨fun hemp ↦ ?_, fun ⟨l, t⟩ hp ↦ ?_⟩
    · have hhi := highBit_mem_upperEndpoints (Nat.one_le_two_pow.trans hm'.2.1)
      rw [upperEndpoints_def, hemp, Finset.image_empty] at hhi; simp at hhi
    · have hl : l ∈ A := mem_shellEndpointSet_iff.mpr
        ⟨m, hm', Or.inl (Finset.mem_image.mpr ⟨(l, t), hp, rfl⟩)⟩
      have ht : t ∈ A := mem_shellEndpointSet_iff.mpr
        ⟨m, hm', Or.inr (Finset.mem_image.mpr ⟨(l, t), hp, rfl⟩)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl, ht⟩, (mem_blockPairs_iff.mp hp).1⟩
  have hle : S.card ≤ (T.powerset.erase ∅).card :=
    Finset.card_le_card_of_injOn blockPairs hmap (fun _ _ _ _ h ↦ blockPairs_inj h)
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset T), Finset.card_powerset,
    card_upperTriangular_prod] at hle
  exact hle

/-- Characterization of `sup_{s ∈ ℕ} |A_s| < ∞` in terms of uniform shell finiteness and
uniformly bounded variation `sup_{k ∈ ℕ} V(n_k) < ∞`. -/
theorem bddAbove_card_shellEndpointSet_iff {seq : ℕ → ℕ} (hseq : ∀ k, 1 ≤ seq k) :
    (∃ C, ∀ s, (shellEndpointSet seq s).card ≤ C) ↔
      (∃ C₁, ∀ s, (shellValues seq s).ncard ≤ C₁) ∧
      (∃ C₂, ∀ k, dyadicVariation (seq k) ≤ C₂) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩
    refine ⟨⟨2 ^ (C * (C + 1) / 2) - 1, fun s ↦ ?_⟩, ⟨2 * C, fun k ↦ ?_⟩⟩
    · have h1 := (shellValues_finite_and_ncard_le seq s).2
      have h2 : (shellEndpointSet seq s).card * ((shellEndpointSet seq s).card + 1) / 2 ≤
          C * (C + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (hC s) (Nat.succ_le_succ (hC s)))
      exact h1.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h2) 1)
    · have hk_pos : seq k ≠ 0 := by have := hseq k; omega
      let s := highBit (seq k)
      have hmem : seq k ∈ shellValues seq s :=
        ⟨⟨k, rfl⟩, two_pow_highBit_le hk_pos, lt_two_pow_highBit_succ (seq k)⟩
      have hsub : lowerEndpoints (seq k) ⊆ shellEndpointSet seq s := fun _ hu ↦
        mem_shellEndpointSet_iff.mpr ⟨seq k, hmem, Or.inl hu⟩
      have hcard : (blockPairs (seq k)).card ≤ C := by
        rw [← card_lowerEndpoints]; exact (Finset.card_le_card hsub).trans (hC s)
      exact (dyadicVariation_le_two_mul_card_blockPairs (seq k)).trans (by omega)
  · rintro ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
    refine ⟨C₁ * (C₂ + 1), fun s ↦ ?_⟩
    let S := (shellValues_finite_and_ncard_le seq s).1.toFinset
    have hS_card : S.card ≤ C₁ := by
      have heq : (shellValues seq s).ncard = S.card := by
        rw [← Set.ncard_coe_finset S]; congr 1; ext m; simp [S]
      rw [← heq]; exact hC₁ s
    have hsub : shellEndpointSet seq s ⊆
        S.biUnion (fun m ↦ lowerEndpoints m ∪ upperEndpoints m) := fun u hu ↦ by
      obtain ⟨m, hm, hlu⟩ := mem_shellEndpointSet_iff.mp hu
      refine Finset.mem_biUnion.mpr
        ⟨m, (shellValues_finite_and_ncard_le seq s).1.mem_toFinset.mpr hm, ?_⟩
      rwa [Finset.mem_union]
    have hterm : ∀ m ∈ S, (lowerEndpoints m ∪ upperEndpoints m).card ≤ C₂ + 1 := fun m hm ↦ by
      obtain ⟨k, rfl⟩ := ((shellValues_finite_and_ncard_le seq s).1.mem_toFinset.mp hm).1
      calc
        (lowerEndpoints (seq k) ∪ upperEndpoints (seq k)).card
          ≤ (lowerEndpoints (seq k)).card + (upperEndpoints (seq k)).card :=
              Finset.card_union_le _ _
        _ = 2 * (blockPairs (seq k)).card := by
              rw [card_lowerEndpoints, card_upperEndpoints]; omega
        _ ≤ dyadicVariation (seq k) + 1 := two_mul_card_blockPairs_le_dyadicVariation_add_one _
        _ ≤ C₂ + 1 := Nat.succ_le_succ (hC₂ k)
    calc
      (shellEndpointSet seq s).card
        ≤ (S.biUnion (fun m ↦ lowerEndpoints m ∪ upperEndpoints m)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ m ∈ S, (lowerEndpoints m ∪ upperEndpoints m).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, (C₂ + 1) := Finset.sum_le_sum hterm
      _ = S.card * (C₂ + 1) := by simp
      _ ≤ C₁ * (C₂ + 1) := Nat.mul_le_mul_right _ hS_card

/-! ### 4. Specific Sequence Evaluations (Corollaries 2–4 & Remarks 1–2) -/

private theorem testBit_sum_finset_two_pow (S : Finset ℕ) (i : ℕ) :
    (∑ j ∈ S, 2 ^ j).testBit i = decide (i ∈ S) := by
  induction i generalizing S with
  | zero =>
    rw [Nat.testBit_zero]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      by_cases ha0 : a = 0
      · subst ha0
        have hnot : (∑ j ∈ S, 2 ^ j) % 2 ≠ 1 := of_decide_eq_false (ih.trans (decide_eq_false ha))
        simp only [pow_zero, Finset.mem_insert, true_or, decide_true]
        exact decide_eq_true (by omega)
      · rcases dvd_pow_self 2 ha0 with ⟨q, hq⟩
        rw [hq, show (2 * q + ∑ j ∈ S, 2 ^ j) % 2 = (∑ j ∈ S, 2 ^ j) % 2 by omega, ih]
        simp [Ne.symm ha0]
  | succ i ih =>
    rw [Nat.testBit_succ]
    let S' := (S.erase 0).image (· - 1)
    have hsplit : ∑ j ∈ S, 2 ^ j = (if 0 ∈ S then 1 else 0) + 2 * ∑ m ∈ S', 2 ^ m := by
      have herase : ∑ j ∈ S, 2 ^ j = (if 0 ∈ S then 1 else 0) + ∑ j ∈ S.erase 0, 2 ^ j := by
        split_ifs with h0
        · rw [← Finset.add_sum_erase S (fun j ↦ 2 ^ j) h0, pow_zero]
        · rw [Finset.erase_eq_of_notMem h0, zero_add]
      rw [herase]; congr 1
      have hinj : Set.InjOn (· - 1) (S.erase 0 : Set ℕ) := fun a ha b hb hab ↦ by
        have ha0 := (Finset.mem_erase.mp ha).1; have hb0 := (Finset.mem_erase.mp hb).1
        dsimp only at hab; omega
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hdiv : (∑ j ∈ S, 2 ^ j) / 2 = ∑ m ∈ S', 2 ^ m := by rw [hsplit]; split_ifs <;> omega
    rw [hdiv, ih S']
    simp only [S', Finset.mem_image, Finset.mem_erase, decide_eq_decide]
    exact ⟨fun ⟨j, ⟨_, hjS⟩, hji⟩ ↦ by rwa [show i + 1 = j by omega],
      fun hiS ↦ ⟨i + 1, ⟨Nat.succ_ne_zero i, hiS⟩, rfl⟩⟩

private theorem blockPairs_eq_singleton_of_testBit {n a b : ℕ} (hab : a ≤ b)
    (htb : ∀ i : ℕ, n.testBit i = decide (a ≤ i ∧ i ≤ b)) : blockPairs n = {(a, b)} := by
  ext ⟨l, t⟩
  simp only [mem_blockPairs_iff, isBlockPair_iff, htb, Finset.mem_singleton, Prod.mk.injEq,
    decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun ⟨hlt, hall, _, _⟩ ↦ ?_, ?_⟩
  · have := hall l (Finset.left_mem_Icc.mpr hlt); have := hall t (Finset.right_mem_Icc.mpr hlt)
    omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨hab, fun _ hm ↦ Finset.mem_Icc.mp hm, ?_, by omega⟩
    by_cases hl0 : l = 0
    · exact Or.inl hl0
    · exact Or.inr (by omega)

private theorem blockPairs_eq_pair_of_testBit {n a b c d : ℕ} (hab : a ≤ b) (hbc : b + 1 < c)
    (hcd : c ≤ d) (htb : ∀ i : ℕ, n.testBit i = decide ((a ≤ i ∧ i ≤ b) ∨ (c ≤ i ∧ i ≤ d))) :
    blockPairs n = {(a, b), (c, d)} := by
  ext ⟨l, t⟩
  simp only [mem_blockPairs_iff, isBlockPair_iff, htb, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun ⟨hlt, hall, _, _⟩ ↦ ?_, ?_⟩
  · rcases hall l (Finset.left_mem_Icc.mpr hlt) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hall t (Finset.right_mem_Icc.mpr hlt) with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · have h := hall (b + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
    · omega
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨hab, fun _ hm ↦ Or.inl (Finset.mem_Icc.mp hm), ?_, by omega⟩
      by_cases hl0 : l = 0
      · exact Or.inl hl0
      · exact Or.inr (by omega)
    · exact ⟨hcd, fun _ hm ↦ Or.inr (Finset.mem_Icc.mp hm), Or.inr (by omega), by omega⟩

private theorem blockPairs_two_pow (s : ℕ) : blockPairs (2 ^ s) = {(s, s)} :=
  blockPairs_eq_singleton_of_testBit le_rfl fun i ↦ by
    have h : 2 ^ s = ∑ j ∈ ({s} : Finset ℕ), 2 ^ j := by simp
    rw [h, testBit_sum_finset_two_pow]; simp only [Finset.mem_singleton, decide_eq_decide]; omega

private theorem blockPairs_two_pow_add_two_pow_endpoints {a b : ℕ} (hab : a < b) :
    ∀ p ∈ blockPairs (2 ^ a + 2 ^ b), p.1 ∈ ({a, b} : Finset ℕ) ∧ p.2 ∈ ({a, b} : Finset ℕ) := by
  have hsum : 2 ^ a + 2 ^ b = ∑ j ∈ ({a, b} : Finset ℕ), 2 ^ j := by rw [Finset.sum_pair (by omega)]
  by_cases h1 : b = a + 1
  · subst h1
    have hbp : blockPairs (2 ^ a + 2 ^ (a + 1)) = {(a, a + 1)} :=
      blockPairs_eq_singleton_of_testBit (by omega) fun i ↦ by
        rw [hsum, testBit_sum_finset_two_pow]
        simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_decide]; omega
    intro p hp; rw [hbp, Finset.mem_singleton] at hp; subst hp; simp
  · have hbp : blockPairs (2 ^ a + 2 ^ b) = {(a, a), (b, b)} :=
      blockPairs_eq_pair_of_testBit le_rfl (by omega) le_rfl fun i ↦ by
        rw [hsum, testBit_sum_finset_two_pow]
        simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_decide]; omega
    intro p hp; rw [hbp, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp

private theorem blockPairs_Icc_two_pow {a b : ℕ} (hab : a ≤ b) :
    blockPairs (∑ j ∈ Finset.Icc a b, 2 ^ j) = {(a, b)} :=
  blockPairs_eq_singleton_of_testBit hab fun i ↦ by
    rw [testBit_sum_finset_two_pow]; simp only [Finset.mem_Icc]

private theorem sum_Icc_zero_two_pow_lt (k : ℕ) : ∑ j ∈ Finset.Icc 0 k, 2 ^ j < 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), pow_succ']; omega

/-- The sequence `n_k = 2 ^ k` (Corollary 2). -/
@[expose] def seqTwoPow (k : ℕ) : ℕ := 2 ^ k
theorem seqTwoPow_def (k : ℕ) : seqTwoPow k = 2 ^ k := rfl

theorem card_shellEndpointSet_seqTwoPow (s : ℕ) : (shellEndpointSet seqTwoPow s).card = 1 := by
  have hset : shellEndpointSet seqTwoPow s = {s} := by
    ext u; rw [mem_shellEndpointSet_iff, Finset.mem_singleton]
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨m, ⟨⟨k, hk_eq⟩, hlo, hhi⟩, hlu⟩
      rw [← hk_eq, seqTwoPow_def] at hlo hhi hlu
      have hks : k = s := by
        have h := highBit_eq_of_pow_le_of_lt hlo hhi
        rwa [highBit_def, Nat.log_pow (by omega)] at h
      rw [hks] at hlu
      simpa [lowerEndpoints_def, upperEndpoints_def, blockPairs_two_pow] using hlu
    · subst hu
      refine ⟨2 ^ u, ⟨⟨u, rfl⟩, le_rfl, Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self u)⟩, ?_⟩
      simp [lowerEndpoints_def, blockPairs_two_pow]
  rw [hset, Finset.card_singleton]

private theorem card_shellEndpointSet_twoPow_add {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hflt : ∀ k, k ≠ 0 → f k < k) (s : ℕ) :
    (shellEndpointSet (fun k ↦ 2 ^ k + 2 ^ f k) s).card ≤ 2 := by
  have hsub : shellEndpointSet (fun k ↦ 2 ^ k + 2 ^ f k) s ⊆ {f s, s} := by
    intro u hu
    obtain ⟨m, ⟨⟨k, hk_eq⟩, hlo, hhi⟩, hlu⟩ := mem_shellEndpointSet_iff.mp hu
    dsimp only at hk_eq; rw [← hk_eq] at hlo hhi hlu
    rcases eq_or_ne k 0 with rfl | hk0
    · have hs1 : s = 1 := by
        have h2 := highBit_eq_of_pow_le_of_lt (by simpa [hf0] using hlo) (by simpa [hf0] using hhi)
        rw [← h2]; decide
      subst hs1; have hbp : blockPairs 2 = {(1, 1)} := by simpa using blockPairs_two_pow 1
      simp [hf0, lowerEndpoints_def, upperEndpoints_def, hbp] at hlu; simp [hlu]
    · have hlt_pow : 2 ^ f k < 2 ^ k := Nat.pow_lt_pow_right (by omega) (hflt k hk0)
      have hks : k = s := by
        have hhi' : 2 ^ k + 2 ^ f k < 2 ^ (k + 1) := by rw [pow_succ']; omega
        have h1 := highBit_eq_of_pow_le_of_lt hlo hhi
        have h2 := highBit_eq_of_pow_le_of_lt (Nat.le_add_right _ _) hhi'
        omega
      subst hks; have hcomm : 2 ^ k + 2 ^ f k = 2 ^ f k + 2 ^ k := by ring
      simp only [lowerEndpoints_def, upperEndpoints_def, Finset.mem_image] at hlu
      rcases hlu with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact (blockPairs_two_pow_add_two_pow_endpoints (hflt k hk0) p (hcomm ▸ hp)).1
      · exact (blockPairs_two_pow_add_two_pow_endpoints (hflt k hk0) p (hcomm ▸ hp)).2
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The sequence `n_k = 2 ^ k + 1` (Corollary 2). -/
@[expose] def seqTwoPowAddOne (k : ℕ) : ℕ := 2 ^ k + 1
theorem seqTwoPowAddOne_def (k : ℕ) : seqTwoPowAddOne k = 2 ^ k + 1 := rfl

theorem card_shellEndpointSet_seqTwoPowAddOne (s : ℕ) :
    (shellEndpointSet seqTwoPowAddOne s).card ≤ 2 := by
  have heq : seqTwoPowAddOne = fun k ↦ 2 ^ k + 2 ^ (0 : ℕ) := by ext k; simp [seqTwoPowAddOne_def]
  rw [heq]; exact card_shellEndpointSet_twoPow_add rfl (fun k hk ↦ Nat.pos_of_ne_zero hk) s

/-- The sequence `n_k = 2 ^ k + 2 ^ (k / 2)` (Corollary 2). -/
@[expose] def seqTwoPowAddHalf (k : ℕ) : ℕ := 2 ^ k + 2 ^ (k / 2)
theorem seqTwoPowAddHalf_def (k : ℕ) : seqTwoPowAddHalf k = 2 ^ k + 2 ^ (k / 2) := rfl

theorem card_shellEndpointSet_seqTwoPowAddHalf (s : ℕ) :
    (shellEndpointSet seqTwoPowAddHalf s).card ≤ 2 :=
  card_shellEndpointSet_twoPow_add rfl (fun k hk ↦ by omega) s

/-- The sequence `α_k^s = 2 ^ s + ∑_{j=0}^k 2 ^ j` (`1 ≤ s`, `k < s`, Corollary 3 & Remark 1). -/
@[expose] def alphaSeq (s k : ℕ) : ℕ := 2 ^ s + ∑ j ∈ Finset.range (k + 1), 2 ^ j
theorem alphaSeq_def (s k : ℕ) :
    alphaSeq s k = 2 ^ s + ∑ j ∈ Finset.range (k + 1), 2 ^ j := rfl

private theorem alphaSeq_eq_sum_insert {s k : ℕ} (hk : k < s) :
    alphaSeq s k = ∑ j ∈ insert s (Finset.Icc 0 k), 2 ^ j := by
  have hrange : Finset.range (k + 1) = Finset.Icc 0 k := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [alphaSeq_def, hrange, Finset.sum_insert (by simp; omega)]

private theorem alphaSeq_mem_shell {s k : ℕ} (hk : k < s) :
    2 ^ s ≤ alphaSeq s k ∧ alphaSeq s k < 2 ^ (s + 1) := by
  have hrange : Finset.range (k + 1) = Finset.Icc 0 k := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [alphaSeq_def, hrange]
  have h1 := sum_Icc_zero_two_pow_lt k
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show k + 1 ≤ s by omega)
  rw [pow_succ']; omega

private theorem blockPairs_alphaSeq_of_eq_pred {s k : ℕ} (hk : k + 1 = s) :
    blockPairs (alphaSeq s k) = {(0, s)} := by
  have heq : alphaSeq s k = ∑ j ∈ Finset.Icc 0 s, 2 ^ j := by
    rw [alphaSeq_eq_sum_insert (by omega)]; congr 1
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [heq]; exact blockPairs_Icc_two_pow (Nat.zero_le s)

private theorem blockPairs_alphaSeq_of_lt_pred {s k : ℕ} (hk : k + 1 < s) :
    blockPairs (alphaSeq s k) = {(0, k), (s, s)} :=
  blockPairs_eq_pair_of_testBit (Nat.zero_le k) hk le_rfl fun i ↦ by
    rw [alphaSeq_eq_sum_insert (by omega), testBit_sum_finset_two_pow]
    simp only [Finset.mem_insert, Finset.mem_Icc, decide_eq_decide]; omega

theorem dyadicVariation_alphaSeq_le_six {s k : ℕ} (_hs : 1 ≤ s) (hk : k < s) :
    dyadicVariation (alphaSeq s k) ≤ 6 := by
  rw [dyadicVariation_eq_two_mul_card_blockPairs]
  by_cases heq : k + 1 = s
  · rw [blockPairs_alphaSeq_of_eq_pred heq]; simp
  · rw [blockPairs_alphaSeq_of_lt_pred (by omega)]
    have hcard : ({(0, k), (s, s)} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_insert_le _ _
    omega

/-- For any enumeration `seq` of `{α_k^s : 1 ≤ s, k < s}`, the shell endpoint set `A_s` equals
`{0, 1}` when `s = 1` and `{0, ..., s} \ {s - 1}` when `s ≥ 2` (since `α_{s-1}^s = 2^{s+1} - 1`
has single block `[0, s]`), so `s ≤ |A_s|` for all `s ≥ 1` and `sup_s |A_s| = ∞` (Remark 1). -/
theorem card_shellEndpointSet_alphaSeq {seq : ℕ → ℕ}
    (hseq : Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ alphaSeq s k = m})
    {s : ℕ} (hs : 1 ≤ s) :
    (shellEndpointSet seq s).card = if s = 1 then 2 else s := by
  classical
  have hshell : ∀ k < s, alphaSeq s k ∈ shellValues seq s := fun k hk ↦ by
    refine ⟨?_, alphaSeq_mem_shell hk⟩
    have hmem : alphaSeq s k ∈ {m | ∃ s' k', 1 ≤ s' ∧ k' < s' ∧ alphaSeq s' k' = m} :=
      ⟨s, k, hs, hk, rfl⟩
    rwa [← hseq] at hmem
  by_cases hs1 : s = 1
  · subst hs1
    have hset : shellEndpointSet seq 1 = Finset.Icc 0 1 := by
      apply Finset.Subset.antisymm
      · intro u hu; rw [shellEndpointSet_def, Set.Finite.mem_toFinset] at hu; exact hu.1
      · intro u hu
        have hu1 : u ≤ 1 := (Finset.mem_Icc.mp hu).2
        rcases eq_or_ne u 0 with rfl | hu0
        · refine mem_shellEndpointSet_iff.mpr ⟨alphaSeq 1 0, hshell 0 (by omega), Or.inl ?_⟩
          simp [lowerEndpoints_def, blockPairs_alphaSeq_of_eq_pred rfl]
        · obtain rfl : u = 1 := by omega
          refine mem_shellEndpointSet_iff.mpr ⟨alphaSeq 1 0, hshell 0 (by omega), Or.inr ?_⟩
          simp [upperEndpoints_def, blockPairs_alphaSeq_of_eq_pred rfl]
    simp only [↓reduceIte, hset, Nat.card_Icc]
  · simp only [hs1, ↓reduceIte]
    have hset : shellEndpointSet seq s = (Finset.Icc 0 s).erase (s - 1) := by
      apply Finset.Subset.antisymm
      · intro u hu
        obtain ⟨m, ⟨⟨n, hn_eq⟩, hlo, hhi⟩, hlu⟩ := mem_shellEndpointSet_iff.mp hu
        rw [← hn_eq] at hlo hhi hlu
        have hmem_range : seq n ∈ Set.range seq := ⟨n, rfl⟩
        rw [hseq] at hmem_range
        obtain ⟨s', k', hs', hk', hα⟩ := hmem_range
        rw [← hα] at hlo hhi hlu
        have hss' : s' = s := by
          have h1 := highBit_eq_of_pow_le_of_lt
            (alphaSeq_mem_shell hk').1 (alphaSeq_mem_shell hk').2
          have h2 := highBit_eq_of_pow_le_of_lt hlo hhi
          omega
        subst hss'
        suffices hbounds : u ≠ s' - 1 ∧ u ≤ s' from
          Finset.mem_erase.mpr ⟨hbounds.1, Finset.mem_Icc.mpr ⟨Nat.zero_le u, hbounds.2⟩⟩
        by_cases heq : k' + 1 = s'
        · have hbp := blockPairs_alphaSeq_of_eq_pred heq
          simp only [lowerEndpoints_def, upperEndpoints_def, hbp, Finset.image_singleton,
            Finset.mem_singleton] at hlu
          rcases hlu with rfl | rfl <;> omega
        · have hbp := blockPairs_alphaSeq_of_lt_pred (show k' + 1 < s' by omega)
          simp only [lowerEndpoints_def, upperEndpoints_def, hbp, Finset.image_insert,
            Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hlu
          rcases hlu with (rfl | rfl) | (rfl | rfl) <;> omega
      · intro u hu
        rw [Finset.mem_erase, Finset.mem_Icc] at hu
        rcases eq_or_ne u s with rfl | hus
        · refine mem_shellEndpointSet_iff.mpr ⟨alphaSeq u 0, hshell 0 hs, Or.inr ?_⟩
          simp [upperEndpoints_def, blockPairs_alphaSeq_of_lt_pred (by omega : 0 + 1 < u)]
        · refine mem_shellEndpointSet_iff.mpr ⟨alphaSeq s u, hshell u (by omega), Or.inr ?_⟩
          simp [upperEndpoints_def, blockPairs_alphaSeq_of_lt_pred (by omega : u + 1 < s)]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
    omega

theorem not_bddAbove_card_shellEndpointSet_alphaSeq {seq : ℕ → ℕ}
    (hseq : Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ alphaSeq s k = m}) :
    ¬∃ C, ∀ s, (shellEndpointSet seq s).card ≤ C := by
  rintro ⟨C, hC⟩; have h := hC (C + 2)
  rw [card_shellEndpointSet_alphaSeq hseq (by omega)] at h; split_ifs at h <;> omega

/-- The sequence `β_k^s = ∑_{j=k}^s 2 ^ j` (`1 ≤ s`, `k < s`, Corollary 4 & Remark 2). -/
@[expose] def betaSeq (s k : ℕ) : ℕ := ∑ j ∈ Finset.Icc k s, 2 ^ j
theorem betaSeq_def (s k : ℕ) : betaSeq s k = ∑ j ∈ Finset.Icc k s, 2 ^ j := rfl

private theorem betaSeq_mem_shell {s k : ℕ} (hk : k < s) :
    2 ^ s ≤ betaSeq s k ∧ betaSeq s k < 2 ^ (s + 1) := by
  rw [betaSeq_def]
  exact ⟨Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.right_mem_Icc.mpr hk.le),
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.zero_le k))).trans_lt
      (sum_Icc_zero_two_pow_lt s)⟩

private theorem blockPairs_betaSeq {s k : ℕ} (hk : k < s) :
    blockPairs (betaSeq s k) = {(k, s)} :=
  betaSeq_def s k ▸ blockPairs_Icc_two_pow hk.le

theorem dyadicVariation_betaSeq_le_four {s k : ℕ} (_hs : 1 ≤ s) (hk : k < s) :
    dyadicVariation (betaSeq s k) ≤ 4 := by
  rw [dyadicVariation_eq_two_mul_card_blockPairs, blockPairs_betaSeq hk]; simp

theorem card_shellEndpointSet_betaSeq {seq : ℕ → ℕ}
    (hseq : Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ betaSeq s k = m})
    {s : ℕ} (hs : 1 ≤ s) :
    (shellEndpointSet seq s).card = s + 1 := by
  classical
  have hshell : ∀ k < s, betaSeq s k ∈ shellValues seq s := fun k hk ↦ by
    refine ⟨?_, betaSeq_mem_shell hk⟩
    have hmem : betaSeq s k ∈ {m | ∃ s' k', 1 ≤ s' ∧ k' < s' ∧ betaSeq s' k' = m} :=
      ⟨s, k, hs, hk, rfl⟩
    rwa [← hseq] at hmem
  have hset : shellEndpointSet seq s = Finset.Icc 0 s := by
    apply Finset.Subset.antisymm
    · intro u hu; rw [shellEndpointSet_def, Set.Finite.mem_toFinset] at hu; exact hu.1
    · intro u hu
      have hus : u ≤ s := (Finset.mem_Icc.mp hu).2
      by_cases hus_eq : u = s
      · subst hus_eq
        refine mem_shellEndpointSet_iff.mpr ⟨betaSeq u 0, hshell 0 hs, Or.inr ?_⟩
        simp [upperEndpoints_def, blockPairs_betaSeq hs]
      · refine mem_shellEndpointSet_iff.mpr ⟨betaSeq s u, hshell u (by omega), Or.inl ?_⟩
        simp [lowerEndpoints_def, blockPairs_betaSeq (by omega : u < s)]
  rw [hset, Nat.card_Icc]; omega

end Papers.arxiv_2302_12997
