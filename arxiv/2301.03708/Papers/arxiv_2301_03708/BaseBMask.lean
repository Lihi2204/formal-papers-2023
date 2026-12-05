module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.DiophantineCircuit

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Base-4 Bitstring Coding and Base-`2^b` Bitwise Block Masking

This module provides arithmetic foundations for the Diophantine MPCP encoding:
1. `encBits`: an injective, primitive recursive base-4 encoding of `List Bool` using digits
   `1` (`false`) and `2` (`true`), satisfying
   `encBits (u ++ v) = encBits u * 4 ^ v.length + encBits v`.
2. `geomSum`, `sum_digits_eq`, and `digit_sum_range`: base-`B` digit decomposition and uniqueness.
3. `maskRel_two_pow_sub_one_iff`, `maskRel_geomSum_iff`, and `maskRel_mul_cMask_iff`:
   characterizations of bitwise inclusion `MaskRel` against power-of-two masks and geometric
   block masks in base `2^b`.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Base-4 Injective String Encoding -/

section Base4Encoding

private def boolDigit (b : Bool) : ℕ :=
  if b then 2 else 1

/-- Base-4 encoding of a bitstring with digits `1` (`false`) and `2` (`true`). -/
def encBits (w : List Bool) : ℕ :=
  w.foldl (fun acc b => 4 * acc + boolDigit b) 0

private theorem encBits_foldl_shift (w : List Bool) (init : ℕ) :
    w.foldl (fun acc b => 4 * acc + boolDigit b) init =
      init * 4 ^ w.length + encBits w := by
  induction w generalizing init with
  | nil => simp [encBits]
  | cons b w ih =>
    have h1 := ih (4 * init + boolDigit b)
    have h2 := ih (boolDigit b)
    change w.foldl (fun acc c => 4 * acc + boolDigit c) (4 * init + boolDigit b) =
      init * 4 ^ (w.length + 1) +
        w.foldl (fun acc c => 4 * acc + boolDigit c) (4 * 0 + boolDigit b)
    rw [mul_zero, zero_add, h1, h2, pow_succ']
    ring

theorem encBits_nil : encBits [] = 0 := by rfl

theorem encBits_append (u v : List Bool) :
    encBits (u ++ v) = encBits u * 4 ^ v.length + encBits v := by
  unfold encBits
  rw [List.foldl_append, encBits_foldl_shift]
  rfl

private theorem encBits_concat (u : List Bool) (b : Bool) :
    encBits (u ++ [b]) = 4 * encBits u + boolDigit b := by
  simp [encBits, List.foldl_append]

theorem encBits_lt (w : List Bool) : encBits w < 4 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [encBits]
  | append_singleton u b ih =>
    rw [encBits_concat, List.length_append, List.length_singleton, pow_succ']
    have hd : boolDigit b ≤ 2 := by cases b <;> simp [boolDigit]
    omega

private theorem encBits_eq_zero_iff (w : List Bool) : encBits w = 0 ↔ w = [] := by
  cases w using List.reverseRecOn with
  | nil => simp [encBits]
  | append_singleton u b =>
    rw [encBits_concat]
    have hd : 1 ≤ boolDigit b := by cases b <;> simp [boolDigit]
    constructor
    · intro h; omega
    · intro h; simp at h

theorem encBits_injective : Function.Injective encBits := by
  intro w₁
  induction w₁ using List.reverseRecOn with
  | nil =>
    intro w₂ h
    exact ((encBits_eq_zero_iff w₂).mp h.symm).symm
  | append_singleton u₁ b₁ ih =>
    intro w₂ h
    cases w₂ using List.reverseRecOn with
    | nil =>
      exact absurd ((encBits_eq_zero_iff _).mp h) (by simp)
    | append_singleton u₂ b₂ =>
      rw [encBits_concat, encBits_concat] at h
      have h1 : boolDigit b₁ = 1 ∨ boolDigit b₁ = 2 := by cases b₁ <;> simp [boolDigit]
      have h2 : boolDigit b₂ = 1 ∨ boolDigit b₂ = 2 := by cases b₂ <;> simp [boolDigit]
      have hu : encBits u₁ = encBits u₂ := by omega
      have hb_val : boolDigit b₁ = boolDigit b₂ := by omega
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all [boolDigit]
      rw [ih hu, hb]

theorem primrec_encBits : Primrec encBits := by
  have hstep : Primrec₂ fun (_ : List Bool) (sb : ℕ × Bool) =>
      4 * sb.1 + (if sb.2 then 2 else 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.fst.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 2) (Primrec.const 1))
  exact (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep).of_eq fun w => by
    rfl

end Base4Encoding

/-! ## 2. Base-`B` Digit Uniqueness and Bitwise Block Masking -/

section BaseBAndMasks

/-- Geometric sum `∑_{t < T} B^t`. -/
def geomSum (B T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, B ^ t

theorem geomSum_eq (B T : ℕ) : geomSum B T = ∑ t ∈ Finset.range T, B ^ t := by rfl

theorem geomSum_mul {B : ℕ} (hB : 1 ≤ B) (T : ℕ) :
    geomSum B T * (B - 1) + 1 = B ^ T := by
  induction T with
  | zero => simp [geomSum]
  | succ T ih =>
    rw [geomSum, Finset.sum_range_succ, add_mul, ← geomSum]
    have h1 : B ^ T * (B - 1) + B ^ T = B ^ (T + 1) := by
      rw [pow_succ]
      cases B with
      | zero => omega
      | succ B' => simp only [Nat.add_sub_cancel]; ring
    omega

theorem eq_geomSum_of_mul {B : ℕ} (hB : 2 ≤ B) {Q T : ℕ}
    (h : Q * (B - 1) + 1 = B ^ T) : Q = geomSum B T := by
  have h1 := geomSum_mul (by omega : 1 ≤ B) T
  have h2 : Q * (B - 1) = geomSum B T * (B - 1) := by omega
  exact Nat.mul_right_cancel (by omega : 0 < B - 1) h2

theorem sum_digits_eq {B : ℕ} (hB : 2 ≤ B) :
    ∀ {T x : ℕ}, x < B ^ T →
      ∑ t ∈ Finset.range T, ((x / B ^ t) % B) * B ^ t = x := by
  intro T
  induction T with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ T ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    have hdiv_lt : x / B < B ^ T := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
      simpa [pow_succ] using hx
    have hshift : ∑ k ∈ Finset.range T, ((x / B ^ (k + 1)) % B) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range T, (((x / B) / B ^ k) % B) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih hdiv_lt, pow_zero, Nat.div_one, mul_one]
    exact Nat.div_add_mod x B

theorem digit_sum_range {B : ℕ} (hB : 2 ≤ B) :
    ∀ (T : ℕ) (d : ℕ → ℕ), (∀ t < T, d t < B) → ∀ t : ℕ,
      ((∑ k ∈ Finset.range T, d k * B ^ k) / B ^ t) % B = if t < T then d t else 0 := by
  intro T
  induction T with
  | zero => intro d _ t; simp
  | succ T ih =>
    intro d hd t
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have hpull : ∑ k ∈ Finset.range T, d (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range T, d (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
    rw [hpull]
    have hd0 : d 0 < B := hd 0 (Nat.succ_pos _)
    cases t with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.succ_pos, ↓reduceIte]
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    | succ t' =>
      have hdiv : (B * (∑ k ∈ Finset.range T, d (k + 1) * B ^ k) + d 0) / B ^ (t' + 1) =
          (∑ k ∈ Finset.range T, d (k + 1) * B ^ k) / B ^ t' := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, add_comm,
          Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt hd0, zero_add]
      rw [hdiv, ih (fun k => d (k + 1)) (fun k hk => hd (k + 1) (Nat.succ_lt_succ hk)) t']
      by_cases ht : t' < T
      · simp [ht]
      · have hnt : ¬ (t' + 1 < T + 1) := by omega
        simp [ht, hnt]

private theorem testBit_sum_base_two_pow {b T : ℕ} (hb : 1 ≤ b) (d : ℕ → ℕ)
    (hd : ∀ t < T, d t < 2 ^ b) (j : ℕ) :
    (∑ t ∈ Finset.range T, d t * (2 ^ b) ^ t).testBit j =
      if j / b < T then (d (j / b)).testBit (j % b) else false := by
  set B := 2 ^ b with hB_def
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa [hB_def] using this
  let S := ∑ t ∈ Finset.range T, d t * B ^ t
  set q := j / b
  set r := j % b
  have hj : j = b * q + r := (Nat.div_add_mod j b).symm
  have hr : r < b := Nat.mod_lt j (by omega)
  have hpow_split : 2 ^ j = B ^ q * 2 ^ r := by
    rw [hj, pow_add, pow_mul, hB_def]
  have hS_div : S / 2 ^ j = (S / B ^ q) / 2 ^ r := by
    rw [hpow_split, ← Nat.div_div_eq_div_mul]
  have hmod_step : ((S / B ^ q) / 2 ^ r) % 2 = (((S / B ^ q) % B) / 2 ^ r) % 2 := by
    set X := S / B ^ q
    have hX : X = X % B + B * (X / B) := (Nat.mod_add_div X B).symm
    have hBr : B = 2 ^ r * 2 ^ (b - r) := by
      rw [hB_def, ← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
    have hbr_pos : 1 ≤ b - r := by omega
    have h2dvd : 2 ∣ 2 ^ (b - r) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := h2dvd
    have hdiv : X / 2 ^ r = (X % B) / 2 ^ r + 2 * (m * (X / B)) := by
      conv_lhs => rw [hX]
      have hmul : B * (X / B) = 2 ^ r * (2 * (m * (X / B))) := by rw [hBr, hm]; ring
      rw [hmul, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) r)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  rw [Nat.testBit_eq_decide_div_mod_eq, hS_div, hmod_step, digit_sum_range hB2 T d hd q]
  by_cases hq : q < T
  · simp only [hq, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
  · simp [hq]

private theorem testBit_two_pow_sub_one' (c r : ℕ) :
    (2 ^ c - 1).testBit r = decide (r < c) := by
  by_cases hr : r < c
  · have hdiv : (2 ^ c - 1) / 2 ^ r = 2 ^ (c - r) - 1 := by
      have h1 : 2 ^ c = 2 ^ r * 2 ^ (c - r) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
      have h2 : 1 ≤ 2 ^ (c - r) := Nat.one_le_two_pow
      have h3 : 2 ^ c - 1 = (2 ^ r - 1) + 2 ^ r * (2 ^ (c - r) - 1) := by
        have h4 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        zify [Nat.one_le_two_pow (n := c), h2, h4]
        zify at h1
        linarith
      rw [h3, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) r),
        Nat.div_eq_of_lt (by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega), zero_add]
    have hodd : (2 ^ (c - r) - 1) % 2 = 1 := by
      have hge : 1 ≤ c - r := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
      rw [hk, pow_succ']
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, hodd]
    simp [hr]
  · have hlt : 2 ^ c - 1 < 2 ^ r := by
      have hle : 2 ^ c ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hr)
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      omega
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hr]

private theorem lt_two_pow_of_testBit_false {x n : ℕ} (h : ∀ j ≥ n, x.testBit j = false) :
    x < 2 ^ n := by
  by_contra hge
  push Not at hge
  have hpos : x ≠ 0 := by have := Nat.one_le_two_pow (n := n); omega
  let k := Nat.log 2 x
  have hk_ge : n ≤ k := Nat.le_log_of_pow_le (by norm_num) hge
  have hk_bit : x.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have h1 : 2 ^ k ≤ x := Nat.pow_log_le_self 2 hpos
    have h2 : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have hdiv1 : 1 ≤ x / 2 ^ k :=
      (Nat.le_div_iff_mul_le (pow_pos (by norm_num) k)).mpr (by simpa using h1)
    have hdiv2 : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) k)).mpr (by
      simpa [pow_succ'] using h2)
    omega
  rw [h k hk_ge] at hk_bit
  simp at hk_bit

theorem maskRel_two_pow_sub_one_iff (z c : ℕ) :
    MaskRel z (2 ^ c - 1) ↔ z < 2 ^ c := by
  rw [maskRel_iff]
  constructor
  · intro h
    apply lt_two_pow_of_testBit_false
    intro j hj
    cases hb : z.testBit j
    · rfl
    · have h1 := h j hb
      rw [testBit_two_pow_sub_one'] at h1
      simp only [decide_eq_true_eq] at h1
      omega
  · intro hlt j hj
    rw [testBit_two_pow_sub_one', decide_eq_true_eq]
    by_contra hge
    have hlt2 : z < 2 ^ j :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
    rw [Nat.testBit_lt_two_pow hlt2] at hj
    simp at hj

theorem maskRel_geomSum_iff {b T : ℕ} (hb : 1 ≤ b) (E : ℕ) :
    MaskRel E (geomSum (2 ^ b) T) ↔
      E < (2 ^ b) ^ T ∧ ∀ t < T, (E / (2 ^ b) ^ t) % (2 ^ b) ≤ 1 := by
  have hB2 : 2 ≤ 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa using this
  have hQ_eq : geomSum (2 ^ b) T = ∑ t ∈ Finset.range T, 1 * (2 ^ b) ^ t := by
    simp [geomSum]
  have hQ_bit : ∀ j, (geomSum (2 ^ b) T).testBit j =
      if j / b < T then (1 : ℕ).testBit (j % b) else false := fun j => by
    rw [hQ_eq]
    exact testBit_sum_base_two_pow hb (fun _ => 1) (fun _ _ => by omega) j
  rw [maskRel_iff]
  constructor
  · intro hmask
    have hlt : E < 2 ^ (b * T) := by
      apply lt_two_pow_of_testBit_false
      intro j hj
      cases hbj : E.testBit j
      · rfl
      · have h1 := hmask j hbj
        rw [hQ_bit] at h1
        have hq : T ≤ j / b :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hj)
        simp [not_lt.mpr hq] at h1
    rw [pow_mul] at hlt
    refine ⟨hlt, fun t ht => ?_⟩
    have hE_eq : ∑ k ∈ Finset.range T, ((E / (2 ^ b) ^ k) % (2 ^ b)) * (2 ^ b) ^ k = E :=
      sum_digits_eq hB2 hlt
    have hE_bit : ∀ r < b,
        ((E / (2 ^ b) ^ t) % (2 ^ b)).testBit r = E.testBit (b * t + r) := by
      intro r hr
      have h1 := testBit_sum_base_two_pow (T := T) hb (fun k => (E / (2 ^ b) ^ k) % (2 ^ b))
        (fun _ _ => Nat.mod_lt _ (by omega)) (b * t + r)
      rw [hE_eq] at h1
      have hdiv : (b * t + r) / b = t := by
        rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, add_zero]
      have hmod : (b * t + r) % b = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp only [hdiv, hmod, ht, ↓reduceIte] at h1
      exact h1.symm
    have hlt2 : (E / (2 ^ b) ^ t) % (2 ^ b) < 2 ^ 1 := by
      apply lt_two_pow_of_testBit_false
      intro r hr
      by_cases hrb : r < b
      · rw [hE_bit r hrb]
        cases hbr : E.testBit (b * t + r)
        · rfl
        · have h1 := hmask (b * t + r) hbr
          rw [hQ_bit] at h1
          have hdiv : (b * t + r) / b = t := by
            rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hrb, add_zero]
          have hmod : (b * t + r) % b = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrb]
          simp only [hdiv, hmod, ht, ↓reduceIte] at h1
          have h1lt : (1 : ℕ) < 2 ^ r := by
            have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
            omega
          rw [Nat.testBit_lt_two_pow h1lt] at h1
          simp at h1
      · have hltB : (E / (2 ^ b) ^ t) % (2 ^ b) < 2 ^ r :=
          lt_of_lt_of_le (Nat.mod_lt _ (by omega))
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hrb))
        exact Nat.testBit_lt_two_pow hltB
    omega
  · rintro ⟨hlt, hdig⟩ j hj
    have hE_eq : ∑ k ∈ Finset.range T, ((E / (2 ^ b) ^ k) % (2 ^ b)) * (2 ^ b) ^ k = E :=
      sum_digits_eq hB2 hlt
    have h1 := testBit_sum_base_two_pow (T := T) hb (fun k => (E / (2 ^ b) ^ k) % (2 ^ b))
      (fun _ _ => Nat.mod_lt _ (by omega)) j
    rw [hE_eq] at h1
    rw [h1] at hj
    rw [hQ_bit]
    by_cases hq : j / b < T
    · simp only [hq, ↓reduceIte] at hj ⊢
      have hd := hdig (j / b) hq
      have hval : (E / (2 ^ b) ^ (j / b)) % (2 ^ b) = 1 := by
        have hne0 : (E / (2 ^ b) ^ (j / b)) % (2 ^ b) ≠ 0 := by
          intro h0; rw [h0] at hj; simp at hj
        omega
      rwa [hval] at hj
    · simp [hq] at hj

theorem maskRel_mul_cMask_iff {b c T : ℕ} (hcb : c < b) {E : ℕ}
    (hE : MaskRel E (geomSum (2 ^ b) T)) (X : ℕ) :
    MaskRel X (E * (2 ^ c - 1)) ↔
      X < (2 ^ b) ^ T ∧
      ∀ t < T, ((X / (2 ^ b) ^ t) % (2 ^ b) < 2 ^ c) ∧
        ((E / (2 ^ b) ^ t) % (2 ^ b) = 0 → (X / (2 ^ b) ^ t) % (2 ^ b) = 0) := by
  have hb : 1 ≤ b := by omega
  have hB2 : 2 ≤ 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    simpa using this
  obtain ⟨hElt, hEdig⟩ := (maskRel_geomSum_iff hb E).mp hE
  have hEc_eq : E * (2 ^ c - 1) =
      ∑ t ∈ Finset.range T, (((E / (2 ^ b) ^ t) % (2 ^ b)) * (2 ^ c - 1)) * (2 ^ b) ^ t := by
    conv_lhs => rw [← sum_digits_eq hB2 hElt]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hEc_dig_lt : ∀ t < T, ((E / (2 ^ b) ^ t) % (2 ^ b)) * (2 ^ c - 1) < 2 ^ b := by
    intro t ht
    have h1 := hEdig t ht
    have h2 : 2 ^ c < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hcb
    have h3 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0 <;> simp [h0]
    omega
  have hEc_bit : ∀ j, (E * (2 ^ c - 1)).testBit j =
      if j / b < T then (((E / (2 ^ b) ^ (j / b)) % (2 ^ b)) * (2 ^ c - 1)).testBit (j % b)
      else false := fun j => by
    rw [hEc_eq]
    exact testBit_sum_base_two_pow hb _ hEc_dig_lt j
  rw [maskRel_iff]
  constructor
  · intro hmask
    have hXlt : X < 2 ^ (b * T) := by
      apply lt_two_pow_of_testBit_false
      intro j hj
      cases hbj : X.testBit j
      · rfl
      · have h1 := hmask j hbj
        rw [hEc_bit] at h1
        have hq : T ≤ j / b :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hj)
        simp [not_lt.mpr hq] at h1
    rw [pow_mul] at hXlt
    refine ⟨hXlt, fun t ht => ?_⟩
    have hX_eq := sum_digits_eq hB2 hXlt
    have hX_bit : ∀ r < b,
        ((X / (2 ^ b) ^ t) % (2 ^ b)).testBit r = X.testBit (b * t + r) := by
      intro r hr
      have h1 := testBit_sum_base_two_pow (T := T) hb (fun k => (X / (2 ^ b) ^ k) % (2 ^ b))
        (fun _ _ => Nat.mod_lt _ (by omega)) (b * t + r)
      rw [hX_eq] at h1
      have hdiv : (b * t + r) / b = t := by
        rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, add_zero]
      have hmod : (b * t + r) % b = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp only [hdiv, hmod, ht, ↓reduceIte] at h1
      exact h1.symm
    have hmask_dig : MaskRel ((X / (2 ^ b) ^ t) % (2 ^ b))
        (((E / (2 ^ b) ^ t) % (2 ^ b)) * (2 ^ c - 1)) := by
      rw [maskRel_iff]
      intro r hr
      by_cases hrb : r < b
      · rw [hX_bit r hrb] at hr
        have h1 := hmask (b * t + r) hr
        rw [hEc_bit] at h1
        have hdiv : (b * t + r) / b = t := by
          rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hrb, add_zero]
        have hmod : (b * t + r) % b = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrb]
        simp only [hdiv, hmod, ht, ↓reduceIte] at h1
        exact h1
      · have hltB : (X / (2 ^ b) ^ t) % (2 ^ b) < 2 ^ r :=
          lt_of_lt_of_le (Nat.mod_lt _ (by omega))
            (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hrb))
        rw [Nat.testBit_lt_two_pow hltB] at hr
        simp at hr
    have hEd := hEdig t ht
    constructor
    · have hrc : MaskRel ((X / (2 ^ b) ^ t) % (2 ^ b)) (2 ^ c - 1) := by
        rw [maskRel_iff] at hmask_dig ⊢
        intro r hr
        have h1 := hmask_dig r hr
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hEd with h0 | h1e
        · rw [h0, zero_mul] at h1; simp at h1
        · rwa [h1e, one_mul] at h1
      exact (maskRel_two_pow_sub_one_iff _ c).mp hrc
    · intro h0
      rw [h0, zero_mul, maskRel_iff] at hmask_dig
      have hlt1 : (X / (2 ^ b) ^ t) % (2 ^ b) < 2 ^ 0 := by
        apply lt_two_pow_of_testBit_false
        intro r _
        cases hbr : ((X / (2 ^ b) ^ t) % (2 ^ b)).testBit r
        · rfl
        · have h1 := hmask_dig r hbr; simp at h1
      omega
  · rintro ⟨hXlt, hXdig⟩ j hj
    have hX_eq := sum_digits_eq hB2 hXlt
    have h1 := testBit_sum_base_two_pow (T := T) hb (fun k => (X / (2 ^ b) ^ k) % (2 ^ b))
      (fun _ _ => Nat.mod_lt _ (by omega)) j
    rw [hX_eq] at h1
    rw [h1] at hj
    rw [hEc_bit]
    by_cases hq : j / b < T
    · simp only [hq, ↓reduceIte] at hj ⊢
      obtain ⟨hltc, hzero⟩ := hXdig (j / b) hq
      have hEd := hEdig (j / b) hq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hEd with h0 | h1e
      · rw [hzero h0] at hj; simp at hj
      · rw [h1e, one_mul]
        exact (maskRel_iff _ _).mp ((maskRel_two_pow_sub_one_iff _ c).mpr hltc) (j % b) hj
    · simp [hq] at hj

end BaseBAndMasks

end Papers.arxiv_2301_03708
