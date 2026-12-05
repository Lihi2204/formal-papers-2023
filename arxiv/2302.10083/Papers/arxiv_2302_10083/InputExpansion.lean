module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10083.BitSlice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-to-Ternary Input Packing and `O(h)`-Step Block Expansion

Provides the bit-level input encoding and `O(h)`-step shift-and-mask expansion needed to load a
densely packed `2^n`-bit truth table into the two-layer base-3 working state in
`O(2^(n - h) * n) ≤ O(3^n * n / ω)` Word-RAM operations (used in Theorem 2, `main.tex:830-832`).

## Main definitions

* `bitStringToNat`, `natToBitString`: standard little-endian bijection between `Cslib.BitString k`
  and `{0, ..., 2^k - 1}`.
* `binToTern`: base-2 to base-3 index conversion `∑_{i < k, bit_i(x) = 1} 3^i`.
* `expandPoly`, `expandBlockStep`, `expandBlockAux`, `expandBlock`: `O(h)`-step shift-and-mask
  expansion mapping a `2^h`-bit binary slice to its `3^h`-bit base-3 block.
* `concatBottomTop`, `rotBlock`: coordinate-aligned two-layer splitting where `ρ(b || a) =
  3^h * ρ(a) + ρ(b)`, matching the dense little-endian truth-table layout.
* `encodeTruthTable`, `truthTableSlice`: `ω`-bit packed truth-table input encoding (`⌈2^n / ω⌉`
  data words prefixed by `n`).

## Main results

* `testBit_expandBlock`, `expandBlock_lt`: exact bit semantics and `< 2^(3^h)` word-fit of
  `expandBlock` (plus intermediate bounds `expandPoly_lt`, `expandMask_lt`).
* `expandBlock_truthTableSlice_eq`: expanding slice `a` of `encodeTruthTable w n f` produces the
  exact initial two-layer block at base-3 index `binToTern (n - h) a`.
* `bitsliceDenseQMC_rot_correct`: running the bit-sliced passes on the rotated input computes
  `(output[ρ(s) / 3^h]).testBit (ρ(s) % 3^h) = decide (IsPrimeImplicant f s)` for every `s ∈ Σ^n`.
-/

public section

namespace Papers.arxiv_2302_10083

/-! ### Little-endian binary encoding and `binToTern` -/

/-- Standard little-endian integer encoding of a bit string `x : Cslib.BitString k`. -/
@[expose]
def bitStringToNat {k : ℕ} (x : Cslib.BitString k) : ℕ :=
  ∑ i : Fin k, if x i then 2 ^ i.val else 0

/-- Decode an unsigned integer into a bit string `Cslib.BitString k` via its lowest `k` bits. -/
@[expose]
def natToBitString (k x : ℕ) : Cslib.BitString k :=
  fun i ↦ x.testBit i.val

/-- `bitStringToNat x < 2^k` for every `x : Cslib.BitString k`. -/
theorem bitStringToNat_lt {k : ℕ} (x : Cslib.BitString k) : bitStringToNat x < 2 ^ k := by
  have hsum : bitStringToNat x = ∑ j ∈ (Finset.range k).filter (fun j ↦
      if h : j < k then x ⟨j, h⟩ else false), 2 ^ j := by
    unfold bitStringToNat
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [i.isLt, hi]
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hj.1] using hj.2
    · intro _ _
      rfl
  rw [hsum]
  exact sum_pow_two_lt _ fun _j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1

/-- Bit `j` of `bitStringToNat x` equals `x j` for `j < k` and `false` otherwise. -/
theorem testBit_bitStringToNat {k : ℕ} (x : Cslib.BitString k) (j : ℕ) :
    (bitStringToNat x).testBit j = if h : j < k then x ⟨j, h⟩ else false := by
  have hsum : bitStringToNat x = ∑ i ∈ (Finset.range k).filter (fun i ↦
      if h : i < k then x ⟨i, h⟩ else false), 2 ^ i := by
    unfold bitStringToNat
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [i.isLt, hi]
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hi.1] using hi.2
    · intro _ _
      rfl
  rw [hsum, testBit_sum_pow_two]
  by_cases hj : j < k
  · simp [hj]
  · simp [hj]

/-- `natToBitString k (bitStringToNat x) = x`. -/
theorem natToBitString_bitStringToNat {k : ℕ} (x : Cslib.BitString k) :
    natToBitString k (bitStringToNat x) = x := by
  funext i
  simp [natToBitString, testBit_bitStringToNat, i.isLt]

/-- `bitStringToNat (natToBitString k x) = x` whenever `x < 2^k`. -/
theorem bitStringToNat_natToBitString {k x : ℕ} (hx : x < 2 ^ k) :
    bitStringToNat (natToBitString k x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitStringToNat]
  by_cases hj : j < k
  · simp [hj, natToBitString]
  · simp only [hj, ↓reduceDIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Convert a `k`-bit unsigned integer `x` from base 2 to base 3:
`binToTern k x = ∑_{i < k, bit_i(x) = 1} 3^i`. -/
@[expose]
def binToTern (k x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if x.testBit i then 3 ^ i else 0

/-- `binToTern k x` equals `rhoVal` of the zero-wildcard minterm `Minterm.ofBitString`. -/
theorem binToTern_eq_rhoVal (k x : ℕ) :
    binToTern k x = rhoVal (Minterm.ofBitString (natToBitString k x)) := by
  rw [rhoVal_ofBitString]
  unfold binToTern natToBitString
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if x.testBit i then 3 ^ i else 0)]

/-- `binToTern k x < 3^k`. -/
theorem binToTern_lt (k x : ℕ) : binToTern k x < 3 ^ k := by
  rw [binToTern_eq_rhoVal]
  exact rhoVal_lt _

/-- Recurrence for `binToTern` at `k = 0`. -/
@[simp]
theorem binToTern_zero (x : ℕ) : binToTern 0 x = 0 := by
  simp [binToTern]

/-- Recurrence for `binToTern` advancing one bit (matching the Word-RAM conversion loop). -/
theorem binToTern_succ (k x : ℕ) :
    binToTern (k + 1) x = binToTern k x + if x.testBit k then 3 ^ k else 0 := by
  simp [binToTern, Finset.sum_range_succ]

/-- Alternative bit-shift recurrence `binToTern (k + 1) x = (x % 2) + 3 * binToTern k (x / 2)`. -/
theorem binToTern_succ_div (k x : ℕ) :
    binToTern (k + 1) x = (x % 2) + 3 * binToTern k (x / 2) := by
  unfold binToTern
  rw [Finset.sum_range_succ']
  have h0 : (if x.testBit 0 then (3 : ℕ) ^ 0 else 0) = x % 2 := by
    rw [Nat.testBit_zero]
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [h0, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbit : x.testBit (i + 1) = (x / 2).testBit i := by
    rw [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.add_comm 1 i]
  rw [hbit, pow_succ']
  split_ifs <;> simp

/-! ### `O(h)`-step binary-to-ternary block expansion -/

/-- Bit-mask polynomial `P(h, k) = ∏_{r=k}^{h-1} (1 + 2^{3^r})` marking all base-3 subsets of
coordinates `k, ..., h - 1`. -/
@[expose]
def expandPoly (h : ℕ) : ℕ → ℕ
  | k =>
      if k < h then
        let p := expandPoly h (k + 1)
        p + (p <<< 3 ^ k)
      else 1
termination_by k => h - k

/-- Base case `k ≥ h` for `expandPoly`. -/
theorem expandPoly_of_ge {h k : ℕ} (hk : h ≤ k) : expandPoly h k = 1 := by
  rw [expandPoly]; simp [not_lt.mpr hk]

/-- Recurrence step `k < h` for `expandPoly`. -/
theorem expandPoly_step {h k : ℕ} (hk : k < h) :
    expandPoly h k = expandPoly h (k + 1) + (expandPoly h (k + 1) <<< 3 ^ k) := by
  conv_lhs => rw [expandPoly]
  simp [hk]

/-- Position of bit string `x : Cslib.BitString h` at stage `k` (`0 ≤ k ≤ h`) of `expandBlock`:
coordinates `< k` use base-2 weights `2^r`, while coordinates `≥ k` use base-3 weights `3^r`. -/
@[expose]
def mixedPos {h : ℕ} (k : ℕ) (x : Cslib.BitString h) : ℕ :=
  ∑ i : Fin h, if i.val < k then (if x i then 2 ^ i.val else 0)
    else (if x i then 3 ^ i.val else 0)

/-- At stage `k = 0`, `mixedPos 0 x` is the base-3 index `rhoVal (Minterm.ofBitString x)`. -/
theorem mixedPos_zero {h : ℕ} (x : Cslib.BitString h) :
    mixedPos 0 x = rhoVal (Minterm.ofBitString x) := by
  rw [rhoVal_ofBitString]
  unfold mixedPos
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.not_lt_zero, ↓reduceIte]

/-- At stage `k = h`, `mixedPos h x` is the base-2 index `bitStringToNat x`. -/
theorem mixedPos_full {h : ℕ} (x : Cslib.BitString h) :
    mixedPos h x = bitStringToNat x := by
  unfold mixedPos bitStringToNat
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

private theorem sum_pow_three_tail {h k : ℕ} (hk : k ≤ h) :
    2 * (∑ r ∈ Finset.Ico k h, 3 ^ r) + 3 ^ k = 3 ^ h := by
  induction h with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ h ih =>
    by_cases hkh : k ≤ h
    · have hins : Finset.Ico k (h + 1) = insert h (Finset.Ico k h) := by
        ext r
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : h ∉ Finset.Ico k h := by simp
      rw [hins, Finset.sum_insert hnot, mul_add, add_assoc, ih hkh, pow_succ']
      ring
    · have : k = h + 1 := by omega
      subst this; simp

private theorem mixedPos_split {h k : ℕ} (x : Cslib.BitString h) :
    mixedPos k x =
      (∑ i : Fin h, if i.val < k then (if x i then 2 ^ i.val else 0) else 0) +
      (∑ i : Fin h, if i.val < k then 0 else (if x i then 3 ^ i.val else 0)) := by
  unfold mixedPos
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private theorem mixedPos_low_lt {h k : ℕ} (hk : k ≤ h) (x : Cslib.BitString h) :
    (∑ i : Fin h, if i.val < k then (if x i then 2 ^ i.val else 0) else 0) < 2 ^ k := by
  have heq : (∑ i : Fin h, if i.val < k then (if x i then 2 ^ i.val else 0) else 0) =
      bitStringToNat (fun j : Fin k ↦ x ⟨j.val, by omega⟩) := by
    unfold bitStringToNat
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin h) hi ↦ ⟨i.val, by
        simpa [Finset.mem_filter] using hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
    · intro _ _
      rfl
  rw [heq]
  exact bitStringToNat_lt _

/-- `mixedPos k x < 3^h` for every `k ≤ h` and `x : Cslib.BitString h`. -/
theorem mixedPos_lt {h k : ℕ} (hk : k ≤ h) (x : Cslib.BitString h) :
    mixedPos k x < 3 ^ h := by
  have hlow : (∑ i : Fin h, if i.val < k then (if x i then 2 ^ i.val else 0) else 0) < 2 ^ k :=
    mixedPos_low_lt hk x
  have hhi : (∑ i : Fin h, if i.val < k then 0 else (if x i then 3 ^ i.val else 0)) ≤
      ∑ r ∈ Finset.Ico k h, 3 ^ r := by
    have heq : (∑ i : Fin h, if i.val < k then 0 else (if x i then 3 ^ i.val else 0)) =
        ∑ r ∈ Finset.range h, if r < k then 0 else
          (if hlt : r < h then (if x ⟨r, hlt⟩ then 3 ^ r else 0) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [heq]
    have hsub : Finset.Ico k h ⊆ Finset.range h := fun r hr ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_le_sum fun r hr ↦ ?_
      have hge : ¬(r < k) := not_lt.mpr (Finset.mem_Ico.mp hr).1
      simp only [hge, ↓reduceIte]
      split_ifs <;> simp
    · intro r hr hrnot
      simp only [Finset.mem_range] at hr
      simp only [Finset.mem_Ico, not_and, not_lt] at hrnot
      have hlt : r < k := by
        by_contra hge
        exact not_lt.mpr (hrnot (not_lt.mp hge)) hr
      simp [hlt]
  rw [mixedPos_split]
  have htail := sum_pow_three_tail hk
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  omega

/-- `mixedPos k` is injective on `Cslib.BitString h` for every `k ≤ h`. -/
theorem mixedPos_injective {h k : ℕ} (hk : k ≤ h) :
    Function.Injective (mixedPos (h := h) k) := by
  intro x y hxy
  have hsplit (z : Cslib.BitString h) :
      mixedPos k z = bitStringToNat (fun j : Fin k ↦ z ⟨j.val, by omega⟩) +
        3 ^ k * rhoVal (Minterm.ofBitString (fun j : Fin (h - k) ↦ z ⟨k + j.val, by omega⟩)) := by
    rw [mixedPos_split]
    congr 1
    · unfold bitStringToNat
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (i : Fin h) hi ↦ ⟨i.val, by
          simpa [Finset.mem_filter] using hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
      · intro _ _; rfl
    · rw [rhoVal_ofBitString]
      have hite : (∑ i : Fin h, if i.val < k then 0 else (if z i then 3 ^ i.val else 0)) =
          ∑ i : Fin h, if ¬(i.val < k) then (if z i then 3 ^ i.val else 0) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hlt : i.val < k <;> simp [hlt]
      rw [hite, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (i : Fin h) hi ↦ ⟨i.val - k, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; omega⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₁ hi₂
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨k + j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        dsimp only
        have hidx : (⟨k + (i.val - k), by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
        rw [hidx]
        cases z i with
        | false => simp
        | true =>
          simp only [↓reduceIte, ← pow_add]
          congr 1
          omega
  rw [hsplit x, hsplit y] at hxy
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have hlow_x : bitStringToNat (fun j : Fin k ↦ x ⟨j.val, by omega⟩) < 3 ^ k :=
    lt_of_lt_of_le (bitStringToNat_lt _) h23
  have hlow_y : bitStringToNat (fun j : Fin k ↦ y ⟨j.val, by omega⟩) < 3 ^ k :=
    lt_of_lt_of_le (bitStringToNat_lt _) h23
  have hlow_eq : bitStringToNat (fun j : Fin k ↦ x ⟨j.val, by omega⟩) =
      bitStringToNat (fun j : Fin k ↦ y ⟨j.val, by omega⟩) := by
    have hmod := congrArg (· % 3 ^ k) hxy
    rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_x,
      add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_y] at hmod
    exact hmod
  have hhi_eq : rhoVal (Minterm.ofBitString (fun j : Fin (h - k) ↦ x ⟨k + j.val, by omega⟩)) =
      rhoVal (Minterm.ofBitString (fun j : Fin (h - k) ↦ y ⟨k + j.val, by omega⟩)) := by
    have hdiv := congrArg (· / 3 ^ k) hxy
    rw [add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlow_x, add_zero,
      add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlow_y, add_zero] at hdiv
    exact hdiv
  funext i
  by_cases hi : i.val < k
  · have hb := congrArg (fun n ↦ n.testBit i.val) hlow_eq
    simpa [testBit_bitStringToNat, hi] using hb
  · have hrho_eq : rho (h - k) (Minterm.ofBitString (fun j : Fin (h - k) ↦ x ⟨k +
    j.val, by omega⟩)) =
        rho (h - k) (Minterm.ofBitString (fun j : Fin (h - k) ↦ y ⟨k + j.val, by omega⟩)) :=
      Fin.ext hhi_eq
    have hm_eq := congrFun ((rho (h - k)).injective hrho_eq) ⟨i.val - k, by omega⟩
    have hidx : (⟨k + (i.val - k), by omega⟩ : Fin h) = i := Fin.ext (by dsimp only; omega)
    simp only [Minterm.ofBitString_apply, hidx] at hm_eq
    exact Symbol.ofBool_injective hm_eq

/-- Bit `j` of `expandPoly h k` (`k ≤ h`) is `1` iff `j` is a base-3 sum of a subset of
`{k, ..., h - 1}`. -/
theorem testBit_expandPoly {h k : ℕ} (hk : k ≤ h) (j : ℕ) :
    (expandPoly h k).testBit j =
      decide (∃ x : Cslib.BitString h,
        (∀ i : Fin h, i.val < k → x i = false) ∧
        (∑ i : Fin h, if x i then 3 ^ i.val else 0) = j) := by
  induction d : h - k generalizing k j with
  | zero =>
    have hkh : k = h := by omega
    subst hkh
    rw [expandPoly]
    simp only [lt_irrefl, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
    constructor
    · intro hj
      subst hj
      exact ⟨fun _ ↦ false, fun _ _ ↦ rfl, by simp⟩
    · rintro ⟨x, hall, hsum⟩
      rw [← hsum]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i i.isLt]
  | succ d ih =>
    have hlt : k < h := by omega
    rw [expandPoly]
    simp only [hlt, ↓reduceIte]
    have hbound : ∀ m, (expandPoly h (k + 1)).testBit m = true → 3 ^ (k + 1) ∣ m := by
      intro m hm
      rw [ih (k := k + 1) (j := m) (by omega) (by omega), decide_eq_true_eq] at hm
      obtain ⟨x, hall, rfl⟩ := hm
      refine Finset.dvd_sum fun i _ ↦ ?_
      by_cases hxi : x i
      · simp only [hxi, ↓reduceIte]
        have hge : k + 1 ≤ i.val := by
          by_contra hlt'
          have := hall i (by omega)
          simp [hxi] at this
        exact Nat.pow_dvd_pow 3 hge
      · simp [hxi]
    have hdisj : ∀ m, ((expandPoly h (k + 1)).testBit m &&
        ((expandPoly h (k + 1)) <<< 3 ^ k).testBit m) = false := by
      intro m
      rw [Nat.testBit_shiftLeft]
      cases h1 : (expandPoly h (k + 1)).testBit m with
      | false => rfl
      | true =>
        by_cases hge : 3 ^ k ≤ m
        · simp only [Bool.true_and, decide_eq_true hge]
          cases h2 : (expandPoly h (k + 1)).testBit (m - 3 ^ k) with
          | false => rfl
          | true =>
            exfalso
            have hd1 := hbound m h1
            have hd2 := hbound (m - 3 ^ k) h2
            have hd_sub : 3 ^ (k + 1) ∣ 3 ^ k := by
              have hEq : 3 ^ k = m - (m - 3 ^ k) := by omega
              rw [hEq]
              exact Nat.dvd_sub hd1 hd2
            have hle := Nat.le_of_dvd (by positivity) hd_sub
            have hlt3 : 3 ^ k < 3 ^ (k + 1) :=
              Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
            omega
        · simp [hge]
    have hor : expandPoly h (k + 1) + (expandPoly h (k + 1) <<< 3 ^ k) =
        expandPoly h (k + 1) ||| (expandPoly h (k + 1) <<< 3 ^ k) :=
      add_eq_or_of_and_eq_zero (Nat.eq_of_testBit_eq fun m ↦ by
        simp only [Nat.testBit_and, Nat.zero_testBit]
        exact hdisj m)
    rw [hor, Nat.testBit_or, Nat.testBit_shiftLeft,
      ih (k := k + 1) (j := j) (by omega) (by omega),
      ih (k := k + 1) (j := j - 3 ^ k) (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨x, hall, rfl⟩ | ⟨hge, x, hall, hsum⟩)
      · exact ⟨x, fun i hi ↦ hall i (by omega), rfl⟩
      · let x' : Cslib.BitString h := Function.update x ⟨k, hlt⟩ true
        refine ⟨x', ?_, ?_⟩
        · intro i hi
          have hne : i ≠ ⟨k, hlt⟩ := fun heq ↦ by
            have hv := congrArg Fin.val heq
            dsimp only at hv
            omega
          simp only [x', Function.update_of_ne hne]
          exact hall i (by omega)
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin h))]
          have hx0 : x ⟨k, hlt⟩ = false := hall ⟨k, hlt⟩ (Nat.lt_succ_self k)
          have hsum_er : (∑ i ∈ Finset.univ.erase (⟨k, hlt⟩ : Fin h),
              if x' i then 3 ^ i.val else 0) =
              ∑ i : Fin h, if x i then 3 ^ i.val else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin h)), hx0]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [x', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hsum_er, hsum]
          simp only [x', Function.update_self, ↓reduceIte]
          omega
    · rintro ⟨x, hall, rfl⟩
      cases hxk : x ⟨k, hlt⟩ with
      | false =>
        left
        refine ⟨x, fun i hi ↦ ?_, rfl⟩
        by_cases hik : i.val = k
        · have : i = ⟨k, hlt⟩ := Fin.ext hik
          rw [this, hxk]
        · exact hall i (by omega)
      | true =>
        right
        have hmem : (⟨k, hlt⟩ : Fin h) ∈ Finset.univ := Finset.mem_univ _
        have hsplit := (Finset.add_sum_erase (s := Finset.univ)
          (f := fun i : Fin h ↦ if x i then 3 ^ i.val else 0) hmem).symm
        simp only [hxk, ↓reduceIte] at hsplit
        refine ⟨by omega, Function.update x ⟨k, hlt⟩ false, ?_, ?_⟩
        · intro i hi
          by_cases hik : i.val = k
          · have : i = ⟨k, hlt⟩ := Fin.ext hik
            rw [this, Function.update_self]
          · have hne : i ≠ ⟨k, hlt⟩ := fun heq ↦ hik (congrArg Fin.val heq)
            rw [Function.update_of_ne hne]
            exact hall i (by omega)
        · rw [← Finset.add_sum_erase _ _ hmem]
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, zero_add]
          have her : (∑ i ∈ Finset.univ.erase (⟨k, hlt⟩ : Fin h),
              if Function.update x ⟨k, hlt⟩ false i then 3 ^ i.val else 0) =
              ∑ i ∈ Finset.univ.erase (⟨k, hlt⟩ : Fin h), if x i then 3 ^ i.val else 0 :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [her, hsplit]
          omega

/-- `expandPoly h k < 2^(3^h)` for all `k ≤ h`. -/
theorem expandPoly_lt {h k : ℕ} (hk : k ≤ h) : expandPoly h k < 2 ^ (3 ^ h) := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  rw [testBit_expandPoly hk j, decide_eq_false_iff_not]
  rintro ⟨x, hall, rfl⟩
  have hmx : mixedPos k x = ∑ i : Fin h, if x i then 3 ^ i.val else 0 := by
    unfold mixedPos
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < k
    · simp [hi, hall i hi]
    · simp [hi]
  have hlt := mixedPos_lt hk x
  omega

/-- One step of `expandBlock` at coordinate `r` (`0 ≤ r < h`): shifts every bit with `x_r = 1`
left by `3^r - 2^r` using the bitmask `expandPoly h (r + 1) * ((2^(2^r) - 1) * 2^(2^r))`. -/
@[expose]
def expandBlockStep (h r v : ℕ) : ℕ :=
  let twoPow := 2 ^ r
  let threePow := 3 ^ r
  let nu := expandPoly h (r + 1) * (((1 <<< twoPow) - 1) <<< twoPow)
  let masked := v &&& nu
  (v ^^^ masked) ||| (masked <<< (threePow - twoPow))

/-- At `r = 0`, `3^0 - 2^0 = 0` so `expandBlockStep h 0 v = v` is a no-op. -/
theorem expandBlockStep_zero (h v : ℕ) : expandBlockStep h 0 v = v := by
  unfold expandBlockStep
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [pow_zero, Nat.sub_self, Nat.shiftLeft_zero, Nat.testBit_or, testBit_xor_and,
    Nat.testBit_and]
  cases v.testBit j <;> cases (expandPoly h 1 * ((1 <<< 1 - 1) <<< 1)).testBit j <;> rfl

/-- Iterative loop for `expandBlock`: executes `expandBlockStep` for `r = k - 1` down to `0`. -/
@[expose]
def expandBlockAux (h : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => expandBlockAux h k (expandBlockStep h k v)

@[simp]
theorem expandBlockAux_zero (h v : ℕ) : expandBlockAux h 0 v = v := rfl

theorem expandBlockAux_succ (h k v : ℕ) :
    expandBlockAux h (k + 1) v = expandBlockAux h k (expandBlockStep h k v) := rfl

/-- Full `O(h)`-step binary-to-ternary block expansion converting a `2^h`-bit binary truth-table
slice `v` into its `3^h`-bit base-3 block. -/
@[expose]
def expandBlock (h v : ℕ) : ℕ :=
  expandBlockAux h h v

/-- Bit characterization of a sum of `D`-aligned shifted copies of an integer `m < 2^D`. -/
private theorem testBit_sum_mul_aligned {D m : ℕ} (hD : 0 < D) (hm : m < 2 ^ D)
    (T : Finset ℕ) (hT : ∀ a ∈ T, D ∣ a) (j : ℕ) :
    (∑ a ∈ T, 2 ^ a * m).testBit j = (decide (j - j % D ∈ T) && m.testBit (j % D)) := by
  induction T using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    have haD : D ∣ a := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ b ∈ T, D ∣ b := fun b hb ↦ hT b (Finset.mem_insert_of_mem hb)
    have hsingle (k : ℕ) :
        (2 ^ a * m).testBit k = (decide (k - k % D = a) && m.testBit (k % D)) := by
      rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases hak : a ≤ k
      · simp only [decide_eq_true hak, Bool.true_and]
        by_cases hlt : k - a < D
        · obtain ⟨q, rfl⟩ := haD
          have hmod : k % D = k - D * q := by
            have hk_eq : D * q + (k - D * q) = k := by omega
            conv_lhs => rw [← hk_eq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          have hsub : k - k % D = D * q := by omega
          rw [hsub, hmod]
          simp
        · have hge : D ≤ k - a := not_lt.mp hlt
          have hzero : m.testBit (k - a) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge))
          have hne : k - k % D ≠ a := by
            intro heq
            have hmod_lt : k % D < D := Nat.mod_lt k hD
            omega
          simp [hzero, hne]
      · simp only [decide_eq_false hak, Bool.false_and]
        have hne : k - k % D ≠ a := by omega
        simp [hne]
    have hdisj : ∀ k, ((2 ^ a * m).testBit k && (∑ b ∈ T, 2 ^ b * m).testBit k) = false := by
      intro k
      rw [hsingle k, ih hT' k]
      by_cases hka : k - k % D = a
      · rw [hka]; simp [ha]
      · simp [hka]
    have hor : 2 ^ a * m + ∑ b ∈ T, 2 ^ b * m = (2 ^ a * m) ||| (∑ b ∈ T, 2 ^ b * m) :=
      add_eq_or_of_and_eq_zero (Nat.eq_of_testBit_eq fun k ↦ by
        simp only [Nat.testBit_and, Nat.zero_testBit]
        exact hdisj k)
    rw [hor, Nat.testBit_or, hsingle j, ih hT' j]
    by_cases hja : j - j % D = a
    · simp [hja]
    · simp [hja]

/-- Bit characterization of the step mask `expandPoly h (r + 1) * (((1 <<< 2^r) - 1) <<< 2^r)`. -/
theorem testBit_expandMask {h r : ℕ} (hr : r < h) (j : ℕ) :
    (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r)).testBit j =
      decide (∃ x : Cslib.BitString h, x ⟨r, hr⟩ = true ∧ mixedPos (r + 1) x = j) := by
  let P := expandPoly h (r + 1)
  let m := ((1 <<< 2 ^ r) - 1) <<< 2 ^ r
  let D := 3 ^ (r + 1)
  have hD : 0 < D := by positivity
  have hm_eq : m = ∑ c ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), 2 ^ c := by
    have h1 : 1 <<< 2 ^ r = 2 ^ (2 ^ r) := by simp [Nat.shiftLeft_eq]
    have hgeom : ∑ c ∈ Finset.range (2 ^ r), 2 ^ c = 2 ^ (2 ^ r) - 1 := by
      have hg := geom_pow_two_mul (d := 1) (m := 2 ^ r) (le_refl 1)
      simpa using hg
    have h2 : m = (∑ c ∈ Finset.range (2 ^ r), 2 ^ c) * 2 ^ (2 ^ r) := by
      simp [m, h1, hgeom, Nat.shiftLeft_eq]
    rw [h2, Finset.sum_mul]
    refine Finset.sum_bij (fun c _ ↦ c + 2 ^ r) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_range] at hc
      simp only [Finset.mem_Ico]
      rw [pow_succ']
      omega
    · intro c₁ _ c₂ _ heq; omega
    · intro c hc
      simp only [Finset.mem_Ico] at hc
      refine ⟨c - 2 ^ r, ?_, by omega⟩
      simp only [Finset.mem_range]
      rw [pow_succ'] at hc
      omega
    · intro c _
      rw [pow_add]
  have testBit_m (k : ℕ) : m.testBit k = decide (2 ^ r ≤ k ∧ k < 2 ^ (r + 1)) := by
    rw [hm_eq, testBit_sum_pow_two]
    simp [Finset.mem_Ico]
  have hm_lt : m < 2 ^ D := by
    refine Nat.lt_pow_two_of_testBit _ fun k hk ↦ ?_
    rw [testBit_m, decide_eq_false_iff_not]
    have h23 : 2 ^ (r + 1) ≤ D := Nat.pow_le_pow_left (by decide) (r + 1)
    omega
  have hP_bits : ∀ a, P.testBit a = true → D ∣ a := by
    intro a ha
    rw [testBit_expandPoly (by omega : r + 1 ≤ h) a, decide_eq_true_eq] at ha
    obtain ⟨x, hall, rfl⟩ := ha
    refine Finset.dvd_sum fun i _ ↦ ?_
    by_cases hxi : x i
    · simp only [hxi, ↓reduceIte]
      have hge : r + 1 ≤ i.val := by
        by_contra hlt'
        have := hall i (by omega)
        simp [hxi] at this
      exact Nat.pow_dvd_pow 3 hge
    · simp [hxi]
  let S := (Finset.range (3 ^ h)).filter (fun a ↦ P.testBit a = true)
  have hP_sum : P = ∑ a ∈ S, 2 ^ a := by
    apply Nat.eq_of_testBit_eq
    intro a
    rw [testBit_sum_pow_two]
    simp only [S, Finset.mem_filter, Finset.mem_range]
    cases hPa : P.testBit a with
    | false => simp
    | true =>
      symm
      rw [decide_eq_true_eq]
      refine ⟨?_, rfl⟩
      rw [testBit_expandPoly (by omega : r + 1 ≤ h) a, decide_eq_true_eq] at hPa
      obtain ⟨x, hall, rfl⟩ := hPa
      have hmx : mixedPos (r + 1) x = ∑ i : Fin h, if x i then 3 ^ i.val else 0 := by
        unfold mixedPos
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.val < r + 1
        · simp [hi, hall i hi]
        · simp [hi]
      rw [← hmx]
      exact mixedPos_lt (by omega) x
  have hmul : P * m = ∑ a ∈ S, 2 ^ a * m := by
    conv_lhs => rw [hP_sum]
    exact Finset.sum_mul S (fun a ↦ 2 ^ a) m
  rw [hmul, testBit_sum_mul_aligned hD hm_lt S (fun a ha ↦ hP_bits a (Finset.mem_filter.mp ha).2) j,
    testBit_m]
  apply Bool.eq_iff_iff.mpr
  simp only [S, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hP⟩, hge_low, hlt_low⟩
    rw [testBit_expandPoly (by omega : r + 1 ≤ h), decide_eq_true_eq] at hP
    obtain ⟨xHi, hallHi, hsumHi⟩ := hP
    let xLo : Cslib.BitString (r + 1) := natToBitString (r + 1) (j % D)
    let x : Cslib.BitString h := fun i ↦
      if hi : i.val < r + 1 then xLo ⟨i.val, hi⟩ else xHi i
    refine ⟨x, ?_, ?_⟩
    · simp only [x, Nat.lt_succ_self, ↓reduceDIte, xLo, natToBitString]
      have hdiv : (j % D) / 2 ^ r = 1 := by
        have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        have hpos : 0 < 2 ^ r := by positivity
        have hle1 : 1 ≤ (j % D) / 2 ^ r := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge_low)
        have hlt2 : (j % D) / 2 ^ r < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
    · rw [mixedPos_split]
      have hlow_part : (∑ i : Fin h, if i.val < r + 1 then (if x i then 2 ^ i.val else 0) else 0) =
          j % D := by
        have h2 : (∑ i : Fin h, if i.val < r + 1 then (if x i then 2 ^ i.val else 0) else 0) =
            bitStringToNat xLo := by
          unfold bitStringToNat
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (i : Fin h) hi ↦ ⟨i.val, by
              simpa [Finset.mem_filter] using hi⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro k _
            exact ⟨⟨k.val, by omega⟩, by simp [k.isLt], Fin.ext rfl⟩
          · intro i hi
            have hlt_i : i.val < r + 1 := (Finset.mem_filter.mp hi).2
            simp [x, hlt_i]
        rw [h2]
        exact bitStringToNat_natToBitString hlt_low
      have hhi_part : (∑ i : Fin h, if i.val < r + 1 then 0 else (if x i then 3 ^ i.val else 0)) =
          j - j % D := by
        rw [← hsumHi]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.val < r + 1
        · simp [hi, hallHi i hi]
        · simp [x, hi]
      rw [hlow_part, hhi_part]
      have hmod_le : j % D ≤ j := Nat.mod_le j D
      omega
  · rintro ⟨x, hxr, rfl⟩
    let low := ∑ i : Fin h, if i.val < r + 1 then (if x i then 2 ^ i.val else 0) else 0
    let hi := ∑ i : Fin h, if i.val < r + 1 then 0 else (if x i then 3 ^ i.val else 0)
    have hsplit : mixedPos (r + 1) x = low + hi := mixedPos_split x
    have hlow_lt : low < 2 ^ (r + 1) := mixedPos_low_lt (by omega) x
    have h23 : 2 ^ (r + 1) ≤ D := Nat.pow_le_pow_left (by decide) (r + 1)
    have hlow_ltD : low < D := lt_of_lt_of_le hlow_lt h23
    have hhi_dvd : D ∣ hi := by
      refine Finset.dvd_sum fun i _ ↦ ?_
      by_cases hi' : i.val < r + 1
      · simp [hi']
      · simp only [hi', ↓reduceIte]
        split_ifs
        · exact Nat.pow_dvd_pow 3 (by omega)
        · exact dvd_zero _
    obtain ⟨q, hq⟩ := hhi_dvd
    have hmod : mixedPos (r + 1) x % D = low := by
      rw [hsplit, hq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_ltD]
    have hsub : mixedPos (r + 1) x - mixedPos (r + 1) x % D = hi := by
      rw [hmod, hsplit]; omega
    have hlow_ge : 2 ^ r ≤ low := by
      have hmem : (⟨r, hr⟩ : Fin h) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin h ↦ if i.val < r + 1 then (if x i then 2 ^ i.val else 0) else 0)
        (fun _ _ ↦ Nat.zero_le _) hmem
      simpa [hxr] using hle
    refine ⟨⟨?_, ?_⟩, hmod ▸ hlow_ge, hmod ▸ hlow_lt⟩
    · have hlt := mixedPos_lt (by omega : r + 1 ≤ h) x
      omega
    · rw [hsub, testBit_expandPoly (by omega : r + 1 ≤ h), decide_eq_true_eq]
      refine ⟨fun i ↦ if i.val < r + 1 then false else x i, fun i hi' ↦ by simp [hi'], ?_⟩
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi' : i.val < r + 1
      · simp [hi']
      · simp [hi']

/-- The step mask `expandPoly h (r + 1) * (((1 <<< 2^r) - 1) <<< 2^r)` fits in `3^h` bits. -/
theorem expandMask_lt {h r : ℕ} (hr : r < h) :
    expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r) < 2 ^ (3 ^ h) := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  rw [testBit_expandMask hr j, decide_eq_false_iff_not]
  rintro ⟨x, _, rfl⟩
  have hlt := mixedPos_lt (by omega : r + 1 ≤ h) x
  omega

/-- Exact step invariant of `expandBlockStep`: transforms a stage-`(r + 1)` packed word into a
stage-`r` packed word. -/
theorem testBit_expandBlockStep {h r : ℕ} (hr : r < h) (g : Cslib.BitString h → Bool) (v : ℕ)
    (hv : ∀ j, v.testBit j = decide (∃ x : Cslib.BitString h, mixedPos (r + 1) x = j ∧ g x = true))
    (j : ℕ) :
    (expandBlockStep h r v).testBit j =
      decide (∃ x : Cslib.BitString h, mixedPos r x = j ∧ g x = true) := by
  unfold expandBlockStep
  rw [Nat.testBit_or, testBit_xor_and, Nat.testBit_shiftLeft, Nat.testBit_and,
    hv j, hv (j - (3 ^ r - 2 ^ r)), testBit_expandMask hr j,
    testBit_expandMask hr (j - (3 ^ r - 2 ^ r))]
  have hpos_rel (x : Cslib.BitString h) :
      mixedPos r x = mixedPos (r + 1) x + if x ⟨r, hr⟩ then 3 ^ r - 2 ^ r else 0 := by
    have h23 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
    have hmem : (⟨r, hr⟩ : Fin h) ∈ Finset.univ := Finset.mem_univ _
    unfold mixedPos
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have her : (∑ i ∈ Finset.univ.erase (⟨r, hr⟩ : Fin h),
          if i.val < r then (if x i then 2 ^ i.val else 0) else (if x i then 3 ^ i.val else 0)) =
        ∑ i ∈ Finset.univ.erase (⟨r, hr⟩ : Fin h),
          if i.val < r + 1 then (if x i then 2 ^ i.val else 0)
          else (if x i then 3 ^ i.val else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ r := fun heq ↦ Finset.ne_of_mem_erase hi (Fin.ext heq)
      have hiff : i.val < r ↔ i.val < r + 1 := by omega
      simp [hiff]
    rw [her]
    simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
    cases x ⟨r, hr⟩ <;> simp
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · rintro (⟨⟨x, hmx, hgx⟩, hnot⟩ | ⟨hge, ⟨x, hmx, hgx⟩, ⟨y, hyr, hmy⟩⟩)
    · have hxr : x ⟨r, hr⟩ = false := by
        cases h : x ⟨r, hr⟩
        · rfl
        · exact absurd hmx (hnot x h)
      refine ⟨x, ?_, hgx⟩
      rw [hpos_rel x, hxr]
      simpa using hmx
    · have hxy : x = y := mixedPos_injective (by omega : r + 1 ≤ h) (hmx.trans hmy.symm)
      subst hxy
      refine ⟨x, ?_, hgx⟩
      rw [hpos_rel x, hyr]
      simp only [↓reduceIte]
      omega
  · rintro ⟨x, hmx, hgx⟩
    cases hxr : x ⟨r, hr⟩ with
    | false =>
      left
      have hmx' : mixedPos (r + 1) x = j := by
        have hp := hpos_rel x
        rw [hxr] at hp
        simpa [hp] using hmx
      refine ⟨⟨x, hmx', hgx⟩, fun y hyr hmy ↦ ?_⟩
      have hxy : y = x := mixedPos_injective (by omega : r + 1 ≤ h) (hmy.trans hmx'.symm)
      subst hxy
      simp [hxr] at hyr
    | true =>
      right
      have hp := hpos_rel x
      rw [hxr] at hp
      simp only [↓reduceIte] at hp
      have hge : 3 ^ r - 2 ^ r ≤ j := by omega
      have hmx' : mixedPos (r + 1) x = j - (3 ^ r - 2 ^ r) := by omega
      exact ⟨hge, ⟨x, hmx', hgx⟩, ⟨x, hxr, hmx'⟩⟩

/-- Exact bit semantics of `expandBlockAux h k`. -/
theorem testBit_expandBlockAux {h k : ℕ} (hk : k ≤ h) (g : Cslib.BitString h → Bool) (v : ℕ)
    (hv : ∀ j, v.testBit j = decide (∃ x : Cslib.BitString h, mixedPos k x = j ∧ g x = true))
    (j : ℕ) :
    (expandBlockAux h k v).testBit j =
      decide (∃ x : Cslib.BitString h, rhoVal (Minterm.ofBitString x) = j ∧ g x = true) := by
  induction k generalizing v with
  | zero =>
    simp only [expandBlockAux, hv]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mixedPos_zero]
  | succ k ih =>
    simp only [expandBlockAux]
    exact ih (Nat.le_of_succ_le hk) (expandBlockStep h k v) (testBit_expandBlockStep hk g v hv)

/-- **Exact correctness of `expandBlock`**: for every `v < 2^(2^h)`, bit `j` of `expandBlock h v`
is `1` iff `j = ρ(Minterm.ofBitString x)` for a bit string `x : Cslib.BitString h` with
`v.testBit (bitStringToNat x) = true`. -/
theorem testBit_expandBlock {h v : ℕ} (hv : v < 2 ^ (2 ^ h)) (j : ℕ) :
    (expandBlock h v).testBit j =
      decide (∃ x : Cslib.BitString h,
        rhoVal (Minterm.ofBitString x) = j ∧ v.testBit (bitStringToNat x) = true) := by
  unfold expandBlock
  refine testBit_expandBlockAux (le_refl h) (fun x ↦ v.testBit (bitStringToNat x)) v ?_ j
  intro m
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, mixedPos_full]
  constructor
  · intro hm
    have hmlt : m < 2 ^ h := by
      by_contra hge
      have h0 := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (not_lt.mp hge)))
      rw [hm] at h0
      exact Bool.noConfusion h0
    refine ⟨natToBitString h m, bitStringToNat_natToBitString hmlt, ?_⟩
    rwa [bitStringToNat_natToBitString hmlt]
  · rintro ⟨x, rfl, hbit⟩
    exact hbit

/-- `expandBlock h v` fits inside a `3^h`-bit block (`< 2^(3^h)`) for every `v < 2^(2^h)`. -/
theorem expandBlock_lt {h v : ℕ} (hv : v < 2 ^ (2 ^ h)) : expandBlock h v < 2 ^ (3 ^ h) := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  rw [testBit_expandBlock hv j, decide_eq_false_iff_not]
  rintro ⟨x, rfl, _⟩
  have hlt := rhoVal_lt (Minterm.ofBitString x)
  omega

/-- Every intermediate stage of `expandBlock` fits inside `3^h` bits (`< 2^(3^h)`). -/
theorem expandBlockStep_lt {h r : ℕ} (hr : r < h) (g : Cslib.BitString h → Bool) (v : ℕ)
    (hv : ∀ j, v.testBit j =
      decide (∃ x : Cslib.BitString h, mixedPos (r + 1) x = j ∧ g x = true)) :
    expandBlockStep h r v < 2 ^ (3 ^ h) := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  rw [testBit_expandBlockStep hr g v hv j, decide_eq_false_iff_not]
  rintro ⟨x, rfl, _⟩
  have hlt := mixedPos_lt (by omega : r ≤ h) x
  omega

/-- The shifted masked word produced inside `expandBlockStep h r v` stays strictly `< 2^(3^h)`. -/
theorem expandBlockStep_shifted_lt {h r : ℕ} (hr : r < h) (g : Cslib.BitString h → Bool) (v : ℕ)
    (hv : ∀ j, v.testBit j =
      decide (∃ x : Cslib.BitString h, mixedPos (r + 1) x = j ∧ g x = true)) :
    ((v &&& (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r))) <<< (3 ^ r - 2 ^ r)) <
      2 ^ (3 ^ h) := by
  have hstep_lt := expandBlockStep_lt hr g v hv
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  have hstep_j := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hstep_lt (Nat.pow_le_pow_right (by decide) hj))
  unfold expandBlockStep at hstep_j
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hstep_j
  exact hstep_j.2

/-! ### Packed truth-table encoding and coordinate-aligned `rho` splitting -/

/-- Block-rotation permutation of `Fin n`: maps the bottom `h` coordinates `{0, ..., h - 1}` to
`{n - h, ..., n - 1}` and the top `n - h` coordinates `{h, ..., n - 1}` to `{0, ..., n - h - 1}`. -/
@[expose]
def rotBlock {n h : ℕ} (hh : h ≤ n) : Equiv.Perm (Fin n) where
  toFun k :=
    if hk : k.val < h then ⟨(n - h) + k.val, by omega⟩
    else ⟨k.val - h, by omega⟩
  invFun k :=
    if hk : k.val < n - h then ⟨h + k.val, by omega⟩
    else ⟨k.val - (n - h), by omega⟩
  left_inv k := by
    apply Fin.ext
    by_cases hk : k.val < h
    · have hge : ¬((n - h) + k.val < n - h) := by omega
      simp only [hk, ↓reduceDIte, hge]
      omega
    · have hlt : k.val - h < n - h := by omega
      simp only [hk, ↓reduceDIte, hlt]
      omega
  right_inv k := by
    apply Fin.ext
    by_cases hk : k.val < n - h
    · have hge : ¬(h + k.val < h) := by omega
      simp only [hk, ↓reduceDIte, hge]
      omega
    · have hlt : k.val - (n - h) < h := by omega
      simp only [hk, ↓reduceDIte, hlt]
      omega

/-- Concatenate bottom `b ∈ Σ^h` (low coordinates `0 .. h - 1`) and top `a ∈ Σ^(n - h)`
(high coordinates `h .. n - 1`), so `ρ(concatBottomTop hh b a) = 3^h * ρ(a) + ρ(b)`. -/
@[expose]
def concatBottomTop {n h : ℕ} (hh : h ≤ n) (b : Minterm h) (a : Minterm (n - h)) : Minterm n :=
  fun k ↦
    if hk : k.val < h then b ⟨k.val, hk⟩
    else a ⟨k.val - h, by omega⟩

/-- `concatBottomTop hh b a` is `concatMinterm hh a b` composed with `rotBlock hh`. -/
theorem concatBottomTop_eq_comp_rotBlock {n h : ℕ} (hh : h ≤ n)
    (b : Minterm h) (a : Minterm (n - h)) :
    concatBottomTop hh b a = (concatMinterm hh a b) ∘ (rotBlock hh) := by
  funext k
  unfold concatBottomTop rotBlock
  simp only [Function.comp_apply, Equiv.coe_fn_mk]
  by_cases hk : k.val < h
  · have hge : ¬((n - h) + k.val < n - h) := by omega
    simp only [hk, ↓reduceDIte]
    rw [concatMinterm_apply_ge hh a b hge]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · have hlt : k.val - h < n - h := by omega
    simp only [hk, ↓reduceDIte]
    rw [concatMinterm_apply_lt hh a b hlt]

/-- Base-3 index splitting identity: `ρ(concatBottomTop hh b a) = 3^h * ρ(a) + ρ(b)`. -/
theorem rhoVal_concatBottomTop {n h : ℕ} (hh : h ≤ n)
    (b : Minterm h) (a : Minterm (n - h)) :
    rhoVal (concatBottomTop hh b a) = 3 ^ h * rhoVal a + rhoVal b := by
  rw [rhoVal_eq_sum, rhoVal_eq_sum, rhoVal_eq_sum]
  have hsplit : (∑ i : Fin n, 3 ^ i.val * (concatBottomTop hh b a i).toNat) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < h),
        3 ^ i.val * (concatBottomTop hh b a i).toNat) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(i.val < h)),
        3 ^ i.val * (concatBottomTop hh b a i).toNat) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < h) _).symm
  rw [hsplit, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (i : Fin n) hi ↦ ⟨i.val - h, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨h + j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hnot : ¬(i.val < h) := not_lt.mpr hi
      simp only [concatBottomTop, hnot, ↓reduceDIte]
      have hexp : 3 ^ i.val = 3 ^ h * 3 ^ (i.val - h) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [hexp]
      ring
  · refine Finset.sum_bij (fun (i : Fin n) hi ↦ ⟨i.val, by
        simpa [Finset.mem_filter] using hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
    · intro i hi
      have hlt : i.val < h := by simpa [Finset.mem_filter] using hi
      simp [concatBottomTop, hlt]

/-- Prime implicants commute with coordinate permutations. -/
theorem isPrimeImplicant_comp_perm {n : ℕ} (f : Cslib.BooleanFunction n) (σ : Equiv.Perm (Fin n))
    (s : Minterm n) :
    IsPrimeImplicant (fun x ↦ f (x ∘ σ)) s ↔ IsPrimeImplicant f (s ∘ σ) := by
  have heval (t : Minterm n) (x : Cslib.BitString n) :
      Minterm.eval (t ∘ σ) x = t.eval (x ∘ σ.symm) := by
    apply Bool.eq_iff_iff.mpr
    rw [Minterm.eval_eq_true_iff, Minterm.eval_eq_true_iff]
    simp only [Function.comp_apply]
    constructor
    · intro h i
      simpa using h (σ.symm i)
    · intro h i
      simpa using h (σ i)
  have himp (t : Minterm n) :
      IsImplicant (fun x ↦ f (x ∘ σ)) t ↔ IsImplicant f (t ∘ σ) := by
    constructor
    · intro ht x hx
      have h1 := ht (x ∘ σ.symm) (by rwa [← heval])
      dsimp only at h1
      have hcomp : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
      rwa [hcomp] at h1
    · intro ht x hx
      refine ht (x ∘ σ) ?_
      rw [heval]
      have hcomp : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
      rwa [hcomp]
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨(himp s).mp hs, fun t hpd ht ↦ ?_⟩
    have hpd' : Minterm.ProperDivisor (t ∘ σ.symm) s := by
      refine ⟨fun i ↦ ?_, fun heq ↦ hpd.2 ?_⟩
      · simpa using hpd.1 (σ.symm i)
      · funext i
        have := congrFun heq (σ i)
        simpa using this
    exact hmax (t ∘ σ.symm) hpd' ((himp _).mpr (by
      have hcomp : (t ∘ σ.symm) ∘ σ = t := by funext i; simp
      rwa [hcomp]))
  · rintro ⟨hs, hmax⟩
    refine ⟨(himp s).mpr hs, fun t hpd ht ↦ ?_⟩
    have hpd' : Minterm.ProperDivisor (t ∘ σ) (s ∘ σ) := by
      refine ⟨fun i ↦ hpd.1 (σ i), fun heq ↦ hpd.2 ?_⟩
      funext i
      have := congrFun heq (σ.symm i)
      simpa using this
    exact hmax (t ∘ σ) hpd' ((himp t).mp ht)

/-- Bit-level correctness of `bitsliceDenseQMC` on the block-rotated function `f_rot x =
f (x ∘ rotBlock hh)`: bit `ρ(s) % 3^h` of block `ρ(s) / 3^h` equals
`decide (IsPrimeImplicant f s)` for EVERY `s : Minterm n`. -/
theorem testBit_bitsliceDenseQMC_rot {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n)
    (s : Minterm n) :
    let fRot : Cslib.BooleanFunction n := fun x ↦ f (x ∘ rotBlock hh)
    let blockIdx : Fin (3 ^ (n - h)) := ⟨rhoVal s / 3 ^ h, by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hh]
      exact rhoVal_lt s⟩
    (bitsliceDenseQMC hh fRot blockIdx).testBit (rhoVal s % 3 ^ h) =
      decide (IsPrimeImplicant f s) := by
  intro fRot blockIdx
  let b : Minterm h := fun j ↦ s ⟨j.val, by omega⟩
  let a : Minterm (n - h) := fun i ↦ s ⟨h + i.val, by omega⟩
  have hs : s = concatBottomTop hh b a := by
    funext k
    unfold concatBottomTop
    by_cases hk : k.val < h
    · simp [hk, b]
    · simp only [hk, ↓reduceDIte, a]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  have hrho : rhoVal s = 3 ^ h * rhoVal a + rhoVal b := by
    rw [hs, rhoVal_concatBottomTop]
  have hdiv : rhoVal s / 3 ^ h = rhoVal a := by
    rw [hrho, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (rhoVal_lt b), add_zero]
  have hmod : rhoVal s % 3 ^ h = rhoVal b := by
    rw [hrho, Nat.mul_add_mod, Nat.mod_eq_of_lt (rhoVal_lt b)]
  have hblk : blockIdx = rho (n - h) a := Fin.ext (by simpa [blockIdx] using hdiv)
  rw [hblk, hmod, testBit_bitsliceDenseQMC hh fRot a b]
  apply decide_eq_decide.mpr
  have hperm := isPrimeImplicant_comp_perm f (rotBlock hh) (concatMinterm hh a b)
  rw [← concatBottomTop_eq_comp_rotBlock, ← hs] at hperm
  exact hperm

/-- Densely packed truth-table input list for the Word-RAM algorithm (Theorem 2,
`main.tex:830-832`): `[n, word_0, ..., word_{M-1}]` where `M = (2^n + w - 1) / w` and bit `k`
of `word_q` (for `q * w + k < 2^n`) equals `f (natToBitString n (q * w + k))`.
Notice that bit `bitStringToNat x` is `f x`, independent of any partition parameter `h`. -/
@[expose]
def encodeTruthTable (w n : ℕ) (f : Cslib.BooleanFunction n) : List ℕ :=
  let numWords := (2 ^ n + w - 1) / w
  n :: (List.range numWords).map fun q ↦
    ∑ k ∈ (Finset.range w).filter (fun k ↦
      q * w + k < 2 ^ n ∧ f (natToBitString n (q * w + k)) = true), 2 ^ k

/-- Length of `encodeTruthTable w n f`. -/
theorem encodeTruthTable_length (w n : ℕ) (f : Cslib.BooleanFunction n) :
    (encodeTruthTable w n f).length = 1 + (2 ^ n + w - 1) / w := by
  simp [encodeTruthTable, add_comm]

/-- Head element of `encodeTruthTable w n f` is the number of variables `n`. -/
theorem encodeTruthTable_getD_zero (w n : ℕ) (f : Cslib.BooleanFunction n) :
    (encodeTruthTable w n f).getD 0 0 = n := by
  simp [encodeTruthTable]

/-- Every element of `encodeTruthTable w n f` is either the header `n` or a word `< 2^w`. -/
theorem encodeTruthTable_mem_eq_or_lt {w n : ℕ} (f : Cslib.BooleanFunction n) {x : ℕ}
    (hx : x ∈ encodeTruthTable w n f) : x = n ∨ x < 2 ^ w := by
  simp only [encodeTruthTable, List.mem_cons, List.mem_map, List.mem_range] at hx
  rcases hx with rfl | ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (sum_pow_two_lt _ fun _k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

/-- Every data word in `encodeTruthTable w n f` fits strictly in `w` bits (`< 2^w`). -/
theorem encodeTruthTable_data_lt {w n : ℕ} (f : Cslib.BooleanFunction n) {q : ℕ}
    (hq : q < (2 ^ n + w - 1) / w) :
    (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega) < 2 ^ w := by
  have heq : (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega) =
      ∑ k ∈ (Finset.range w).filter (fun k ↦
        q * w + k < 2 ^ n ∧ f (natToBitString n (q * w + k)) = true), 2 ^ k := by
    have hidx : 1 + q = q + 1 := by omega
    simp only [hidx, encodeTruthTable, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
  rw [heq]
  exact sum_pow_two_lt _ fun _k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1

/-- Bit `k` (`k < w`) of data word `q` in `encodeTruthTable w n f` equals
`f (natToBitString n (q * w + k))` whenever `q * w + k < 2^n` (and `false` otherwise). -/
theorem testBit_encodeTruthTable {w n : ℕ} (f : Cslib.BooleanFunction n) {q k : ℕ}
    (hq : q < (2 ^ n + w - 1) / w) (hk : k < w) :
    ((encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega)).testBit k =
      if q * w + k < 2 ^ n then f (natToBitString n (q * w + k)) else false := by
  have heq : (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega) =
      ∑ j ∈ (Finset.range w).filter (fun j ↦
        q * w + j < 2 ^ n ∧ f (natToBitString n (q * w + j)) = true), 2 ^ j := by
    have hidx : 1 + q = q + 1 := by omega
    simp only [hidx, encodeTruthTable, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
  rw [heq, testBit_sum_pow_two]
  simp only [Finset.mem_filter, Finset.mem_range, hk, true_and]
  by_cases hlt : q * w + k < 2 ^ n
  · simp only [hlt, true_and, ↓reduceIte]
    cases f (natToBitString n (q * w + k)) <;> rfl
  · simp [hlt]

/-- The `a`-th `2^h`-bit slice (`a < 2^(n - h)`) of the `2^n`-bit truth table of `f`. -/
@[expose]
def truthTableSlice {n h : ℕ} (_hh : h ≤ n) (f : Cslib.BooleanFunction n) (a : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (2 ^ h)).filter (fun j ↦ f (natToBitString n (a * 2 ^ h + j)) = true),
    2 ^ j

/-- `truthTableSlice hh f a < 2^(2^h)`. -/
theorem truthTableSlice_lt {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n) (a : ℕ) :
    truthTableSlice hh f a < 2 ^ (2 ^ h) :=
  sum_pow_two_lt _ fun _j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1

/-- Bit `j` of `truthTableSlice hh f a` equals `f (natToBitString n (a * 2^h + j))` for `j < 2^h`.
-/
theorem testBit_truthTableSlice {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n) (a j : ℕ) :
    (truthTableSlice hh f a).testBit j =
      if j < 2 ^ h then f (natToBitString n (a * 2 ^ h + j)) else false := by
  unfold truthTableSlice
  rw [testBit_sum_pow_two]
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hj : j < 2 ^ h
  · simp only [hj, true_and, ↓reduceIte]
    cases f (natToBitString n (a * 2 ^ h + j)) <;> rfl
  · simp [hj]

/-- **Load-phase bridge**: for any `a : ℕ`, expanding `truthTableSlice hh f a` with
`expandBlock h` produces the exact initial block `boolToTwoLayer hh (supportIndicator fRot)`
at base-3 index `binToTern (n - h) a`, where `fRot x = f (x ∘ rotBlock hh)`. -/
theorem expandBlock_truthTableSlice_eq {n h : ℕ} (hh : h ≤ n) (f : Cslib.BooleanFunction n)
    (a : ℕ) :
    let fRot : Cslib.BooleanFunction n := fun x ↦ f (x ∘ rotBlock hh)
    expandBlock h (truthTableSlice hh f a) =
      boolToTwoLayer hh (supportIndicator fRot) ⟨binToTern (n - h) a, binToTern_lt _ _⟩ := by
  intro fRot
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_expandBlock (truthTableSlice_lt hh f a) j]
  have ha_rho : (⟨binToTern (n - h) a, binToTern_lt _ _⟩ : Fin (3 ^ (n - h))) =
      rho (n - h) (Minterm.ofBitString (natToBitString (n - h) a)) := by
    apply Fin.ext
    simp [binToTern_eq_rhoVal]
  rw [ha_rho]
  by_cases hj : j < 3 ^ h
  · have hbj : j = rhoVal (ofRhoVal h j) := (rhoVal_ofRhoVal hj).symm
    conv_rhs => rw [hbj]
    rw [testBit_boolToTwoLayer, supportIndicator_rho]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨x, hxj, hbit⟩
      simp only [testBit_truthTableSlice, bitStringToNat_lt x, ↓reduceIte] at hbit
      have hbj_eq : ofRhoVal h j = Minterm.ofBitString x := by
        rw [← hxj, ofRhoVal_rhoVal]
      rw [hbj_eq]
      let full : Cslib.BitString n := natToBitString n (a * 2 ^ h + bitStringToNat x)
      have hfull_eq : concatMinterm hh (Minterm.ofBitString (natToBitString (n - h) a))
          (Minterm.ofBitString x) = Minterm.ofBitString (full ∘ (rotBlock hh).symm) := by
        funext k
        unfold rotBlock full natToBitString
        simp only [Minterm.ofBitString_apply, Function.comp_apply, Equiv.coe_fn_symm_mk]
        by_cases hk : k.val < n - h
        · rw [concatMinterm_apply_lt hh _ _ hk]
          simp only [hk, ↓reduceDIte, Minterm.ofBitString_apply]
          have hbit_hi : (a * 2 ^ h + bitStringToNat x).testBit (h + k.val) = a.testBit k.val := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              pow_add, ← Nat.div_div_eq_div_mul, mul_comm a (2 ^ h),
              Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (bitStringToNat_lt x), add_zero]
          rw [hbit_hi]
        · rw [concatMinterm_apply_ge hh _ _ hk]
          simp only [hk, ↓reduceDIte, Minterm.ofBitString_apply]
          have hsub_lt : k.val - (n - h) < h := by omega
          have hbit_lo : (a * 2 ^ h + bitStringToNat x).testBit (k.val - (n - h)) =
              x ⟨k.val - (n - h), hsub_lt⟩ := by
            have h1 : (a * 2 ^ h).testBit (k.val - (n - h)) = false := by
              rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              have : ¬(h ≤ k.val - (n - h)) := by omega
              simp [this]
            have hdisj : a * 2 ^ h &&& bitStringToNat x = 0 := by
              apply Nat.eq_of_testBit_eq
              intro m
              rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              by_cases hm : h ≤ m
              · have h0 := Nat.testBit_lt_two_pow
                  (lt_of_lt_of_le (bitStringToNat_lt x) (Nat.pow_le_pow_right (by decide) hm))
                simp [h0]
              · simp [hm]
            rw [add_eq_or_of_and_eq_zero hdisj, Nat.testBit_or, h1, Bool.false_or,
              testBit_bitStringToNat]
            simp [hsub_lt]
          rw [hbit_lo]
      refine ⟨full ∘ (rotBlock hh).symm, hfull_eq, ?_⟩
      dsimp only [fRot]
      have hcomp : (full ∘ (rotBlock hh).symm) ∘ rotBlock hh = full := by funext i; simp
      rw [hcomp]
      exact hbit
    · rintro ⟨y, hconcat, hfy⟩
      let x : Cslib.BitString h := fun k ↦ y ⟨(n - h) + k.val, by omega⟩
      have hx_eq : Minterm.ofBitString x = ofRhoVal h j := by
        funext k
        have h1 := congrFun hconcat ⟨(n - h) + k.val, by omega⟩
        have hge : ¬((n - h) + k.val < n - h) := by omega
        rw [concatMinterm_apply_ge hh _ _ hge] at h1
        simp only [Minterm.ofBitString_apply] at h1 ⊢
        have hsub : (⟨(n - h) + k.val - (n - h), by omega⟩ : Fin h) = k :=
          Fin.ext (by dsimp only; omega)
        rw [hsub] at h1
        exact h1.symm
      refine ⟨x, ?_, ?_⟩
      · rw [hx_eq, rhoVal_ofRhoVal hj]
      · simp only [testBit_truthTableSlice, bitStringToNat_lt x, ↓reduceIte]
        have hy_rot : natToBitString n (a * 2 ^ h + bitStringToNat x) = y ∘ rotBlock hh := by
          funext k
          unfold natToBitString rotBlock
          simp only [Function.comp_apply, Equiv.coe_fn_mk]
          by_cases hk : k.val < h
          · simp only [hk, ↓reduceDIte]
            have h1 : (a * 2 ^ h).testBit k.val = false := by
              rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              have : ¬(h ≤ k.val) := by omega
              simp [this]
            have hdisj : a * 2 ^ h &&& bitStringToNat x = 0 := by
              apply Nat.eq_of_testBit_eq
              intro m
              rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              by_cases hm : h ≤ m
              · have h0 := Nat.testBit_lt_two_pow
                  (lt_of_lt_of_le (bitStringToNat_lt x) (Nat.pow_le_pow_right (by decide) hm))
                simp [h0]
              · simp [hm]
            rw [add_eq_or_of_and_eq_zero hdisj, Nat.testBit_or, h1, Bool.false_or,
              testBit_bitStringToNat]
            simp [hk, x]
          · simp only [hk, ↓reduceDIte]
            have hsub_lt : k.val - h < n - h := by omega
            have hbit_hi : (a * 2 ^ h + bitStringToNat x).testBit k.val =
                a.testBit (k.val - h) := by
              have hk_eq : k.val = h + (k.val - h) := by omega
              rw [hk_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
                Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
                mul_comm a (2 ^ h), Nat.mul_add_div (by positivity),
                Nat.div_eq_of_lt (bitStringToNat_lt x), add_zero]
              simp
            rw [hbit_hi]
            have h1 := congrFun hconcat ⟨k.val - h, by omega⟩
            rw [concatMinterm_apply_lt hh _ _ hsub_lt] at h1
            simp only [Minterm.ofBitString_apply, natToBitString] at h1
            exact Symbol.ofBool_injective h1
        rw [hy_rot]
        exact hfy
  · have hzero_rhs : (boolToTwoLayer hh (supportIndicator fRot)
        (rho (n - h) (Minterm.ofBitString (natToBitString (n - h) a)))).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (boolToTwoLayer_lt hh _ _)
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hj)))
    rw [hzero_rhs, decide_eq_false_iff_not]
    rintro ⟨x, rfl, _⟩
    exact hj (rhoVal_lt _)

/-- For any top-layer block index `k` whose minterm contains at least one wildcard `*`, the
initial two-layer block `boolToTwoLayer hh (supportIndicator g) k` is `0`. -/
theorem boolToTwoLayer_supportIndicator_eq_zero_of_star {n h : ℕ} (hh : h ≤ n)
    (g : Cslib.BooleanFunction n) (k : Fin (3 ^ (n - h)))
    (hstar : ∃ i : Fin (n - h), (rho (n - h)).symm k i = .star) :
    boolToTwoLayer hh (supportIndicator g) k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < 3 ^ h
  · have hkj : k = rho (n - h) ((rho (n - h)).symm k) := (Equiv.apply_symm_apply _ k).symm
    have hbj : j = rhoVal (ofRhoVal h j) := (rhoVal_ofRhoVal hj).symm
    conv_lhs => rw [hkj, hbj]
    rw [testBit_boolToTwoLayer, supportIndicator_rho, decide_eq_false_iff_not]
    rintro ⟨x, hx, _⟩
    obtain ⟨i, hi⟩ := hstar
    have hci := congrFun hx ⟨i.val, by omega⟩
    rw [concatMinterm_apply_lt hh _ _ i.isLt] at hci
    simp only [hi, Minterm.ofBitString_apply] at hci
    exact Symbol.ofBool_ne_star _ hci.symm
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (boolToTwoLayer_lt hh _ _)
      (Nat.pow_le_pow_right (by decide) (not_lt.mp hj)))

end Papers.arxiv_2302_10083
