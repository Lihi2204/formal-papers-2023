module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.Defs
public import CslibFrontier.Computability.WordRAM.ExactLog
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
public import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Read-Only Bit-Packed Arrays on `Cslib.WordRAM`

This module provides a self-contained read-only bit-packed array primitive on `Cslib.WordRAM`
storing `N` entries of `k` bits (`0 ≤ k ≤ w`) across `packedWords N k w = ⌈N * k / w⌉ + 2`
contiguous `w`-bit words, using overflow-free Euclidean address arithmetic (`wordOffset`,
`bitOffset`) and `Cslib.BitString.packWords` for memory population.

## Main definitions

* `packedWords`, `wordOffset`, `bitOffset`, `lowWidth`, `highWidth`: space and index offsets.
* `readBitSlice`, `readPacked`: pure bit-packed array read specification over `ℕ → ℕ`.
* `packArrayWord`, `bitsWindow`: static word-packing and `b`-bit window specification.
* `offsetSetupCode`, `maskSetupCode`, `addrSetupCode`, `readPackedFinishCode`,
  `readPackedCode`: uniform `O(1)`-instruction `Code .exact 10` Word-RAM read subprograms.

## Main results

* `readPacked_of_packArray`, `readBitSlice_of_packBits`: exact readback of packed arrays and
  arbitrary `b`-bit windows.
* `readPackedCode_execWithin`: `≤ 34`-instruction Word-RAM certificate for `readPackedCode`.
-/

public section

namespace Papers.arxiv_2310_19702

open Cslib.WordRAM Cslib.WordRAM.ExactLog

/-! ## Overflow-Free Index Arithmetic and Word Bounds -/

/-- Number of `w`-bit words `(N * k + w - 1) / w + 2` reserved for `N` packed `k`-bit entries. -/
@[expose] def packedWords (N k w : ℕ) : ℕ :=
  (N * k + w - 1) / w + 2

/-- `packedWords N k w * w ≤ N * k + 3 * w` for every `N, k, w`. -/
theorem packedWords_mul_le (N k w : ℕ) :
    packedWords N k w * w ≤ N * k + 3 * w := by
  unfold packedWords
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have h1 := Nat.div_mul_le_self (N * k + w - 1) w
    rw [Nat.add_mul]
    omega

/-- Overflow-free word offset `(idx / w) * k + ((idx % w) * k) / w`, equal to `(idx * k) / w`. -/
@[expose] def wordOffset (k w idx : ℕ) : ℕ :=
  (idx / w) * k + ((idx % w) * k) / w

/-- Overflow-free bit offset `((idx % w) * k) % w < w`, equal to `(idx * k) % w`. -/
@[expose] def bitOffset (k w idx : ℕ) : ℕ :=
  ((idx % w) * k) % w

/-- Number of bits `min k (w - bitOffset k w idx)` stored in word `base + wordOffset k w idx`. -/
@[expose] def lowWidth (k w idx : ℕ) : ℕ :=
  min k (w - bitOffset k w idx)

/-- Number of bits `k - lowWidth k w idx` stored in word `base + wordOffset k w idx + 1`. -/
@[expose] def highWidth (k w idx : ℕ) : ℕ :=
  k - lowWidth k w idx

/-- For every `w ≥ 1`, `(w - 1) * w < 2 ^ w`. -/
theorem pred_mul_self_lt_two_pow : ∀ {w : ℕ}, 1 ≤ w → (w - 1) * w < 2 ^ w
  | 1, _ | 2, _ | 3, _ => by decide
  | w + 4, _ => by
    have ih := pred_mul_self_lt_two_pow (w := w + 3) (by omega)
    have h2 : 2 * (w + 3) ≤ 2 ^ (w + 3) := by
      have : ∀ m : ℕ, 2 * m ≤ 2 ^ m + 2 := by
        intro m
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Nat.pow_succ]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · have : 2 ≤ 2 ^ k := by
              calc 2 = 2 ^ 1 := by simp
                _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos hk
            omega
      have hge3 : 2 * (w + 3) ≤ 2 ^ (w + 3) := by
        clear ih this
        induction w with
        | zero => decide
        | succ k ihk => rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
      exact hge3
    rw [show (w + 4 - 1) * (w + 4) = (w + 3 - 1) * (w + 3) + 2 * (w + 3) by
      change (w + 3) * (w + 4) = (w + 2) * (w + 3) + 2 * (w + 3); ring, Nat.pow_succ]
    omega

/-- Whenever `1 ≤ w` and `k ≤ w`, `(idx % w) * k < 2 ^ w`. -/
theorem mod_mul_lt_two_pow {w k : ℕ} (hw : 1 ≤ w) (hkw : k ≤ w) (idx : ℕ) :
    (idx % w) * k < 2 ^ w :=
  (Nat.mul_le_mul (Nat.le_sub_one_of_lt (Nat.mod_lt idx hw)) hkw).trans_lt
    (pred_mul_self_lt_two_pow hw)

/-- `wordOffset k w idx = (idx * k) / w` for every `w > 0`. -/
theorem wordOffset_eq_mul_div {k w idx : ℕ} (hw : 0 < w) :
    wordOffset k w idx = (idx * k) / w := by
  have hdecomp : idx * k = (idx % w) * k + ((idx / w) * k) * w := by
    calc idx * k = (w * (idx / w) + idx % w) * k := by rw [Nat.div_add_mod]
      _ = (idx % w) * k + ((idx / w) * k) * w := by ring
  rw [wordOffset, hdecomp, Nat.add_mul_div_right _ _ hw, Nat.add_comm]

/-- `bitOffset k w idx = (idx * k) % w`. -/
theorem bitOffset_eq_mul_mod (k w idx : ℕ) :
    bitOffset k w idx = (idx * k) % w :=
  Nat.mod_mul_mod idx k w

/-- `bitOffset k w idx < w` whenever `0 < w`. -/
theorem bitOffset_lt {k w idx : ℕ} (hw : 0 < w) :
    bitOffset k w idx < w :=
  Nat.mod_lt _ hw

/-- For every `idx < N`, `wordOffset k w idx + 1 < packedWords N k w`. -/
theorem wordOffset_add_one_lt_packedWords {N k w idx : ℕ} (hw : 0 < w) (hidx : idx < N) :
    wordOffset k w idx + 1 < packedWords N k w := by
  rw [wordOffset_eq_mul_div hw, packedWords]
  have := Nat.div_le_div_right (c := w)
    (show idx * k ≤ N * k + w - 1 by have := Nat.mul_le_mul_right k hidx.le; omega)
  omega

/-- `lowWidth k w idx + highWidth k w idx = k`. -/
theorem lowWidth_add_highWidth (k w idx : ℕ) :
    lowWidth k w idx + highWidth k w idx = k :=
  Nat.add_sub_of_le (Nat.min_le_left _ _)

/-- Whenever `k ≤ w`, `highWidth k w idx < w` for `w > 0`. -/
theorem highWidth_lt {k w idx : ℕ} (hw : 0 < w) (hkw : k ≤ w) :
    highWidth k w idx < w := by
  have := bitOffset_lt (k := k) (idx := idx) hw
  dsimp only [highWidth, lowWidth]
  omega

/-! ## Pure Bit-Slice Read Specification -/

private theorem and_mask_lt (v j : ℕ) : v &&& (2 ^ j - 1) < 2 ^ j :=
  Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos)

/-- If `x < 2 ^ a` and `a + b ≤ w`, then `x <<< b < 2 ^ w`. -/
theorem shiftLeft_lt_two_pow_of_lt {x a b w : ℕ} (hx : x < 2 ^ a) (hab : a + b ≤ w) :
    x <<< b < 2 ^ w :=
  (Nat.shiftLeft_lt hx).trans_le (Nat.pow_le_pow_right Nat.two_pos hab)

/-- Read a `k`-bit field starting at `(base + wOff, bOff)` across at most 2 words. -/
@[expose] def readBitSlice (base wOff bOff k w : ℕ) (mem : ℕ → ℕ) : ℕ :=
  let k₀ := min k (w - bOff)
  let k₁ := k - k₀
  let low := (mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1)
  let high := (mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)
  low ^^^ (high <<< k₀)

/-- Read the `idx`-th `k`-bit entry from a bit-packed array at `base`. -/
@[expose] def readPacked (base k w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readBitSlice base (wordOffset k w idx) (bitOffset k w idx) k w mem

/-- Every value returned by `readBitSlice` fits in `k` bits (`< 2 ^ k`). -/
theorem readBitSlice_lt (base wOff bOff k w : ℕ) (mem : ℕ → ℕ) :
    readBitSlice base wOff bOff k w mem < 2 ^ k := by
  dsimp only [readBitSlice]
  conv_rhs => rw [← Nat.add_sub_of_le (Nat.min_le_left k (w - bOff))]
  exact Nat.xor_lt_two_pow
    ((and_mask_lt _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ _)))
    ((Nat.shiftLeft_lt (and_mask_lt _ _)).trans_eq (by rw [Nat.add_comm]))

/-- Every value returned by `readPacked` fits in `k` bits (`< 2 ^ k`). -/
theorem readPacked_lt (base k w : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    readPacked base k w mem idx < 2 ^ k :=
  readBitSlice_lt base (wordOffset k w idx) (bitOffset k w idx) k w mem

/-! ## Generic Bit-Packed Array Population & Exact Readback -/

/-- Bit `a` of the packed stream representing `k`-bit values `f 0, f 1, ...`. -/
@[expose] def arrayBit (k : ℕ) (f : ℕ → ℕ) (a : ℕ) : Bool :=
  if 0 < k then (f (a / k)).testBit (a % k) else false

/-- Word `j` of a bit-packed array storing `N` entries of `k` bits from `f`. -/
@[expose] def packArrayWord (N k w : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  if hj : j < packedWords N k w then
    Cslib.BitString.packWords
      (fun a ↦ if a < N * k then arrayBit k f a else false)
      w (packedWords N k w) ⟨j, hj⟩
  else 0

/-- Every word produced by `packArrayWord` fits in `w` bits. -/
theorem packArrayWord_fits (N k w : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    Cslib.WordRAM.Fits w (packArrayWord N k w f j) := by
  unfold packArrayWord Cslib.WordRAM.Fits
  split_ifs with hj
  · exact Cslib.BitString.packWords_lt _ w (packedWords N k w) ⟨j, hj⟩
  · exact Nat.two_pow_pos w

private theorem testBit_packArrayWord {N k w : ℕ} (hw : 0 < w) (f : ℕ → ℕ) {j u : ℕ}
    (hj : j < packedWords N k w) (hu : u < w) :
    (packArrayWord N k w f j).testBit u =
      if j * w + u < N * k then arrayBit k f (j * w + u) else false := by
  unfold packArrayWord
  simp only [hj, ↓reduceDIte]
  have ha : j * w + u < packedWords N k w * w := by
    calc j * w + u < j * w + w := Nat.add_lt_add_left hu _
      _ = (j + 1) * w := by ring
      _ ≤ packedWords N k w * w := Nat.mul_le_mul_right w hj
  have hr := Cslib.BitString.readPackedBit_packWords
    (fun a ↦ if a < N * k then arrayBit k f a else false) ha
  rw [Cslib.BitString.readPackedBit_eq_word hw _ ha] at hr
  have hdiv : (j * w + u) / w = j := by
    rw [Nat.mul_comm j w, Nat.mul_add_div hw, Nat.div_eq_of_lt hu, add_zero]
  have hmod : (j * w + u) % w = u := by
    rw [Nat.mul_comm j w, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  have hfin : (⟨(j * w + u) / w, (Nat.div_lt_iff_lt_mul hw).mpr ha⟩ : Fin (packedWords N k w)) =
      ⟨j, hj⟩ := Fin.ext hdiv
  rw [hfin, hmod] at hr
  exact hr

/-- Exact readback law for `readPacked` on a `packArrayWord` memory region. -/
theorem readPacked_of_packArray {arrBase N k w idx : ℕ} {f M : ℕ → ℕ}
    (hw : 0 < w) (_hkw : k ≤ w) (hidx : idx < N)
    (hf : ∀ i < N, f i < 2 ^ k)
    (hM : ∀ j < packedWords N k w, M (arrBase + j) = packArrayWord N k w f j) :
    readPacked arrBase k w M idx = f idx := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := readPacked_lt arrBase 0 w M idx
    have h2 := hf idx hidx
    simp at h1 h2
    omega
  · unfold readPacked readBitSlice
    set wOff := wordOffset k w idx
    set bOff := bitOffset k w idx
    set k₀ := min k (w - bOff)
    set k₁ := k - k₀
    have hbOff : bOff < w := bitOffset_lt hw
    have hw1 : wOff + 1 < packedWords N k w := wordOffset_add_one_lt_packedWords hw hidx
    have hw0 : wOff < packedWords N k w := by omega
    have hmul : wOff * w + bOff = idx * k := by
      dsimp only [wOff, bOff]
      rw [wordOffset_eq_mul_div hw, bitOffset_eq_mul_mod]
      exact Nat.div_add_mod' (idx * k) w
    apply Nat.eq_of_testBit_eq
    intro u
    by_cases huk : u < k
    · rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
        Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one]
      by_cases hu0 : u < k₀
      · have hnot : ¬ k₀ ≤ u := by omega
        have hlt_w : bOff + u < w := by omega
        have hlt_Nk : wOff * w + (bOff + u) < N * k := by
          have : idx * k + u < N * k := by
            calc idx * k + u < idx * k + k := Nat.add_lt_add_left huk _
              _ = (idx + 1) * k := by ring
              _ ≤ N * k := Nat.mul_le_mul_right k hidx
          omega
        simp only [hu0, decide_true, Bool.and_true, hnot, decide_false, Bool.false_and,
          Bool.xor_false]
        rw [hM wOff hw0, testBit_packArrayWord hw f hw0 hlt_w]
        simp only [hlt_Nk, ↓reduceIte]
        have hglob : wOff * w + (bOff + u) = idx * k + u := by omega
        rw [hglob, arrayBit]
        simp only [hk, ↓reduceIte]
        rw [Nat.mul_comm idx k, Nat.mul_add_div hk, Nat.div_eq_of_lt huk, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt huk]
      · have hge : k₀ ≤ u := by omega
        have hk0_eq : k₀ = w - bOff := by omega
        have hu1 : u - k₀ < k - k₀ := by omega
        have hu1_w : u - k₀ < w := by omega
        have hglob : (wOff + 1) * w + (u - k₀) = idx * k + u := by
          have : (wOff + 1) * w = wOff * w + w := by ring
          omega
        have hlt_Nk : (wOff + 1) * w + (u - k₀) < N * k := by
          rw [hglob]
          calc idx * k + u < idx * k + k := Nat.add_lt_add_left huk _
            _ = (idx + 1) * k := by ring
            _ ≤ N * k := Nat.mul_le_mul_right k hidx
        simp only [hu0, decide_false, Bool.and_false, hge, decide_true, hu1, Bool.true_and,
          Bool.and_true, Nat.zero_add, Bool.false_xor]
        rw [Nat.add_assoc arrBase wOff 1, hM (wOff + 1) hw1,
          testBit_packArrayWord hw f hw1 hu1_w]
        simp only [hlt_Nk, ↓reduceIte]
        rw [hglob, arrayBit]
        simp only [hk, ↓reduceIte]
        rw [Nat.mul_comm idx k, Nat.mul_add_div hk, Nat.div_eq_of_lt huk, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt huk]
    · have h1 := Nat.testBit_lt_two_pow (i := u)
        (lt_of_lt_of_le (readBitSlice_lt arrBase wOff bOff k w M)
          (Nat.pow_le_pow_right Nat.two_pos (by omega : k ≤ u)))
      have h2 := Nat.testBit_lt_two_pow (i := u)
        (lt_of_lt_of_le (hf idx hidx)
          (Nat.pow_le_pow_right Nat.two_pos (by omega : k ≤ u)))
      change (readBitSlice arrBase wOff bOff k w M).testBit u = (f idx).testBit u
      rw [h1, h2]

private theorem sum_range_two_pow_lt_bp (k : ℕ) : ∑ r ∈ Finset.range k, 2 ^ r < 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, Nat.pow_succ]; omega

private theorem testBit_two_pow_add_bp {s k : ℕ} (hs : s < 2 ^ k) (j : ℕ) :
    (2 ^ k + s).testBit j = if j = k then true else s.testBit j := by
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · simp only [Nat.ne_of_lt hjk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) := by
      obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [hm, Nat.pow_succ]
      exact dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_comm 2 q, Nat.mul_add_mod_self_right]
  · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ j + s) / 2 ^ j = 1 := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hs]
    simp [hdiv]
  · simp only [Nat.ne_of_gt hjk, ↓reduceIte]
    have h1 : 2 ^ k + s < 2 ^ j := by
      have h2 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (by omega)
      rw [Nat.pow_succ] at h2
      omega
    have h2 : s < 2 ^ j := lt_of_lt_of_le hs (Nat.pow_le_pow_right Nat.two_pos (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- The `b`-bit integer window starting at 0-based position `pos` of `B : Cslib.BitString ℓ`,
zero-padded beyond `ℓ`. -/
@[expose] def bitsWindow {ℓ : ℕ} (B : Cslib.BitString ℓ) (pos b : ℕ) : ℕ :=
  ∑ r ∈ Finset.range b, (if h : pos + r < ℓ then (B ⟨pos + r, h⟩).toNat else 0) * 2 ^ r

/-- Bit `u` of `bitsWindow B pos b`. -/
theorem testBit_bitsWindow {ℓ : ℕ} (B : Cslib.BitString ℓ) (pos b u : ℕ) :
    (bitsWindow B pos b).testBit u =
      if u < b then (if h : pos + u < ℓ then B ⟨pos + u, h⟩ else false) else false := by
  unfold bitsWindow
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ r ∈ Finset.range k,
        (if h : pos + r < ℓ then (B ⟨pos + r, h⟩).toNat else 0) * 2 ^ r < 2 ^ k := by
      have hle : (∑ r ∈ Finset.range k,
          (if h : pos + r < ℓ then (B ⟨pos + r, h⟩).toNat else 0) * 2 ^ r) ≤
          ∑ r ∈ Finset.range k, 2 ^ r := by
        apply Finset.sum_le_sum
        intro r _
        split_ifs
        · cases B _ <;> simp
        · simp
      exact lt_of_le_of_lt hle (sum_range_two_pow_lt_bp k)
    by_cases hpk : pos + k < ℓ
    · simp only [hpk, ↓reduceDIte]
      cases hbk : B ⟨pos + k, hpk⟩ with
      | false =>
        simp only [Bool.toNat_false, zero_mul, add_zero, ih]
        by_cases h1 : u < k
        · simp [h1, Nat.lt_succ_of_lt h1]
        · by_cases huk : u = k
          · subst huk; simp [hpk, hbk]
          · have h2 : ¬ u < k + 1 := by omega
            simp [h1, h2]
      | true =>
        simp only [Bool.toNat_true, one_mul]
        rw [Nat.add_comm, testBit_two_pow_add_bp hlt]
        by_cases huk : u = k
        · subst huk; simp [hpk, hbk]
        · simp only [huk, ↓reduceIte, ih]
          by_cases h1 : u < k
          · simp [h1, Nat.lt_succ_of_lt h1]
          · have h2 : ¬ u < k + 1 := by omega
            simp [h1, h2]
    · simp only [hpk, ↓reduceDIte, zero_mul, add_zero, ih]
      by_cases h1 : u < k
      · simp [h1, Nat.lt_succ_of_lt h1]
      · by_cases huk : u = k
        · subst huk; simp [hpk]
        · have h2 : ¬ u < k + 1 := by omega
          simp [h1, h2]

/-- `bitsWindow B pos b < 2 ^ b`. -/
theorem bitsWindow_lt {ℓ : ℕ} (B : Cslib.BitString ℓ) (pos b : ℕ) :
    bitsWindow B pos b < 2 ^ b := by
  have hle : bitsWindow B pos b ≤ ∑ r ∈ Finset.range b, 2 ^ r := by
    unfold bitsWindow
    apply Finset.sum_le_sum
    intro r _
    split_ifs
    · cases B _ <;> simp
    · simp
  exact lt_of_le_of_lt hle (sum_range_two_pow_lt_bp b)

/-- Reading a `b`-bit slice starting at bit position `pos ≤ ℓ` from the `1`-bit packed raw
bitvector `B` returns `bitsWindow B pos b`. -/
theorem readBitSlice_of_packBits {ℓ baseB b w pos : ℕ} {B : Cslib.BitString ℓ} {M : ℕ → ℕ}
    (hw : 0 < w) (_hb1 : 1 ≤ b) (_hbw : b ≤ w) (hpos : pos ≤ ℓ)
    (hM : ∀ j < packedWords (ℓ + b) 1 w,
      M (baseB + j) = packArrayWord (ℓ + b) 1 w
        (fun a ↦ if h : a < ℓ then (B ⟨a, h⟩).toNat else 0) j) :
    readBitSlice baseB (pos / w) (pos % w) b w M = bitsWindow B pos b := by
  let f : ℕ → ℕ := fun a ↦ if h : a < ℓ then (B ⟨a, h⟩).toNat else 0
  unfold readBitSlice
  set wOff := pos / w
  set bOff := pos % w
  set k₀ := min b (w - bOff)
  set k₁ := b - k₀
  have hbOff : bOff < w := Nat.mod_lt pos hw
  have hw1 : wOff + 1 < packedWords (ℓ + b) 1 w := by
    have hlt : pos < ℓ + b := by omega
    have h1 := wordOffset_add_one_lt_packedWords (N := ℓ + b) (k := 1) (idx := pos) hw hlt
    rw [wordOffset_eq_mul_div hw, Nat.mul_one] at h1
    exact h1
  have hw0 : wOff < packedWords (ℓ + b) 1 w := by omega
  have hmul : wOff * w + bOff = pos := Nat.div_add_mod' pos w
  apply Nat.eq_of_testBit_eq
  intro u
  rw [testBit_bitsWindow]
  by_cases hub : u < b
  · simp only [hub, ↓reduceIte]
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    by_cases hu0 : u < k₀
    · have hnot : ¬ k₀ ≤ u := by omega
      have hlt_w : bOff + u < w := by omega
      have hglob : wOff * w + (bOff + u) = pos + u := by omega
      have hlt_len : wOff * w + (bOff + u) < (ℓ + b) * 1 := by omega
      simp only [hu0, decide_true, Bool.and_true, hnot, decide_false, Bool.false_and,
        Bool.xor_false]
      rw [hM wOff hw0, testBit_packArrayWord hw f hw0 hlt_w]
      simp only [hlt_len, ↓reduceIte]
      rw [hglob, arrayBit]
      simp only [Nat.one_pos, ↓reduceIte, Nat.div_one, Nat.mod_one]
      dsimp only [f]
      split_ifs with hpu
      · cases B ⟨pos + u, hpu⟩ <;> rfl
      · rfl
    · have hge : k₀ ≤ u := by omega
      have hk0_eq : k₀ = w - bOff := by omega
      have hu1 : u - k₀ < b - k₀ := by omega
      have hu1_w : u - k₀ < w := by omega
      have hglob : (wOff + 1) * w + (u - k₀) = pos + u := by
        have : (wOff + 1) * w = wOff * w + w := by ring
        omega
      have hlt_len : (wOff + 1) * w + (u - k₀) < (ℓ + b) * 1 := by omega
      simp only [hu0, decide_false, Bool.and_false, hge, decide_true, hu1, Bool.true_and,
        Bool.and_true, Nat.zero_add, Bool.false_xor]
      rw [Nat.add_assoc baseB wOff 1, hM (wOff + 1) hw1,
        testBit_packArrayWord hw f hw1 hu1_w]
      simp only [hlt_len, ↓reduceIte]
      rw [hglob, arrayBit]
      simp only [Nat.one_pos, ↓reduceIte, Nat.div_one, Nat.mod_one]
      dsimp only [f]
      split_ifs with hpu
      · cases B ⟨pos + u, hpu⟩ <;> rfl
      · rfl
  · simp only [hub, ↓reduceIte]
    have h1 := Nat.testBit_lt_two_pow (i := u)
      (lt_of_lt_of_le (readBitSlice_lt baseB wOff bOff b w M)
        (Nat.pow_le_pow_right Nat.two_pos (by omega : b ≤ u)))
    dsimp only [readBitSlice] at h1
    exact h1

/-! ## Structured Word-RAM Read Subprograms (`Code .exact 10`) -/

/-- First half of `addrSetupCode`: given `reg 0 = base + offset`, `reg 1 = idx`, `reg 8 = w`, and
`reg 9 = k`, computes `addr₀` (`reg 3`), `addr₁` (`reg 4`), and `bOff` (`reg 5`) in `10`
instructions while preserving `reg 0, 1, 2, 8, 9`. -/
@[expose] def offsetSetupCode : Code .exact 10 :=
  .seq (.op (.exactBin .div 3 1 8))
  (.seq (.op (.exactBin .mul 3 3 9))
  (.seq (.op (.exactBin .mod 5 1 8))
  (.seq (.op (.exactBin .mul 5 5 9))
  (.seq (.op (.exactBin .div 4 5 8))
  (.seq (.op (.exactBin .add 3 3 4))
  (.seq (.op (.exactBin .mod 5 5 8))
  (.seq (.op (.exactBin .add 3 0 3))
  (.seq (.op (.const 4 1))
        (.op (.exactBin .add 4 3 4))))))))))

/-- Second half of `addrSetupCode`: given `reg 5 = bOff`, `reg 8 = w`, and `reg 9 = k`, computes
`k₀` (`reg 6`), `mask₀ = 2 ^ k₀ - 1` (`reg 7`), and `mask₁ = 2 ^ k₁ - 1` (`reg 8`) in at most
`15` instructions without overflowing `< 2 ^ w` even when `k₀ = w`. -/
@[expose] def maskSetupCode : Code .exact 10 :=
  .seq (.op (.exactBin .sub 6 8 5))
  (.seq (.branch (.lt 9 6) (.op (.copy 6 9)) (.op (.copy 6 6)))
  (.seq (.op (.exactBin .sub 8 9 6))
  (.seq (.op (.const 9 1))
  (.seq (.op (.exactBin .shiftLeft 8 9 8))
  (.seq (.op (.exactBin .sub 8 8 9))
  (.seq (.op (.const 7 0))
        (.branch (.eq 6 7)
          (.op (.copy 7 7))
          (.seq (.op (.exactBin .sub 7 6 9))
          (.seq (.op (.exactBin .shiftLeft 7 9 7))
          (.seq (.op (.exactBin .sub 9 7 9))
                (.op (.exactBin .add 7 7 9))))))))))))

/-- Address and bit-mask setup subprogram on `Data 10`. -/
@[expose] def addrSetupCode : Code .exact 10 :=
  .seq offsetSetupCode maskSetupCode

/-- Read suffix on `Data 10` after `addrSetupCode`: loads `reg 3` and `reg 4` and combines the
low and high bit slices into `reg 2`. -/
@[expose] def readPackedFinishCode : Code .exact 10 :=
  .seq (.op (.load 9 3))
  (.seq (.op (.exactBin .shiftRight 9 9 5))
  (.seq (.op (.exactBin .and 9 9 7))
  (.seq (.op (.load 2 4))
  (.seq (.op (.const 7 0))
  (.seq (.op (.exactBin .shiftRight 2 2 7))
  (.seq (.op (.exactBin .and 2 2 8))
  (.seq (.op (.exactBin .shiftLeft 2 2 6))
        (.op (.exactBin .xor 2 9 2)))))))))

/-- Parameter-free `Code .exact 10` program reading `readPacked (base + offset) k w mem idx`
into `reg 2`, given `reg 0 = base + offset`, `reg 1 = idx`, `reg 8 = w`, `reg 9 = k`. -/
@[expose] def readPackedCode : Code .exact 10 :=
  .seq addrSetupCode readPackedFinishCode

/-- `offsetSetupCode` executes in `10` instructions. -/
theorem offsetSetupCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_idx : Fits w idx)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₁ : Data 10,
      Exec w offsetSetupCode x x₁ 10 ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base + offset ∧
      x₁.regs 1 = idx ∧
      x₁.regs 2 = x.regs 2 ∧
      x₁.regs 3 = base + offset + wordOffset k w idx ∧
      x₁.regs 4 = base + offset + wordOffset k w idx + 1 ∧
      x₁.regs 5 = bitOffset k w idx ∧
      x₁.regs 8 = w ∧
      x₁.regs 9 = k := by
  have hlt1 := wordOffset_add_one_lt_packedWords (N := N) (k := k) hw hidx
  have hfit_w : Fits w w := Nat.lt_two_pow_self
  have hfit_div_w : Fits w (idx / w) := hfit_idx.of_le (Nat.div_le_self idx w)
  have hfit_div_mul : Fits w ((idx / w) * k) :=
    (hfit_end.of_le (by omega : wordOffset k w idx ≤ base + offset + packedWords N k w)).of_le
      (Nat.le_add_right _ _)
  have hfit_mod_w : Fits w (idx % w) := hfit_w.of_le (Nat.mod_lt idx hw).le
  have hfit_mod_mul : Fits w ((idx % w) * k) := mod_mul_lt_two_pow hw hkw idx
  have hfit_mod_div : Fits w (((idx % w) * k) / w) := hfit_mod_mul.of_le (Nat.div_le_self _ _)
  have hbOff_lt := bitOffset_lt (k := k) (idx := idx) hw
  have hwo : (idx / w) * k + ((idx % w) * k) / w = wordOffset k w idx := rfl
  have hbo : ((idx % w) * k) % w = bitOffset k w idx := rfl
  unfold offsetSetupCode
  wram_exec [hbase, hr1, hr8, hr9, hwo, hbo]
  wram_simp [hbase, hr1, hr8, hr9]

/-- `addrSetupCode` executes in at most `25` instructions. -/
theorem addrSetupCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_idx : Fits w idx)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₁ : Data 10,
      ExecWithin w addrSetupCode x x₁ 25 ∧
      x₁.mem = x.mem ∧
      x₁.regs 0 = base + offset ∧
      x₁.regs 1 = idx ∧
      x₁.regs 2 = x.regs 2 ∧
      x₁.regs 3 = base + offset + wordOffset k w idx ∧
      x₁.regs 4 = base + offset + wordOffset k w idx + 1 ∧
      x₁.regs 5 = bitOffset k w idx ∧
      x₁.regs 6 = lowWidth k w idx ∧
      x₁.regs 7 = 2 ^ lowWidth k w idx - 1 ∧
      x₁.regs 8 = 2 ^ highWidth k w idx - 1 := by
  obtain ⟨s14, he_off, hmem14, hs14_0, hs14_1, hs14_2, hs14_3, hs14_4, hs14_5, hs14_8, hs14_9⟩ :=
    offsetSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 hfit_idx hfit_end
  have hbOff_lt : bitOffset k w idx < w := bitOffset_lt hw
  have hk0_le_k : lowWidth k w idx ≤ k := Nat.min_le_left _ _
  have hk1_lt_w : highWidth k w idx < w := highWidth_lt hw hkw
  have hk1 : k - lowWidth k w idx = highWidth k w idx := rfl
  have hfit_le (v : ℕ) (hv : v ≤ w) : Fits w v := Nat.lt_two_pow_self.trans_le' hv
  have hfit_pow (v : ℕ) (hv : v < w) : Fits w (2 ^ v) := Nat.pow_lt_pow_right Nat.one_lt_two hv
  have hfit_pow_sub (v : ℕ) (hv : v ≤ w) : Fits w (2 ^ v - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos hv)
  have hsum : ¬lowWidth k w idx = 0 →
      2 ^ (lowWidth k w idx - 1) + (2 ^ (lowWidth k w idx - 1) - 1) =
        2 ^ lowWidth k w idx - 1 := by
    intro h
    have : 2 ^ lowWidth k w idx = 2 ^ (lowWidth k w idx - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    have := @Nat.one_le_two_pow (lowWidth k w idx - 1)
    omega
  refine WP.exists_execWithin ?_
  unfold addrSetupCode maskSetupCode
  refine WP.seq (WP.of_execWithin he_off.within ?_)
  wram_exec -split [hs14_5, hs14_8, hfit_le]
  refine WP.cut (fun y t ↦ t ≤ 3 ∧
    y = (s14.set 6 (w - bitOffset k w idx)).set 6 (lowWidth k w idx)) ?_ ?_
  · wram_exec [hs14_9]
    · rw [lowWidth, Nat.min_eq_left hc.le]
    · rw [lowWidth, Nat.min_eq_right (by omega)]
  · rintro y t ⟨ht, rfl⟩
    wram_exec [hs14_9, hk1, hfit_le, hfit_pow, hfit_pow_sub, hsum, Nat.one_shiftLeft,
      Nat.one_le_two_pow]
    all_goals wram_simp [hs14_0, hs14_1, hs14_2, hs14_3, hs14_4, hs14_5, hmem14, hc, pow_zero]

/-- `readPackedCode` executes in at most `34` instructions, placing
`readPacked (base + offset) k w x.mem idx` into `reg 2` while preserving `reg 0`, `reg 1`, and
`x.mem`. -/
theorem readPackedCode_execWithin {base offset N k w idx : ℕ} {x : Data 10}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hx : x.Bounded w)
    (hbase : x.regs 0 = base + offset) (hr1 : x.regs 1 = idx)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = k)
    (hfit_end : Fits w (base + offset + packedWords N k w)) :
    ∃ x₂ : Data 10,
      ExecWithin w readPackedCode x x₂ 34 ∧
      x₂.mem = x.mem ∧
      x₂.regs 0 = base + offset ∧
      x₂.regs 1 = idx ∧
      x₂.regs 2 = readPacked (base + offset) k w x.mem idx := by
  obtain ⟨x₁, hex₁, hmem₁, hr0, hr1', _, hr3, hr4, hr5, hr6, hr7, hr8'⟩ :=
    addrSetupCode_execWithin hw hkw hidx hbase hr1 hr8 hr9 (hr1 ▸ hx.1 1) hfit_end
  have hsum := lowWidth_add_highWidth k w idx
  have hlow : Fits w ((x.mem (base + offset + wordOffset k w idx) >>> bitOffset k w idx) &&&
      (2 ^ lowWidth k w idx - 1)) := Fits.mono (and_mask_lt _ _) (by omega)
  have hhigh : Fits w ((x.mem (base + offset + wordOffset k w idx + 1) >>> 0) &&&
      (2 ^ highWidth k w idx - 1)) := Fits.mono (and_mask_lt _ _) (by omega)
  have hshl : Fits w (((x.mem (base + offset + wordOffset k w idx + 1) >>> 0) &&&
      (2 ^ highWidth k w idx - 1)) <<< lowWidth k w idx) :=
    shiftLeft_lt_two_pow_of_lt (and_mask_lt _ _) (by omega)
  have hshr0 : Fits w (x.mem (base + offset + wordOffset k w idx) >>> bitOffset k w idx) :=
    (hx.2 _).of_le (Nat.shiftRight_le _ _)
  have hshr1 : Fits w (x.mem (base + offset + wordOffset k w idx + 1) >>> 0) := hx.2 _
  have hread_fit : Fits w (readPacked (base + offset) k w x.mem idx) :=
    Fits.mono (readPacked_lt (base + offset) k w x.mem idx) hkw
  have hread_eq :
      ((x.mem (base + offset + wordOffset k w idx) >>> bitOffset k w idx) &&&
          (2 ^ lowWidth k w idx - 1)) ^^^
        (((x.mem (base + offset + wordOffset k w idx + 1) >>> 0) &&&
          (2 ^ highWidth k w idx - 1)) <<< lowWidth k w idx) =
        readPacked (base + offset) k w x.mem idx := rfl
  unfold readPackedCode readPackedFinishCode
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hex₁ ?_))
  wram_exec [hr3, hr4, hr5, hr6, hr7, hr8', hmem₁, hshr0, hlow, hshr1, hhigh, hshl,
    hread_eq, hread_fit]
  wram_simp [hr0, hr1', hmem₁]

/-! ## Subprogram: Reading a `b`-Bit Slice at Arbitrary Bit Position -/

/-- Address setup for `readBitsAtCode`: given `reg 0 = baseB`, `reg 1 = pos`, `reg 8 = w`,
`reg 9 = b`, computes `reg 3 = baseB + pos / w`, `reg 4 = baseB + pos / w + 1`, and
`reg 5 = pos % w` in `5` exact instructions while preserving `reg 0, 1, 2, 8, 9`. -/
def bitSliceAddrCode : Code .exact 10 :=
  .seq (.op (.exactBin .div 3 1 8))
  (.seq (.op (.exactBin .add 3 0 3))
  (.seq (.op (.exactBin .mod 5 1 8))
  (.seq (.op (.const 4 1))
        (.op (.exactBin .add 4 3 4)))))

/-- Reads a `b`-bit slice starting at bit position `pos` (`reg 1`) from the raw bitvector at
`baseB` (`reg 0`) with word width `w` (`reg 8`) and slice width `b` (`reg 9`) into `reg 2`,
reusing `maskSetupCode` and `readPackedFinishCode`. -/
def readBitsAtCode : Code .exact 10 :=
  .seq bitSliceAddrCode (.seq maskSetupCode readPackedFinishCode)

/-- `readBitsAtCode` executes in at most `29` instructions, returning
`readBitSlice baseB (pos / w) (pos % w) b w x.mem` in `reg 2` while preserving `x.mem`, `reg 0`,
and `reg 1`. -/
theorem readBitsAtCode_execWithin {baseB ℓ b w pos : ℕ} {x : Data 10}
    (hw : 0 < w) (hb1 : 1 ≤ b) (hbw : b ≤ w) (hpos : pos ≤ ℓ)
    (hx : x.Bounded w)
    (hr0 : x.regs 0 = baseB) (hr1 : x.regs 1 = pos)
    (hr8 : x.regs 8 = w) (hr9 : x.regs 9 = b)
    (hfit_end : Fits w (baseB + packedWords (ℓ + b) 1 w)) :
    ∃ x₂ : Data 10,
      ExecWithin w readBitsAtCode x x₂ 29 ∧
      x₂.mem = x.mem ∧
      x₂.regs 0 = baseB ∧
      x₂.regs 1 = pos ∧
      x₂.regs 2 = readBitSlice baseB (pos / w) (pos % w) b w x.mem := by
  have hlt1 : pos / w + 1 < packedWords (ℓ + b) 1 w := by
    have h1 := wordOffset_add_one_lt_packedWords (N := ℓ + b) (k := 1) (idx := pos) hw (by omega)
    rw [wordOffset_eq_mul_div hw, Nat.mul_one] at h1
    exact h1
  have hfit_w : Fits w w := Nat.lt_two_pow_self
  have hfit_1 : Fits w 1 := Fits.mono (show Fits 1 1 by decide) hw
  have hfit_pos : Fits w pos := hr1 ▸ hx.1 1
  have hfit_div : Fits w (pos / w) := hfit_pos.of_le (Nat.div_le_self pos w)
  have hfit_mod : Fits w (pos % w) := hfit_w.of_le (Nat.mod_lt pos hw).le
  have hfit_a0 : Fits w (baseB + pos / w) := hfit_end.of_le (by omega)
  have hfit_a1 : Fits w (baseB + pos / w + 1) := hfit_end.of_le (by omega)
  have hbOff_lt : pos % w < w := Nat.mod_lt pos hw
  set k₀ := min b (w - pos % w)
  set k₁ := b - k₀
  have hk0_le_b : k₀ ≤ b := Nat.min_le_left _ _
  have hk1_lt_w : k₁ < w := by omega
  have hfit_le (v : ℕ) (hv : v ≤ w) : Fits w v := Nat.lt_two_pow_self.trans_le' hv
  have hfit_pow (v : ℕ) (hv : v < w) : Fits w (2 ^ v) := Nat.pow_lt_pow_right one_lt_two hv
  have hfit_pow_sub (v : ℕ) (hv : v ≤ w) : Fits w (2 ^ v - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos hv)
  have hsum_mask : ¬ k₀ = 0 → 2 ^ (k₀ - 1) + (2 ^ (k₀ - 1) - 1) = 2 ^ k₀ - 1 := by
    intro h
    have : 2 ^ k₀ = 2 ^ (k₀ - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    have := @Nat.one_le_two_pow (k₀ - 1)
    omega
  -- Step 1: `bitSliceAddrCode` (5 instructions)
  have hstep1 : ∃ s1 : Data 10,
      ExecWithin w bitSliceAddrCode x s1 5 ∧
      s1.mem = x.mem ∧ s1.regs 0 = baseB ∧ s1.regs 1 = pos ∧
      s1.regs 3 = baseB + pos / w ∧ s1.regs 4 = baseB + pos / w + 1 ∧
      s1.regs 5 = pos % w ∧ s1.regs 8 = w ∧ s1.regs 9 = b := by
    refine WP.exists_execWithin ?_
    unfold bitSliceAddrCode
    wram_exec [hr0, hr1, hr8, hr9, hfit_div, hfit_mod, hfit_1, hfit_a0, hfit_a1]
    wram_simp [hr0, hr1, hr8, hr9]
  obtain ⟨s1, he1, hm1, hs0, hs1, hs3, hs4, hs5, hs8, hs9⟩ := hstep1
  -- Step 2: `maskSetupCode` (≤ 15 instructions)
  have hstep2 : ∃ s2 : Data 10,
      ExecWithin w maskSetupCode s1 s2 15 ∧
      s2.mem = x.mem ∧ s2.regs 0 = baseB ∧ s2.regs 1 = pos ∧
      s2.regs 3 = baseB + pos / w ∧ s2.regs 4 = baseB + pos / w + 1 ∧
      s2.regs 5 = pos % w ∧ s2.regs 6 = k₀ ∧
      s2.regs 7 = 2 ^ k₀ - 1 ∧ s2.regs 8 = 2 ^ k₁ - 1 := by
    refine WP.exists_execWithin ?_
    unfold maskSetupCode
    wram_exec -split [hs5, hs8, hfit_le]
    refine WP.cut (fun y t ↦ t ≤ 3 ∧ y = (s1.set 6 (w - pos % w)).set 6 k₀) ?_ ?_
    · wram_exec [hs9]
      · dsimp only [k₀]; rw [Nat.min_eq_left hc.le]
      · dsimp only [k₀]; rw [Nat.min_eq_right (by omega)]
    · rintro y t ⟨ht, rfl⟩
      have hk1 : b - k₀ = k₁ := rfl
      wram_exec [hs9, hk1, hfit_le, hfit_pow, hfit_pow_sub, hsum_mask, Nat.one_shiftLeft,
        Nat.one_le_two_pow]
      wram_simp [hs0, hs1, hs3, hs4, hs5, hm1]
  obtain ⟨s2, he2, hm2, ht0, ht1, ht3, ht4, ht5, ht6, ht7, ht8⟩ := hstep2
  -- Step 3: `readPackedFinishCode` (≤ 9 instructions)
  have hlow : Fits w ((x.mem (baseB + pos / w) >>> (pos % w)) &&& (2 ^ k₀ - 1)) :=
    Fits.mono (and_mask_lt _ _) (by omega)
  have hhigh : Fits w ((x.mem (baseB + pos / w + 1) >>> 0) &&& (2 ^ k₁ - 1)) :=
    Fits.mono (and_mask_lt _ _) (by omega)
  have hshl : Fits w (((x.mem (baseB + pos / w + 1) >>> 0) &&& (2 ^ k₁ - 1)) <<< k₀) :=
    shiftLeft_lt_two_pow_of_lt (and_mask_lt _ _) (by omega)
  have hshr0 : Fits w (x.mem (baseB + pos / w) >>> (pos % w)) :=
    (hx.2 _).of_le (Nat.shiftRight_le _ _)
  have hshr1 : Fits w (x.mem (baseB + pos / w + 1) >>> 0) := hx.2 _
  have hread_fit : Fits w (readBitSlice baseB (pos / w) (pos % w) b w x.mem) :=
    Fits.mono (readBitSlice_lt baseB (pos / w) (pos % w) b w x.mem) hbw
  have hread_eq :
      ((x.mem (baseB + pos / w) >>> (pos % w)) &&& (2 ^ k₀ - 1)) ^^^
        (((x.mem (baseB + pos / w + 1) >>> 0) &&& (2 ^ k₁ - 1)) <<< k₀) =
        readBitSlice baseB (pos / w) (pos % w) b w x.mem := rfl
  refine WP.exists_execWithin ?_
  unfold readBitsAtCode
  refine WP.seq (WP.of_execWithin he1 (WP.seq (WP.of_execWithin he2 ?_)))
  unfold readPackedFinishCode
  wram_exec [ht3, ht4, ht5, ht6, ht7, ht8, hm2, hshr0, hlow, hshr1, hhigh, hshl,
    hread_eq, hread_fit]
  wram_simp [ht0, ht1, hm2]

end Papers.arxiv_2310_19702
