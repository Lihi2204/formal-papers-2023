module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Packed Word-RAM Memory Primitives and Binary `rank` / `select` Specs

This module builds genuine bit-packed storage inside `Cslib.WordRAM` (`Basis.standard`) and
proves a worst-case $O(1)$-time `Cslib.WordRAM.Code .standard` bit-field extractor together with
combinatorial specifications of binary `rank1`, `rank0`, and `select1`:

1. **Bit-level field extraction (`readBitsCode`)**: extracting any `len`-bit field (`1 ≤ len < w`)
   from a bitstring `bits : List Bool` packed into `wordCount w bits.length = ⌈bits.length / w⌉`
   machine words in at most `18` Word-RAM instructions.
2. **Binary `rank1`, `rank0`, `select1`**: pure specifications and uniqueness/characterization
   theorems used by Jacobson rank (`BinaryRank`), Clark select (`BinarySelect`), and GMR'06.

## Main definitions

* `Papers.arxiv_2311_02427.natToBits`, `bitsToNat`, `encodeArray`: little-endian bit-packing
  of natural numbers and fixed-width arrays.
* `Papers.arxiv_2311_02427.wordCount`, `BitsAt`, `packBitsMem`: packing `bits : List Bool` into
  `⌈bits.length / w⌉` words of `Cslib.WordRAM` memory.
* `Papers.arxiv_2311_02427.readBitsCode`: fixed `Cslib.WordRAM.Code .standard 10` subroutine
  reading arbitrary bit-aligned fields in `≤ 18` instructions.
* `Papers.arxiv_2311_02427.bitRank1`, `bitRank0`, `bitSelect1`, `bitWidth`: binary rank/select
  specifications and bit-width helpers.

## Main results

* `Papers.arxiv_2311_02427.readBitsCode_exec`: `readBitsCode` extracts
  `bitsToNat ((bits.drop pos).take len)` within `18` Word-RAM instructions without modifying
  memory.
* `Papers.arxiv_2311_02427.bitSelect1_spec`, `bitSelect1_eq_of_rank`, `bitRank0_add_bitRank1`:
  exact characterization of binary `select1` and `rank0`.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Little-Endian Bit Packing (`natToBits`, `bitsToNat`, `encodeArray`) -/

/-- Little-endian `width`-bit encoding of a natural number `x`. -/
def natToBits (width x : ℕ) : List Bool :=
  List.ofFn fun i : Fin width ↦ x.testBit i.val

/-- Length of `natToBits width x` is `width`. -/
@[simp]
theorem length_natToBits (width x : ℕ) : (natToBits width x).length = width := by
  simp [natToBits]

/-- Little-endian decoding of a bit list into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` of the empty list is `0`. -/
@[simp]
theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl

/-- `bitsToNat` on `cons`. -/
@[simp]
theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

/-- `bitsToNat bs` is strictly less than `2 ^ bs.length`. -/
theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- `bitsToNat` on list concatenation. -/
theorem bitsToNat_append (a b : List Bool) :
    bitsToNat (a ++ b) = bitsToNat a + 2 ^ a.length * bitsToNat b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, bitsToNat_cons, ih, List.length_cons, pow_succ]
    ring

/-- Splitting `bitsToNat` at position `k`: `bitsToNat bs = bitsToNat (bs.take k) +
2 ^ (bs.take k).length * bitsToNat (bs.drop k)`. -/
theorem bitsToNat_take_add_drop (bs : List Bool) (k : ℕ) :
    bitsToNat bs = bitsToNat (bs.take k) + 2 ^ (bs.take k).length * bitsToNat (bs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  exact bitsToNat_append _ _

/-- Right-shifting `bitsToNat bs` by `k` drops the first `k` bits. -/
theorem bitsToNat_div_two_pow (bs : List Bool) (k : ℕ) :
    bitsToNat bs / 2 ^ k = bitsToNat (bs.drop k) := by
  by_cases hk : k ≤ bs.length
  · rw [bitsToNat_take_add_drop bs k]
    have hlen : (bs.take k).length = k := List.length_take_of_le hk
    rw [hlen, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt (by simpa [hlen] using bitsToNat_lt_two_pow (bs.take k)), Nat.zero_add]
  · have hdrop : bs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, bitsToNat_nil]
    apply Nat.div_eq_of_lt
    exact lt_of_lt_of_le (bitsToNat_lt_two_pow bs) (Nat.pow_le_pow_right (by omega) (by omega))

/-- Taking `bitsToNat bs % 2 ^ k` keeps the first `k` bits. -/
theorem bitsToNat_mod_two_pow (bs : List Bool) (k : ℕ) :
    bitsToNat bs % 2 ^ k = bitsToNat (bs.take k) := by
  by_cases hk : k ≤ bs.length
  · rw [bitsToNat_take_add_drop bs k]
    have hlen : (bs.take k).length = k := List.length_take_of_le hk
    rw [hlen, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by simpa [hlen] using bitsToNat_lt_two_pow (bs.take k))]
  · have htake : bs.take k = bs := List.take_of_length_le (by omega)
    rw [htake]
    exact Nat.mod_eq_of_lt
      (lt_of_lt_of_le (bitsToNat_lt_two_pow bs) (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Decoding `natToBits width x` recovers `x % 2 ^ width`. -/
theorem bitsToNat_natToBits (width x : ℕ) :
    bitsToNat (natToBits width x) = x % 2 ^ width := by
  induction width generalizing x with
  | zero => simp [natToBits, bitsToNat_nil, Nat.mod_one]
  | succ width ih =>
    have hof : natToBits (width + 1) x =
        x.testBit 0 :: natToBits width (x / 2) := by
      simp only [natToBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      rw [Nat.testBit_succ]
    rw [hof, bitsToNat_cons, ih (x / 2)]
    have hbit : (if x.testBit 0 then 1 else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [hbit, pow_succ']
    have hdiv1 := Nat.div_add_mod x 2
    have hdiv2 := Nat.div_add_mod (x / 2) (2 ^ width)
    have hlt1 : x % 2 < 2 := Nat.mod_lt x (by omega)
    have hlt2 : x / 2 % 2 ^ width < 2 ^ width := Nat.mod_lt _ (Nat.two_pow_pos width)
    have hlt : x % 2 + 2 * (x / 2 % 2 ^ width) < 2 * 2 ^ width := by omega
    have hdecomp : x = 2 * 2 ^ width * (x / 2 / 2 ^ width) +
        (x % 2 + 2 * (x / 2 % 2 ^ width)) := by linarith
    conv_rhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Decoding `natToBits width x` recovers `x` when `x < 2 ^ width`. -/
theorem bitsToNat_natToBits_of_lt {width x : ℕ} (hx : x < 2 ^ width) :
    bitsToNat (natToBits width x) = x := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hx]

/-- Pack a list of unsigned integers into a contiguous bitstring using `width` bits per entry. -/
def encodeArray (width : ℕ) (xs : List ℕ) : List Bool :=
  xs.flatMap (natToBits width)

/-- Length of `encodeArray width xs` is `xs.length * width`. -/
@[simp]
theorem length_encodeArray (width : ℕ) (xs : List ℕ) :
    (encodeArray width xs).length = xs.length * width := by
  induction xs with
  | nil => simp [encodeArray]
  | cons x xs ih =>
    simp only [encodeArray, List.flatMap_cons, List.length_append, length_natToBits,
      List.length_cons] at ih ⊢
    rw [ih]; ring

/-- Extracting entry `i` from `encodeArray width xs` returns `xs[i] % 2 ^ width`. -/
theorem bitsToNat_slice_encodeArray (width : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    bitsToNat (((encodeArray width xs).drop (i * width)).take width) = xs[i] % 2 ^ width := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, encodeArray, List.flatMap_cons,
        List.getElem_cons_zero]
      rw [List.take_left' (length_natToBits width x), bitsToNat_natToBits]
    | succ i =>
      simp only [encodeArray, List.flatMap_cons, List.getElem_cons_succ]
      have hdrop : ((natToBits width x ++ xs.flatMap (natToBits width)).drop
          ((i + 1) * width)) = (xs.flatMap (natToBits width)).drop (i * width) := by
        rw [List.drop_append, length_natToBits]
        have hle : width ≤ (i + 1) * width := by nlinarith
        rw [List.drop_eq_nil_of_le (by rw [length_natToBits]; exact hle), List.nil_append]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      rw [hdrop]
      exact ih i (by simpa using hi)

/-- Extracting slice `[pre.length + pos, pre.length + pos + len)` from `pre ++ mid ++ suf`
when `pos + len ≤ mid.length` equals extracting `[pos, pos + len)` from `mid`. -/
theorem slice_append_middle (pre mid suf : List Bool) {pos len : ℕ}
    (h : pos + len ≤ mid.length) :
    (((pre ++ mid ++ suf).drop (pre.length + pos)).take len) = (mid.drop pos).take len := by
  rw [List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append]
  have h1 : (mid.drop pos ++ suf.drop (pos - mid.length)).take len = (mid.drop pos).take len := by
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact h1

/-! ### Bit-Packed `Cslib.WordRAM` Memory Layout & `readBitsCode` -/

/-- Number of `w`-bit machine words needed to store `nBits` bits: `⌈nBits / w⌉`. -/
def wordCount (w nBits : ℕ) : ℕ :=
  (nBits + w - 1) / w

/-- Definition lemma for `wordCount`. -/
theorem wordCount_eq (w nBits : ℕ) : wordCount w nBits = (nBits + w - 1) / w := by rfl

/-- `wordCount w nBits * w ≤ nBits + w` whenever `1 ≤ w`. -/
theorem wordCount_mul_le {w nBits : ℕ} (hw : 1 ≤ w) :
    wordCount w nBits * w ≤ nBits + w := by
  dsimp only [wordCount]
  have h1 := Nat.div_mul_le_self (nBits + w - 1) w
  omega

/-- `wordCount w nBits ≤ nBits + 1` whenever `1 ≤ w`. -/
theorem wordCount_le {w nBits : ℕ} (hw : 1 ≤ w) :
    wordCount w nBits ≤ nBits + 1 := by
  rw [wordCount_eq, Nat.div_le_iff_le_mul_add_pred hw]
  have h1 : nBits ≤ w * nBits := Nat.le_mul_of_pos_left nBits hw
  have h2 : w * (nBits + 1) = w * nBits + w := by ring
  omega

/-- Memory predicate: `mem` stores `bits : List Bool` packed into `wordCount w bits.length`
contiguous `w`-bit words starting at address `base`. -/
def BitsAt (base w : ℕ) (bits : List Bool) (mem : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, q < wordCount w bits.length →
    mem (base + q) = bitsToNat ((bits.drop (q * w)).take w)

/-- Unfolding characterization of `BitsAt`. -/
theorem bitsAt_iff {base w : ℕ} {bits : List Bool} {mem : ℕ → ℕ} :
    BitsAt base w bits mem ↔
      ∀ q : ℕ, q < wordCount w bits.length →
        mem (base + q) = bitsToNat ((bits.drop (q * w)).take w) := by rfl

/-- Explicit word-packing function realizing `BitsAt base w bits`. -/
def packBitsMem (base w : ℕ) (bits : List Bool) (mem : ℕ → ℕ) : ℕ → ℕ :=
  fun a ↦
    if base ≤ a ∧ a < base + wordCount w bits.length then
      bitsToNat ((bits.drop ((a - base) * w)).take w)
    else mem a

/-- `packBitsMem` leaves addresses outside `[base, base + wordCount w bits.length)` unchanged. -/
theorem packBitsMem_eq_of_outside {base w a : ℕ} (bits : List Bool) (mem : ℕ → ℕ)
    (hout : a < base ∨ base + wordCount w bits.length ≤ a) :
    packBitsMem base w bits mem a = mem a := by
  dsimp only [packBitsMem]
  split_ifs with h
  · exfalso; omega
  · rfl

/-- `packBitsMem` satisfies `BitsAt`. -/
theorem bitsAt_packBitsMem (base w : ℕ) (bits : List Bool) (mem : ℕ → ℕ) :
    BitsAt base w bits (packBitsMem base w bits mem) := by
  intro q hq
  dsimp only [packBitsMem]
  split_ifs with h
  · simp
  · exfalso; apply h; omega

/-- Every packed word in `packBitsMem` fits in `w` bits. -/
theorem packBitsMem_lt_two_pow {base w : ℕ} (bits : List Bool) {mem : ℕ → ℕ}
    (hmem : ∀ a, mem a < 2 ^ w) (a : ℕ) :
    packBitsMem base w bits mem a < 2 ^ w := by
  dsimp only [packBitsMem]
  split_ifs
  · exact lt_of_lt_of_le (bitsToNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  · exact hmem a

/-- Bit-slice reconstruction across two adjacent `w`-bit words. -/
private lemma bitsToNat_slice_eq_two_words {w pos len : ℕ} {bits : List Bool}
    (hw : 1 ≤ w) (hlen : len ≤ w) (hbound : pos + len ≤ bits.length) :
    let q := pos / w
    let r := pos % w
    let w0 := bitsToNat ((bits.drop (q * w)).take w)
    let w1 := bitsToNat ((bits.drop ((q + 1) * w)).take w)
    bitsToNat ((bits.drop pos).take len) =
      if w < r + len then
        (w0 >>> r) + ((w1 % (1 <<< (len - (w - r)))) <<< (w - r))
      else
        (w0 >>> r) % (1 <<< len) := by
  dsimp only
  set q := pos / w
  set r := pos % w
  have hpos_eq : pos = q * w + r := by
    dsimp only [q, r]
    linarith [Nat.div_add_mod pos w, Nat.mul_comm w (pos / w)]
  have hr_lt : r < w := Nat.mod_lt pos (by omega)
  have hw0_shr : bitsToNat ((bits.drop (q * w)).take w) >>> r =
      bitsToNat (((bits.drop (q * w)).take w).drop r) := by
    rw [Nat.shiftRight_eq_div_pow, bitsToNat_div_two_pow]
  have hdrop_take : ((bits.drop (q * w)).take w).drop r =
      (bits.drop pos).take (w - r) := by
    rw [List.drop_take, List.drop_drop, ← hpos_eq]
  rw [hw0_shr, hdrop_take]
  split_ifs with hcross
  · -- Crosses word boundary: `r + len > w`, so `k = w - r < len` and `need = len - k ≤ w`.
    set k := w - r
    set need := len - k
    have hk_le : k ≤ len := by omega
    have hneed_le : need ≤ w := by omega
    have hlen_eq : k + need = len := by omega
    have hq1 : pos + k = (q + 1) * w := by
      have : (q + 1) * w = q * w + w := by ring
      omega
    have hshl1 : 1 <<< need = 2 ^ need := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hshl1, bitsToNat_mod_two_pow, List.take_take, Nat.min_eq_left hneed_le,
      Nat.shiftLeft_eq]
    have hsplit_slice : (bits.drop pos).take len =
        (bits.drop pos).take k ++ (bits.drop (pos + k)).take need := by
      rw [← hlen_eq, List.take_add, List.drop_drop]
    rw [hsplit_slice, bitsToNat_append, hq1]
    have hlen_k : ((bits.drop pos).take k).length = k := by
      rw [List.length_take, List.length_drop]; omega
    rw [hlen_k, Nat.mul_comm]
  · -- Contained inside word `q`: `r + len ≤ w`, so `len ≤ w - r`.
    have hle : len ≤ w - r := by omega
    have hshl : 1 <<< len = 2 ^ len := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hshl, bitsToNat_mod_two_pow, List.take_take, Nat.min_eq_left hle]

/- Register indices for the `readBitsCode` subroutine (`Fin 10`). -/
namespace ReadBitsReg
/-- Base word address register. -/
abbrev base : Fin 10 := 0
/-- Bit offset register. -/
abbrev pos : Fin 10 := 1
/-- Field bit-width register (`1 ≤ len < w`). -/
abbrev len : Fin 10 := 2
/-- Output register receiving the extracted `len`-bit unsigned integer. -/
abbrev out : Fin 10 := 3
/-- Scratch register holding machine word width `w`. -/
abbrev rw : Fin 10 := 4
/-- Scratch register 1. -/
abbrev t1 : Fin 10 := 5
/-- Scratch register 2. -/
abbrev t2 : Fin 10 := 6
/-- Scratch register 3. -/
abbrev t3 : Fin 10 := 7
/-- Scratch register 4. -/
abbrev t4 : Fin 10 := 8
/-- Constant `1` register. -/
abbrev one : Fin 10 := 9
end ReadBitsReg

/-- Fixed `Cslib.WordRAM` subroutine extracting a `len`-bit unsigned integer (`1 ≤ len < w`)
starting at bit offset `pos` from a bit-packed memory region at word address `base`. -/
def readBitsCode : Code .standard 10 :=
  open ReadBitsReg in
  ram[
    rw ← width%;
    one ← #1;
    t1 ← pos / rw;
    t2 ← pos % rw;
    t3 ← base + t1;
    t4 ← *t3;
    out ← t4 >>> t2;
    t1 ← t2 + len;
    if rw < t1 then [
      t4 ← rw - t2;
      t1 ← len - t4;
      t3 ← t3 + one;
      t2 ← *t3;
      t3 ← one <<< t1;
      t2 ← t2 % t3;
      t2 ← t2 <<< t4;
      out ← out + t2
    ] else [
      t3 ← one <<< len;
      out ← out % t3
    ]
  ]

/-- `readBitsCode` executes in at most `18` Word-RAM instructions, preserves memory and input
registers (`base`, `pos`, `len`), and writes `bitsToNat ((bits.drop pos).take len)` to `out`. -/
theorem readBitsCode_exec {w base pos len : ℕ} {bits : List Bool} {x : Data 10}
    (hw : 2 ≤ w) (hlen_pos : 1 ≤ len) (hlen_lt : len < w)
    (hbound : pos + len ≤ bits.length)
    (hbits : BitsAt base w bits x.mem)
    (hfit_addr : Fits w (base + wordCount w bits.length))
    (hfit_pos : Fits w (pos + len))
    (hbase : x.regs ReadBitsReg.base = base)
    (hpos : x.regs ReadBitsReg.pos = pos)
    (hlen : x.regs ReadBitsReg.len = len) :
    ∃ y, ExecWithin w readBitsCode x y 18 ∧
      y.regs ReadBitsReg.out = bitsToNat ((bits.drop pos).take len) ∧
      y.regs ReadBitsReg.base = base ∧
      y.regs ReadBitsReg.pos = pos ∧
      y.regs ReadBitsReg.len = len ∧
      y.mem = x.mem := by
  have hw_pos : 0 < w := by omega
  have hfit_w : Fits w w := by
    change w < 2 ^ w
    exact Nat.lt_two_pow_self
  have hfit_one : Fits w 1 := by
    change 1 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  set q := pos / w
  set r := pos % w
  have hr_lt : r < w := Nat.mod_lt pos hw_pos
  have hq_lt : q < wordCount w bits.length := by
    dsimp only [wordCount]
    have h1 : q * w ≤ pos := Nat.div_mul_le_self pos w
    have h2 : pos + 1 ≤ bits.length := by omega
    have h3 : (q + 1) * w ≤ bits.length + w - 1 := by
      have : (q + 1) * w = q * w + w := by ring
      omega
    have h4 := Nat.div_le_div_right (c := w) h3
    rw [Nat.mul_div_cancel _ hw_pos] at h4
    omega
  have hfit_q : Fits w q := by
    have : q ≤ pos := Nat.div_le_self pos w
    have : pos < 2 ^ w := by change pos + len < 2 ^ w at hfit_pos; omega
    change q < 2 ^ w; omega
  have hfit_r : Fits w r := by
    change r < 2 ^ w
    exact lt_trans hr_lt Nat.lt_two_pow_self
  have hfit_addr0 : Fits w (base + q) := by
    change base + wordCount w bits.length < 2 ^ w at hfit_addr
    change base + q < 2 ^ w; omega
  have hmem0 : x.mem (base + q) = bitsToNat ((bits.drop (q * w)).take w) := hbits q hq_lt
  have hfit_shr : Fits w (x.mem (base + q) >>> r) := by
    rw [hmem0, Nat.shiftRight_eq_div_pow]
    change bitsToNat ((bits.drop (q * w)).take w) / 2 ^ r < 2 ^ w
    have hlt := bitsToNat_lt_two_pow ((bits.drop (q * w)).take w)
    have hle : ((bits.drop (q * w)).take w).length ≤ w := List.length_take_le _ _
    have h2 : bitsToNat ((bits.drop (q * w)).take w) < 2 ^ w :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle)
    exact lt_of_le_of_lt (Nat.div_le_self _ _) h2
  have hfit_rlen : Fits w (r + len) := by
    have h2w : r + len < 2 * w := by omega
    have hpow : 2 * w ≤ 2 ^ w := by
      clear * - hw
      induction hw with
      | refl => norm_num
      | @step k hk ih =>
        have hk2 : 2 ≤ k := hk
        rw [pow_succ]; omega
    change r + len < 2 ^ w; omega
  have hfit_q' : Fits w (pos / w) := hfit_q
  have hfit_r' : Fits w (pos % w) := hfit_r
  have hfit_addr0' : Fits w (base + pos / w) := hfit_addr0
  have hfit_shr' : Fits w (x.mem (base + pos / w) >>> (pos % w)) := hfit_shr
  have hfit_rlen' : Fits w (pos % w + len) := hfit_rlen
  have hres_eq := bitsToNat_slice_eq_two_words (w := w) (pos := pos) (len := len) (bits := bits)
    (by omega) hlen_lt.le hbound
  dsimp only at hres_eq
  refine WP.exists_execWithin ?_
  unfold readBitsCode
  wram_exec [hbase, hpos, hlen, hfit_w, hfit_one, hfit_q', hfit_r', hfit_addr0', hfit_shr',
    hfit_rlen']
  · -- Cross-boundary postcondition (`hc : w < pos % w + len`)
    wram_simp [hbase, hpos, hlen]
    have hq1_lt : q + 1 < wordCount w bits.length := by
      dsimp only [wordCount]
      have hpos_eq : pos = q * w + r := by
        dsimp only [q, r]; linarith [Nat.div_add_mod pos w, Nat.mul_comm w (pos / w)]
      have h1 : (q + 2) * w ≤ bits.length + w - 1 := by
        have : (q + 2) * w = q * w + 2 * w := by ring
        omega
      have h2 := Nat.div_le_div_right (c := w) h1
      rw [Nat.mul_div_cancel _ hw_pos] at h2
      omega
    have hmem1 : x.mem (base + pos / w + 1) = bitsToNat ((bits.drop ((q + 1) * w)).take w) := by
      rw [Nat.add_assoc]; exact hbits (q + 1) hq1_lt
    rw [hmem0, hmem1]
    simp only [hc, ↓reduceIte] at hres_eq
    exact hres_eq.symm
  · -- Same-word postcondition (`hc : ¬ w < pos % w + len`)
    wram_simp [hbase, hpos, hlen]
    rw [hmem0]
    simp only [hc, ↓reduceIte] at hres_eq
    exact hres_eq.symm
  · -- `Fits w (1 <<< (len - (w - pos % w)))`
    rw [Nat.shiftLeft_eq, one_mul]
    change 2 ^ (len - (w - pos % w)) < 2 ^ w
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · -- `Fits w (x.mem (base + pos / w + 1) % (1 <<< (len - (w - pos % w))))`
    rw [Nat.shiftLeft_eq, one_mul]
    change x.mem (base + pos / w + 1) % 2 ^ (len - (w - pos % w)) < 2 ^ w
    exact lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_lt_pow_right (by omega) (by omega))
  · -- `Fits w ((x.mem (base + pos / w + 1) % (1 <<< (len - (w - pos % w)))) <<< (w - pos % w))`
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    change (x.mem (base + pos / w + 1) % 2 ^ (len - (w - pos % w))) * 2 ^ (w - pos % w) < 2 ^ w
    have h1 : x.mem (base + pos / w + 1) % 2 ^ (len - (w - pos % w)) <
        2 ^ (len - (w - pos % w)) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : (x.mem (base + pos / w + 1) % 2 ^ (len - (w - pos % w))) * 2 ^ (w - pos % w) <
        2 ^ (len - (w - pos % w)) * 2 ^ (w - pos % w) :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    rw [← pow_add] at h2
    have h3 : len - (w - pos % w) + (w - pos % w) = len := by omega
    rw [h3] at h2
    exact lt_trans h2 (Nat.pow_lt_pow_right (by omega) hlen_lt)
  · -- `Fits w (sum)`
    have hq1_lt : q + 1 < wordCount w bits.length := by
      dsimp only [wordCount]
      have hpos_eq : pos = q * w + r := by
        dsimp only [q, r]; linarith [Nat.div_add_mod pos w, Nat.mul_comm w (pos / w)]
      have h1 : (q + 2) * w ≤ bits.length + w - 1 := by
        have : (q + 2) * w = q * w + 2 * w := by ring
        omega
      have h2 := Nat.div_le_div_right (c := w) h1
      rw [Nat.mul_div_cancel _ hw_pos] at h2
      omega
    have hmem1 : x.mem (base + pos / w + 1) = bitsToNat ((bits.drop ((q + 1) * w)).take w) := by
      rw [Nat.add_assoc]; exact hbits (q + 1) hq1_lt
    change (x.mem (base + pos / w) >>> (pos % w)) +
        ((x.mem (base + pos / w + 1) % (1 <<< (len - (w - pos % w)))) <<< (w - pos % w)) < 2 ^ w
    rw [hmem0, hmem1]
    simp only [hc, ↓reduceIte] at hres_eq
    rw [← hres_eq]
    exact lt_of_lt_of_le (bitsToNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) ((List.length_take_le _ _).trans hlen_lt.le))
  · -- `Fits w (1 <<< len)`
    rw [Nat.shiftLeft_eq, one_mul]
    change 2 ^ len < 2 ^ w
    exact Nat.pow_lt_pow_right (by omega) hlen_lt

/-! ### Binary `rank1` and `select1` Specifications -/

/-- Number of `true` bits in the prefix `B.take i` (1-based `rank_1(i, B)`). -/
def bitRank1 (B : List Bool) (i : ℕ) : ℕ :=
  (B.take i).count true

/-- Formula lemma for `bitRank1`. -/
theorem bitRank1_eq (B : List Bool) (i : ℕ) : bitRank1 B i = (B.take i).count true := by rfl

/-- `bitRank1 B 0 = 0`. -/
@[simp]
theorem bitRank1_zero (B : List Bool) : bitRank1 B 0 = 0 := by rfl

/-- `bitRank1 B i ≤ i`. -/
theorem bitRank1_le (B : List Bool) (i : ℕ) : bitRank1 B i ≤ i := by
  dsimp only [bitRank1]
  exact (List.count_le_length).trans (List.length_take_le _ _)

/-- `bitRank1 B` is monotone in `i`. -/
theorem bitRank1_mono (B : List Bool) {i j : ℕ} (hij : i ≤ j) :
    bitRank1 B i ≤ bitRank1 B j := by
  dsimp only [bitRank1]
  have h : B.take j = B.take i ++ (B.drop i).take (j - i) := by
    have h1 : j = i + (j - i) := by omega
    conv_lhs => rw [h1, List.take_add]
  rw [h, List.count_append]
  omega

/-- Additive decomposition of `bitRank1` across prefix/block boundaries. -/
theorem bitRank1_add (B : List Bool) (a b : ℕ) :
    bitRank1 B (a + b) = bitRank1 B a + ((B.drop a).take b).count true := by
  dsimp only [bitRank1]
  rw [List.take_add, List.count_append]

/-- List of 0-based positions of all `true` bits in `B`, in strictly increasing order. -/
def onesPositions (B : List Bool) : List ℕ :=
  (List.range B.length).filter fun idx ↦ B.getD idx false

/-- Length of `onesPositions B` equals `B.count true`. -/
theorem length_onesPositions (B : List Bool) :
    (onesPositions B).length = B.count true := by
  induction B with
  | nil => simp [onesPositions]
  | cons b bs ih =>
    have hcons : onesPositions (b :: bs) =
        (if b then [0] else []) ++ (onesPositions bs).map (· + 1) := by
      simp only [onesPositions, List.length_cons, List.range_succ_eq_map, List.filter_cons,
        List.getD_cons_zero, List.filter_map, Function.comp_def]
      have hfn : (fun x ↦ (b :: bs).getD (x + 1) false) = fun x ↦ bs.getD x false := by
        funext x; simp
      rw [hfn]
      cases b <;> simp
    rw [hcons, List.length_append, List.length_map, ih, List.count_cons]
    cases b <;> simp [Nat.add_comm]

/-- 0-based position of the `k`-th `true` bit in `B` (0-indexed `k < B.count true`), or `B.length`
if `k ≥ B.count true`. -/
def bitSelect1 (B : List Bool) (k : ℕ) : ℕ :=
  (onesPositions B).getD k B.length

/-- Formula lemma for `bitSelect1`. -/
theorem bitSelect1_eq (B : List Bool) (k : ℕ) :
    bitSelect1 B k = (onesPositions B).getD k B.length := by rfl

/-- Sum of `List.replicate n c` in `ℕ` equals `n * c`. -/
theorem sum_replicate_nat (n c : ℕ) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Every entry of `onesPositions B` is `< B.length` and has `B[pos] = true`. -/
theorem mem_onesPositions_iff {B : List Bool} {p : ℕ} :
    p ∈ onesPositions B ↔ p < B.length ∧ B.getD p false = true := by
  simp [onesPositions]

/-- `onesPositions B` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_onesPositions (B : List Bool) :
    (onesPositions B).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- `bitSelect1 B k` has `bitRank1 B (bitSelect1 B k) = k` and `B[bitSelect1 B k] = true` for
all `k < B.count true`. -/
theorem bitSelect1_spec {B : List Bool} {k : ℕ} (hk : k < B.count true) :
    bitSelect1 B k < B.length ∧
      B.getD (bitSelect1 B k) false = true ∧
      bitRank1 B (bitSelect1 B k) = k := by
  have hk' : k < (onesPositions B).length := by rwa [length_onesPositions]
  have hsel : bitSelect1 B k = (onesPositions B)[k]'hk' := by
    simp [bitSelect1, List.getD_eq_getElem?_getD, hk']
  have hmem : bitSelect1 B k ∈ onesPositions B := hsel ▸ List.getElem_mem hk'
  obtain ⟨hlt, htrue⟩ := mem_onesPositions_iff.mp hmem
  refine ⟨hlt, htrue, ?_⟩
  -- Count `true` bits in `B.take p` equals the number of elements in `onesPositions B` `< p`.
  set p := bitSelect1 B k
  have hcount_eq : bitRank1 B p = ((onesPositions B).filter (· < p)).length := by
    dsimp only [bitRank1, onesPositions]
    have htake_eq : ((B.take p).count true) =
        ((List.range p).filter fun idx ↦ B.getD idx false).length := by
      have h1 : B.take p = (List.range p).map fun idx ↦ B.getD idx false := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hlt.le]
        · intro i h1 h2
          simp only [List.getElem_take, List.getElem_map, List.getElem_range]
          have hi : i < B.length := by
            simp only [List.length_map, List.length_range] at h2; omega
          simp [List.getD_eq_getElem?_getD, hi]
      rw [h1, List.count_eq_length_filter, List.filter_map]
      simp [Function.comp_def]
    rw [htake_eq]
    congr 1
    rw [List.filter_filter]
    have hsplit : List.range B.length =
        List.range p ++ (List.range (B.length - p)).map (p + ·) := by
      have : B.length = p + (B.length - p) := by omega
      conv_lhs => rw [this, List.range_add]
    rw [hsplit, List.filter_append]
    have hleft : (List.range p).filter (fun a ↦ decide (a < p) && B.getD a false) =
        (List.range p).filter (fun a ↦ B.getD a false) := by
      refine List.filter_congr fun x hx ↦ ?_
      have hx' : x < p := List.mem_range.mp hx
      simp [hx']
    have hright : ((List.range (B.length - p)).map (p + ·)).filter
        (fun a ↦ decide (a < p) && B.getD a false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨y, _, rfl⟩
      simp only [decide_eq_true_eq, Bool.and_eq_true, not_and]
      intro hlt'; omega
    rw [hleft, hright, List.append_nil]
  rw [hcount_eq]
  -- Since `onesPositions B` is strictly increasing and its `k`-th element is `p`,
  -- filtering `(· < p)` returns exactly `(onesPositions B).take k`!
  have hpw := pairwise_lt_onesPositions B
  have hfilt : (onesPositions B).filter (· < p) = (onesPositions B).take k := by
    conv_lhs => rw [← List.take_append_drop k (onesPositions B)]
    rw [List.filter_append]
    have hleft : ((onesPositions B).take k).filter (· < p) = (onesPositions B).take k := by
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      simp only [List.length_take] at hi
      have hik : i < k := by omega
      have hlt_pw : (onesPositions B)[i]'(lt_trans hik hk') < (onesPositions B)[k]'hk' :=
        List.pairwise_iff_getElem.mp hpw i k (lt_trans hik hk') hk' hik
      simpa [hsel] using hlt_pw
    have hright : ((onesPositions B).drop k).filter (· < p) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      simp only [List.length_drop] at hi
      have hge : k ≤ k + i := by omega
      have hle_pw : (onesPositions B)[k]'hk' ≤ (onesPositions B)[k + i]'(by omega) := by
        rcases eq_or_lt_of_le hge with heq | hlt'
        · simp [← heq]
        · exact (List.pairwise_iff_getElem.mp hpw k (k + i) hk' (by omega) hlt').le
      simp only [List.getElem_drop, decide_eq_true_eq, not_lt, hsel]
      exact hle_pw
    rw [hleft, hright, List.append_nil]
  rw [hfilt, List.length_take, Nat.min_eq_left hk'.le]

/-- `bitSelect1 B k` is uniquely characterized among indices `p < B.length` with `B[p] = true`
by `bitRank1 B p = k`. -/
theorem bitSelect1_eq_of_rank {B : List Bool} {p k : ℕ} (hp : p < B.length)
    (htrue : B.getD p false = true) (hrank : bitRank1 B p = k) :
    bitSelect1 B k = p := by
  have hk : k < B.count true := by
    have hstep : bitRank1 B (p + 1) = bitRank1 B p + 1 := by
      rw [bitRank1_add]
      have h1 : (B.drop p).take 1 = [B.getD p false] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : 1 ≤ B.length - p)]
        · intro i h1 h2
          simp only [List.length_singleton] at h2
          have hi0 : i = 0 := by omega
          subst hi0
          simp [List.getD_eq_getElem?_getD, hp]
      rw [h1, htrue]; simp
    have hle : bitRank1 B (p + 1) ≤ B.count true := by
      have hfull : bitRank1 B B.length = B.count true := by simp [bitRank1]
      rw [← hfull]
      exact bitRank1_mono B (by omega)
    omega
  obtain ⟨hlt, htrue', hrank'⟩ := bitSelect1_spec hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have h1 : bitRank1 B (bitSelect1 B k + 1) ≤ bitRank1 B p := bitRank1_mono B hlt'
    have hstep : bitRank1 B (bitSelect1 B k + 1) = bitRank1 B (bitSelect1 B k) + 1 := by
      rw [bitRank1_add]
      have htake : (B.drop (bitSelect1 B k)).take 1 = [B.getD (bitSelect1 B k) false] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : 1 ≤ B.length - bitSelect1 B k)]
        · intro i h1 h2
          simp only [List.length_singleton] at h2
          have hi0 : i = 0 := by omega
          subst hi0
          simp [List.getD_eq_getElem?_getD, hlt]
      rw [htake, htrue']; simp
    omega
  · have h1 : bitRank1 B (p + 1) ≤ bitRank1 B (bitSelect1 B k) := bitRank1_mono B hgt'
    have hstep : bitRank1 B (p + 1) = bitRank1 B p + 1 := by
      rw [bitRank1_add]
      have htake : (B.drop p).take 1 = [B.getD p false] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : 1 ≤ B.length - p)]
        · intro i h1 h2
          simp only [List.length_singleton] at h2
          have hi0 : i = 0 := by omega
          subst hi0
          simp [List.getD_eq_getElem?_getD, hp]
      rw [htake, htrue]; simp
    omega


/-- Bit width for integers up to `M`: `Nat.log 2 M + 1`. -/
def bitWidth (M : ℕ) : ℕ :=
  Nat.log 2 M + 1

/-- Formula lemma for `bitWidth`. -/
theorem bitWidth_eq (M : ℕ) : bitWidth M = Nat.log 2 M + 1 := by rfl

/-- `bitWidth M ≥ 1` for all `M`. -/
theorem one_le_bitWidth (M : ℕ) : 1 ≤ bitWidth M := by
  rw [bitWidth_eq]; omega

/-- Every `x ≤ M` satisfies `x < 2 ^ bitWidth M`. -/
theorem lt_two_pow_bitWidth {x M : ℕ} (hx : x ≤ M) : x < 2 ^ bitWidth M := by
  dsimp only [bitWidth]
  exact lt_of_le_of_lt hx (Nat.lt_pow_succ_log_self (by omega) M)


/-- Complement binary `rank0`: number of `false` bits in `B.take i`. -/
def bitRank0 (B : List Bool) (i : ℕ) : ℕ :=
  (B.take i).count false

/-- For `i ≤ B.length`, `bitRank0 B i + bitRank1 B i = i`, so `rank0` takes `O(1)` time with
zero extra bits beyond `BinRankData B`. -/
theorem bitRank0_add_bitRank1 (B : List Bool) {i : ℕ} (hi : i ≤ B.length) :
    bitRank0 B i + bitRank1 B i = i := by
  dsimp only [bitRank0, bitRank1]
  have hlen : (B.take i).length = i := List.length_take_of_le hi
  have hsum : ∀ l : List Bool, l.count false + l.count true = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih => cases b <;> simp <;> omega
  rw [hsum, hlen]

end Papers.arxiv_2311_02427
