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

public import Papers.arxiv_2311_02427.WordRAMBits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobson $O(1)$-Time Binary `rank1` in `Cslib.WordRAM`

This module implements Jacobson's (1989) two-level bit-packed binary `rank1` structure inside
`Cslib.WordRAM` (`Basis.standard`), using `readBitsCode` from `WordRAMBits`.

## Main definitions

* `Papers.arxiv_2311_02427.BinRankData`, `buildBinRankData`, `BinRankAt`, `packBinRankMem`:
  two-level superblock/block/Four-Russians bit-packed layout for binary `rank1`.
* `Papers.arxiv_2311_02427.binRank1Code`: fixed `Cslib.WordRAM.Code .standard 20` program
  answering `bitRank1 B i` in at most `120` Word-RAM instructions.

## Main results

* `Papers.arxiv_2311_02427.binRank1_decomp`: correctness of the 3-table decomposition.
* `Papers.arxiv_2311_02427.binRank1Code_exec`: worst-case `O(1)` Word-RAM execution theorem.
* `Papers.arxiv_2311_02427.binRankBits_le`: explicit `N + O(N log log N / log N)` bit bound.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Jacobson Binary `rank1` Data Structure in `Cslib.WordRAM` -/

/-- Block width `b = max 1 (Nat.log 2 N / 2)` for Jacobson's two-level rank structure. -/
def rankBlockSize (N : ℕ) : ℕ :=
  max 1 (Nat.log 2 N / 2)

/-- Number of blocks per superblock `max 1 (Nat.log 2 N)`. -/
def rankBlocksPerSuper (N : ℕ) : ℕ :=
  max 1 (Nat.log 2 N)

/-- Superblock width `s = b * max 1 (Nat.log 2 N)` (exact multiple of `b`). -/
def rankSuperSize (N : ℕ) : ℕ :=
  rankBlockSize N * rankBlocksPerSuper N


/-- Bit-packed Jacobson binary `rank1` structure built from a bitstring `B : List Bool`. -/
structure BinRankData (B : List Bool) where
  /-- Raw bitstring padded to a multiple of `b` bits (so every block read stays in bounds). -/
  rawPadded : List Bool
  /-- Superblock prefix-rank table (`⌈N / s⌉ + 1` entries, width `wN = bitWidth N`). -/
  superTable : List ℕ
  /-- Within-superblock block-rank table (`⌈N / b⌉ + 1` entries, width `wS = bitWidth s`). -/
  blockTable : List ℕ
  /-- Four-Russians table indexed by `word * (b + 1) + rem` (`word < 2^b`), width `bitWidth b`. -/
  frTable : List ℕ
  /-- Serialized bitstring concatenating `rawPadded`, `superTable`, `blockTable`, `frTable`. -/
  bits : List Bool

/-- Construct the concrete bit-packed Jacobson `BinRankData B` for any bitstring `B`. -/
def buildBinRankData (B : List Bool) : BinRankData B :=
  let N := B.length
  let b := rankBlockSize N
  let s := rankSuperSize N
  let numSuper := N / s + 1
  let numBlock := N / b + 1
  let padLen := numBlock * b - N
  let rawPadded := B ++ List.replicate padLen false
  let superTable := (List.range numSuper).map fun sb ↦ bitRank1 B (sb * s)
  let blockTable := (List.range numBlock).map fun blk ↦
    bitRank1 B (blk * b) - bitRank1 B ((blk * b / s) * s)
  let frTable := (List.range (2 ^ b * (b + 1))).map fun idx ↦
    let word := idx / (b + 1)
    let rem := idx % (b + 1)
    bitRank1 (natToBits b word) rem
  let bits := rawPadded ++
    encodeArray (bitWidth N) superTable ++
    encodeArray (bitWidth s) blockTable ++
    encodeArray (bitWidth b) frTable
  ⟨rawPadded, superTable, blockTable, frTable, bits⟩

/-- Exact bit length of `buildBinRankData B`. -/
theorem length_buildBinRankData_bits (B : List Bool) :
    let N := B.length
    let b := rankBlockSize N
    let s := rankSuperSize N
    (buildBinRankData B).bits.length =
      (N / b + 1) * b +
      (N / s + 1) * bitWidth N +
      (N / b + 1) * bitWidth s +
      2 ^ b * (b + 1) * bitWidth b := by
  dsimp only [buildBinRankData]
  have hpad : B.length + ((B.length / rankBlockSize B.length + 1) * rankBlockSize B.length -
      B.length) = (B.length / rankBlockSize B.length + 1) * rankBlockSize B.length := by
    have hb : 0 < rankBlockSize B.length := by dsimp [rankBlockSize]; omega
    have hlt : B.length < (B.length / rankBlockSize B.length + 1) * rankBlockSize B.length := by
      have := Nat.lt_div_mul_add hb (a := B.length)
      linarith [Nat.add_mul (B.length / rankBlockSize B.length) 1 (rankBlockSize B.length)]
    omega
  simp only [List.length_append, List.length_replicate, length_encodeArray, List.length_map,
    List.length_range]
  rw [hpad]

/-- Mathematical correctness of the 3-table Jacobson rank decomposition for every `i ≤ B.length`. -/
theorem binRank1_decomp (B : List Bool) {i : ℕ} (hi : i ≤ B.length) :
    let D := buildBinRankData B
    let N := B.length
    let b := rankBlockSize N
    let s := rankSuperSize N
    let sb := i / s
    let blk := i / b
    let rem := i % b
    let word := bitsToNat ((D.rawPadded.drop (blk * b)).take b)
    D.superTable[sb]'(by
      simp only [D, buildBinRankData, List.length_map, List.length_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)) +
    D.blockTable[blk]'(by
      simp only [D, buildBinRankData, List.length_map, List.length_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)) +
    D.frTable[word * (b + 1) + rem]'(by
      have hw : word < 2 ^ b := by
        exact lt_of_lt_of_le (bitsToNat_lt_two_pow _)
          (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
      have hr : rem < b := Nat.mod_lt i (by dsimp [b, rankBlockSize]; omega)
      simp only [D, buildBinRankData, List.length_map, List.length_range]
      nlinarith) =
    bitRank1 B i := by
  dsimp only [buildBinRankData]
  set N := B.length
  set b := rankBlockSize N
  set s := rankSuperSize N
  set k := rankBlocksPerSuper N
  have hb_pos : 0 < b := by dsimp [b, rankBlockSize]; omega
  have hk_pos : 0 < k := by dsimp [k, rankBlocksPerSuper]; omega
  have hs_eq : s = b * k := rfl
  have hs_pos : 0 < s := Nat.mul_pos hb_pos hk_pos
  set sb := i / s
  set blk := i / b
  set rem := i % b
  have hblk_sb : blk * b / s = sb := by
    have h3 : blk / k = sb := by
      dsimp only [blk, sb]
      rw [hs_eq, Nat.div_div_eq_div_mul]
    rw [hs_eq, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hb_pos, h3]
  have hle_sb_blk : sb * s ≤ blk * b := by
    rw [← hblk_sb]
    exact Nat.div_mul_le_self (blk * b) s
  have hmono_sb_blk : bitRank1 B (sb * s) ≤ bitRank1 B (blk * b) :=
    bitRank1_mono B hle_sb_blk
  have hrem_lt : rem < b := Nat.mod_lt i hb_pos
  have hi_eq : blk * b + rem = i := by
    dsimp only [blk, rem]; linarith [Nat.div_add_mod i b, Nat.mul_comm b (i / b)]
  -- Simplify table lookups.
  have hgetS : ((List.range (N / s + 1)).map fun sb' ↦ bitRank1 B (sb' * s))[sb]'(by
      simp only [List.length_map, List.length_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)) = bitRank1 B (sb * s) := by
    simp
  have hgetB : ((List.range (N / b + 1)).map fun blk' ↦
      bitRank1 B (blk' * b) - bitRank1 B ((blk' * b / s) * s))[blk]'(by
      simp only [List.length_map, List.length_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)) =
      bitRank1 B (blk * b) - bitRank1 B ((blk * b / s) * s) := by
    simp
  set raw := B ++ List.replicate ((N / b + 1) * b - N) false
  set word := bitsToNat ((raw.drop (blk * b)).take b)
  have hw_lt : word < 2 ^ b :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow _)
      (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  have hfr_lt : word * (b + 1) + rem < 2 ^ b * (b + 1) := by nlinarith
  have hgetF : ((List.range (2 ^ b * (b + 1))).map fun idx ↦
      bitRank1 (natToBits b (idx / (b + 1))) (idx % (b + 1)))[word * (b + 1) + rem]'(by
      simp only [List.length_map, List.length_range]; exact hfr_lt) =
      bitRank1 (natToBits b ((word * (b + 1) + rem) / (b + 1)))
        ((word * (b + 1) + rem) % (b + 1)) := by
    simp
  change ((List.range (N / s + 1)).map fun sb' ↦ bitRank1 B (sb' * s))[sb]'(by
      simp only [List.length_map, List.length_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)) +
    ((List.range (N / b + 1)).map fun blk' ↦
      bitRank1 B (blk' * b) - bitRank1 B ((blk' * b / s) * s))[blk]'(by
      simp only [List.length_map, List.length_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)) +
    ((List.range (2 ^ b * (b + 1))).map fun idx ↦
      bitRank1 (natToBits b (idx / (b + 1))) (idx % (b + 1)))[word * (b + 1) + rem]'(by
      simp only [List.length_map, List.length_range]; exact hfr_lt) = bitRank1 B i
  rw [hgetS, hgetB, hgetF, hblk_sb]
  have hdiv_w : (word * (b + 1) + rem) / (b + 1) = word := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega : rem < b + 1), Nat.zero_add]
  have hmod_r : (word * (b + 1) + rem) % (b + 1) = rem := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : rem < b + 1)]
  rw [hdiv_w, hmod_r]
  -- Show `natToBits b word = (raw.drop (blk * b)).take b`,
  -- and its `take rem` equals `(B.drop (blk * b)).take rem`.
  have hlen_raw : raw.length = (N / b + 1) * b := by
    dsimp only [raw]
    rw [List.length_append, List.length_replicate]
    have hlt : N < (N / b + 1) * b := by
      have := Nat.lt_div_mul_add hb_pos (a := N)
      linarith [Nat.add_mul (N / b) 1 b]
    omega
  have hblk_le_div : blk ≤ N / b := Nat.div_le_div_right hi
  have hlen_slice : ((raw.drop (blk * b)).take b).length = b := by
    rw [List.length_take, List.length_drop, hlen_raw]
    have : (blk + 1) * b ≤ (N / b + 1) * b :=
      Nat.mul_le_mul_right b (Nat.add_le_add_right hblk_le_div 1)
    have : (blk + 1) * b = blk * b + b := by ring
    omega
  have hnat_eq : natToBits b word = (raw.drop (blk * b)).take b := by
    -- Two bit lists of length `b` with the same `bitsToNat` are equal!
    have hinj : ∀ {l₁ l₂ : List Bool},
        l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hl _; cases l₂ <;> simp_all
      | cons a as ih =>
        intro l₂ hl heq
        cases l₂ with
        | nil => simp at hl
        | cons c cs =>
          simp only [bitsToNat_cons, List.length_cons] at hl heq
          have hac : a = c := by cases a <;> cases c <;> simp_all <;> omega
          subst hac
          have htail : bitsToNat as = bitsToNat cs := by cases a <;> simp at heq <;> omega
          rw [ih (by omega) htail]
    apply hinj
    · rw [length_natToBits, hlen_slice]
    · rw [bitsToNat_natToBits_of_lt hw_lt]
  rw [hnat_eq]
  have htake_raw : (((raw.drop (blk * b)).take b).take rem) = (B.drop (blk * b)).take rem := by
    rw [List.take_take, Nat.min_eq_left hrem_lt.le]
    dsimp only [raw]
    rw [List.drop_append_of_le_length (by omega : blk * b ≤ B.length),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hfr_eq : bitRank1 ((raw.drop (blk * b)).take b) rem =
      ((B.drop (blk * b)).take rem).count true := by
    rw [bitRank1_eq, htake_raw]
  rw [hfr_eq]
  have hadd := bitRank1_add B (blk * b) rem
  rw [hi_eq] at hadd
  omega

/-- Reading bit `v < B.length` of `(buildBinRankData B).bits` recovers `B[v]`. -/
theorem buildBinRankData_bit_eq (B : List Bool) {v : ℕ} (hv : v < B.length) :
    v + 1 ≤ (buildBinRankData B).bits.length ∧
    bitsToNat (((buildBinRankData B).bits.drop v).take 1) = if B[v] then 1 else 0 := by
  have hb_pos : 0 < rankBlockSize B.length := by dsimp [rankBlockSize]; omega
  have hraw_len : (buildBinRankData B).rawPadded.length =
      (B.length / rankBlockSize B.length + 1) * rankBlockSize B.length := by
    dsimp only [buildBinRankData]
    rw [List.length_append, List.length_replicate]
    have hlt : B.length < (B.length / rankBlockSize B.length + 1) * rankBlockSize B.length := by
      have := Nat.lt_div_mul_add hb_pos (a := B.length)
      linarith [Nat.add_mul (B.length / rankBlockSize B.length) 1 (rankBlockSize B.length)]
    omega
  have hN_le_raw : B.length ≤ (buildBinRankData B).rawPadded.length := by
    rw [hraw_len]
    have := Nat.lt_div_mul_add hb_pos (a := B.length)
    linarith [Nat.add_mul (B.length / rankBlockSize B.length) 1 (rankBlockSize B.length)]
  have hraw_le_bits :
      (buildBinRankData B).rawPadded.length ≤ (buildBinRankData B).bits.length := by
    dsimp only [buildBinRankData]
    simp only [List.length_append]
    omega
  refine ⟨by omega, ?_⟩
  have hsplit : (buildBinRankData B).bits = [] ++ (buildBinRankData B).rawPadded ++
      (encodeArray (bitWidth B.length) (buildBinRankData B).superTable ++
        encodeArray (bitWidth (rankSuperSize B.length)) (buildBinRankData B).blockTable ++
        encodeArray (bitWidth (rankBlockSize B.length)) (buildBinRankData B).frTable) := by
    dsimp only [buildBinRankData]
    simp only [List.nil_append, List.append_assoc]
  have hsl := slice_append_middle [] (buildBinRankData B).rawPadded
    (encodeArray (bitWidth B.length) (buildBinRankData B).superTable ++
      encodeArray (bitWidth (rankSuperSize B.length)) (buildBinRankData B).blockTable ++
      encodeArray (bitWidth (rankBlockSize B.length)) (buildBinRankData B).frTable)
    (by omega : v + 1 ≤ (buildBinRankData B).rawPadded.length)
  simp only [List.length_nil, Nat.zero_add] at hsl
  rw [hsplit, hsl]
  have hdrop : ((buildBinRankData B).rawPadded.drop v).take 1 = (B.drop v).take 1 := by
    dsimp only [buildBinRankData]
    rw [List.drop_append_of_le_length hv.le,
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have htake : (B.drop v).take 1 = [B[v]] := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_singleton]; omega
    · intro i _ h2
      simp only [List.length_singleton] at h2
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
  rw [hdrop, htake, bitsToNat_cons, bitsToNat_nil, Nat.mul_zero, Nat.add_zero]

/-- Number of `w`-bit words occupied by a packed `BinRankData` (8-word header + payload). -/
@[expose] def binRankWords (w N : ℕ) : ℕ :=
  let b := rankBlockSize N
  let s := rankSuperSize N
  let nBits := (N / b + 1) * b + (N / s + 1) * bitWidth N +
    (N / b + 1) * bitWidth s + 2 ^ b * (b + 1) * bitWidth b
  8 + wordCount w nBits

/-- Expansion of `binRankWords` in terms of `wordCount`. -/
theorem binRankWords_eq (w N : ℕ) :
    binRankWords w N = 8 + wordCount w
      ((N / rankBlockSize N + 1) * rankBlockSize N +
        (N / rankSuperSize N + 1) * bitWidth N +
        (N / rankBlockSize N + 1) * bitWidth (rankSuperSize N) +
        2 ^ rankBlockSize N * (rankBlockSize N + 1) * bitWidth (rankBlockSize N)) := rfl

/-- Bit offset of `superTable` inside `(buildBinRankData B).bits`. -/
def binRankOffSuper (N : ℕ) : ℕ :=
  (N / rankBlockSize N + 1) * rankBlockSize N

/-- Bit offset of `blockTable` inside `(buildBinRankData B).bits`. -/
def binRankOffBlock (N : ℕ) : ℕ :=
  binRankOffSuper N + (N / rankSuperSize N + 1) * bitWidth N

/-- Bit offset of `frTable` inside `(buildBinRankData B).bits`. -/
def binRankOffFR (N : ℕ) : ℕ :=
  binRankOffBlock N + (N / rankBlockSize N + 1) * bitWidth (rankSuperSize N)

/-- Memory predicate stating that `buildBinRankData B` is laid out at word address `base`:
an 8-word parameter/offset header at `base .. base + 7` followed by bit-packed `bits` at
`base + 8`. -/
def BinRankAt (base w : ℕ) (B : List Bool) (mem : ℕ → ℕ) : Prop :=
  let N := B.length
  let b := rankBlockSize N
  let s := rankSuperSize N
  mem (base + 0) = b ∧
  mem (base + 1) = s ∧
  mem (base + 2) = bitWidth N ∧
  mem (base + 3) = bitWidth s ∧
  mem (base + 4) = bitWidth b ∧
  mem (base + 5) = binRankOffSuper N ∧
  mem (base + 6) = binRankOffBlock N ∧
  mem (base + 7) = binRankOffFR N ∧
  BitsAt (base + 8) w (buildBinRankData B).bits mem

/-- Extract the `BitsAt` component of `BinRankAt`. -/
theorem binRankAt_bitsAt {base w : ℕ} {B : List Bool} {mem : ℕ → ℕ}
    (h : BinRankAt base w B mem) : BitsAt (base + 8) w (buildBinRankData B).bits mem :=
  h.2.2.2.2.2.2.2.2

/-- Congruence for `BinRankAt`: depends only on words in
`[base, base + binRankWords w B.length)`. -/
theorem binRankAt_of_eq_on {base w : ℕ} {B : List Bool} {mem₁ mem₂ : ℕ → ℕ}
    (h : BinRankAt base w B mem₁)
    (heq : ∀ a, base ≤ a → a < base + binRankWords w B.length → mem₂ a = mem₁ a) :
    BinRankAt base w B mem₂ := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, mB⟩ := h
  have hlen : (buildBinRankData B).bits.length =
      (B.length / rankBlockSize B.length + 1) * rankBlockSize B.length +
      (B.length / rankSuperSize B.length + 1) * bitWidth B.length +
      (B.length / rankBlockSize B.length + 1) * bitWidth (rankSuperSize B.length) +
      2 ^ rankBlockSize B.length * (rankBlockSize B.length + 1) *
        bitWidth (rankBlockSize B.length) :=
    length_buildBinRankData_bits B
  have hbw : binRankWords w B.length = 8 + wordCount w (buildBinRankData B).bits.length := by
    dsimp only [binRankWords]; rw [hlen]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m0
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m1
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m2
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m3
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m4
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m5
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m6
  · rw [heq _ (by omega) (by rw [hbw]; omega)]; exact m7
  · rw [bitsAt_iff] at mB ⊢
    intro q hq
    rw [heq _ (by omega) (by rw [hbw]; omega)]
    exact mB q hq

/-- Explicit memory packer placing `buildBinRankData B` in `[base, base + binRankWords w B.length)`
without modifying any word outside that interval. -/
def packBinRankMem (base w : ℕ) (B : List Bool) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let N := B.length
  let b := rankBlockSize N
  let s := rankSuperSize N
  let memBits := packBitsMem (base + 8) w (buildBinRankData B).bits mem
  fun a ↦
    if a = base + 0 then b
    else if a = base + 1 then s
    else if a = base + 2 then bitWidth N
    else if a = base + 3 then bitWidth s
    else if a = base + 4 then bitWidth b
    else if a = base + 5 then binRankOffSuper N
    else if a = base + 6 then binRankOffBlock N
    else if a = base + 7 then binRankOffFR N
    else memBits a

/-- `packBinRankMem` satisfies `BinRankAt`. -/
theorem binRankAt_packBinRankMem (base w : ℕ) (B : List Bool) (mem : ℕ → ℕ) :
    BinRankAt base w B (packBinRankMem base w B mem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · simp [packBinRankMem]
  · rw [bitsAt_iff]
    intro q hq
    have hneq : ∀ k < 8, base + 8 + q ≠ base + k := by intro k hk; omega
    dsimp only [packBinRankMem]
    simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
      hneq 4 (by omega), hneq 5 (by omega), hneq 6 (by omega), hneq 7 (by omega), ↓reduceIte]
    exact (bitsAt_iff.mp (bitsAt_packBitsMem (base + 8) w (buildBinRankData B).bits mem)) q hq

/-- `packBinRankMem` leaves memory outside `[base, base + binRankWords w B.length)` unchanged. -/
theorem packBinRankMem_eq_of_outside {base w a : ℕ} (B : List Bool) (mem : ℕ → ℕ)
    (hout : a < base ∨ base + binRankWords w B.length ≤ a) :
    packBinRankMem base w B mem a = mem a := by
  have hlen := length_buildBinRankData_bits B
  have hwords : binRankWords w B.length = 8 + wordCount w (buildBinRankData B).bits.length := by
    dsimp only [binRankWords]; rw [hlen]
  dsimp only [packBinRankMem]
  have hne : ∀ k < 8, a ≠ base + k := by intro k hk; omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte]
  exact packBitsMem_eq_of_outside _ _ (by omega)

/- Register indices for `binRank1Code` (`Fin 20`). -/
namespace BinRankReg
/-- Input register: base word address of the `BinRankAt` layout. -/
abbrev base : Fin 20 := 0
/-- Input register: prefix length `i ≤ B.length`. -/
abbrev idx : Fin 20 := 1
/-- Output register: receives `bitRank1 B i`. -/
abbrev out : Fin 20 := 2
/-- Scratch register holding `b`. -/
abbrev rb : Fin 20 := 3
/-- Scratch register holding `s`. -/
abbrev rs : Fin 20 := 4
/-- Scratch register holding `sb = idx / s`. -/
abbrev rsb : Fin 20 := 5
/-- Scratch register holding `blk = idx / b`. -/
abbrev rblk : Fin 20 := 6
/-- Scratch register holding `rem = idx % b`. -/
abbrev rrem : Fin 20 := 7
/-- Scratch register holding running accumulator. -/
abbrev racc : Fin 20 := 8
/-- Scratch register for address/offset arithmetic. -/
abbrev tmp : Fin 20 := 9
/-- Injective register map embedding `ReadBitsReg` (`Fin 10`) into registers `10..19`. -/
def subMap : Fin 10 → Fin 20 := fun k ↦ ⟨10 + k.val, by omega⟩
/-- `subMap` is injective. -/
theorem subMap_injective : Function.Injective subMap := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp only [subMap] at this
  omega
/-- Sub-register for `readBitsCode` base (`10`). -/
abbrev sBase : Fin 20 := subMap ReadBitsReg.base
/-- Sub-register for `readBitsCode` bit position (`11`). -/
abbrev sPos : Fin 20 := subMap ReadBitsReg.pos
/-- Sub-register for `readBitsCode` bit width (`12`). -/
abbrev sLen : Fin 20 := subMap ReadBitsReg.len
/-- Sub-register for `readBitsCode` output (`13`). -/
abbrev sOut : Fin 20 := subMap ReadBitsReg.out
end BinRankReg

/-- Fixed `Cslib.WordRAM` program computing `bitRank1 B i` from a `BinRankAt` layout in
at most `120` Word-RAM instructions (worst-case `O(1)` time). -/
def binRank1Code : Code .standard 20 :=
  open BinRankReg in
  let callRead : Code .standard 20 := readBitsCode.rename subMap
  let p1 : Code .standard 20 := ram[
    rb ← *base;
    tmp ← #1;
    tmp ← base + tmp;
    rs ← *tmp;
    tmp ← #8;
    sBase ← base + tmp;
    rsb ← idx / rs;
    rblk ← idx / rb;
    rrem ← idx % rb;
    tmp ← #2;
    tmp ← base + tmp;
    sLen ← *tmp;
    tmp ← #5;
    tmp ← base + tmp;
    tmp ← *tmp;
    sPos ← rsb * sLen;
    sPos ← tmp + sPos
  ]
  let p2 : Code .standard 20 := ram[
    racc ← sOut;
    tmp ← #3;
    tmp ← base + tmp;
    sLen ← *tmp;
    tmp ← #6;
    tmp ← base + tmp;
    tmp ← *tmp;
    sPos ← rblk * sLen;
    sPos ← tmp + sPos
  ]
  let p3 : Code .standard 20 := ram[
    racc ← racc + sOut;
    sLen ← rb;
    sPos ← rblk * rb
  ]
  let p4 : Code .standard 20 := ram[
    tmp ← #1;
    tmp ← rb + tmp;
    sPos ← sOut * tmp;
    sPos ← sPos + rrem;
    tmp ← #4;
    tmp ← base + tmp;
    sLen ← *tmp;
    sPos ← sPos * sLen;
    tmp ← #7;
    tmp ← base + tmp;
    tmp ← *tmp;
    sPos ← tmp + sPos
  ]
  let p5 : Code .standard 20 := ram[
    out ← racc + sOut
  ]
  .seq p1 (.seq callRead (.seq p2 (.seq callRead (.seq p3 (.seq callRead
    (.seq p4 (.seq callRead p5)))))))

/-- Helper lemma extracting the 4 bit-slice positions and values for `binRank1Code_exec`. -/
private lemma binRank_slices (B : List Bool) {i : ℕ} (hi : i ≤ B.length) :
    let D := buildBinRankData B
    let N := B.length
    let b := rankBlockSize N
    let s := rankSuperSize N
    let wN := bitWidth N
    let wS := bitWidth s
    let wB := bitWidth b
    let offS := binRankOffSuper N
    let offB := binRankOffBlock N
    let offF := binRankOffFR N
    let sb := i / s
    let blk := i / b
    let rem := i % b
    let word := bitsToNat ((D.rawPadded.drop (blk * b)).take b)
    (offS + sb * wN + wN ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (offS + sb * wN)).take wN) =
        D.superTable[sb]'(by
          simp only [D, buildBinRankData, List.length_map, List.length_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hi))) ∧
    (offB + blk * wS + wS ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (offB + blk * wS)).take wS) =
        D.blockTable[blk]'(by
          simp only [D, buildBinRankData, List.length_map, List.length_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hi))) ∧
    (blk * b + b ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (blk * b)).take b) = word) ∧
    (offF + (word * (b + 1) + rem) * wB + wB ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (offF + (word * (b + 1) + rem) * wB)).take wB) =
        D.frTable[word * (b + 1) + rem]'(by
          have hw : word < 2 ^ b := lt_of_lt_of_le (bitsToNat_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
          have hr : rem < b := Nat.mod_lt i (by dsimp [b, rankBlockSize]; omega)
          simp only [D, buildBinRankData, List.length_map, List.length_range]
          nlinarith)) := by
  dsimp only
  set N := B.length with hN_eq
  set b := rankBlockSize N with hb_eq
  set s := rankSuperSize N with hs_eq
  set wN := bitWidth N with hwN_eq
  set wS := bitWidth s with hwS_eq
  set wB := bitWidth b with hwB_eq
  set offS := binRankOffSuper N with hoffS_eq
  set offB := binRankOffBlock N with hoffB_eq
  set offF := binRankOffFR N with hoffF_eq
  set sb := i / s with hsb_eq
  set blk := i / b with hblk_eq
  set rem := i % b with hrem_eq
  have hlenD : (buildBinRankData B).bits.length = offF + 2 ^ b * (b + 1) * wB :=
    length_buildBinRankData_bits B
  have hb_pos : 1 ≤ b := by rw [hb_eq]; dsimp [rankBlockSize]; omega
  have hs_pos : 1 ≤ s := Nat.mul_pos hb_pos (by dsimp [rankBlocksPerSuper]; omega)
  have hlen_raw : (buildBinRankData B).rawPadded.length = offS := by
    dsimp only [buildBinRankData]
    rw [List.length_append, List.length_replicate, ← hN_eq, ← hb_eq]
    have hoffS_def : offS = (N / b + 1) * b := by rw [hoffS_eq]; rfl
    rw [hoffS_def]
    have hlt : N < (N / b + 1) * b := by
      have := Nat.lt_div_mul_add (by omega : 0 < b) (a := N)
      linarith [Nat.add_mul (N / b) 1 b]
    omega
  have hlen_encS : (encodeArray wN (buildBinRankData B).superTable).length = (N / s + 1) * wN := by
    rw [length_encodeArray]; dsimp only [buildBinRankData]
    rw [List.length_map, List.length_range, ← hN_eq, ← hs_eq]
  have hlen_encB : (encodeArray wS (buildBinRankData B).blockTable).length = (N / b + 1) * wS := by
    rw [length_encodeArray]; dsimp only [buildBinRankData]
    rw [List.length_map, List.length_range, ← hN_eq, ← hb_eq]
  have hlen_encF : (encodeArray wB (buildBinRankData B).frTable).length = 2 ^ b * (b + 1) * wB := by
    rw [length_encodeArray]; dsimp only [buildBinRankData]
    rw [List.length_map, List.length_range, ← hN_eq, ← hb_eq]
  have hsb_lt : sb < N / s + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hblk_lt : blk < N / b + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hrem_lt : rem < b := Nat.mod_lt i (by omega)
  have hoffB_def : offB = offS + (N / s + 1) * wN := by rw [hoffB_eq, hoffS_eq, hwN_eq, hs_eq]; rfl
  have hoffF_def : offF = offB + (N / b + 1) * wS := by rw [hoffF_eq, hoffB_eq, hwS_eq, hb_eq]; rfl
  set word := bitsToNat (((buildBinRankData B).rawPadded.drop (blk * b)).take b) with hword_eq
  have hword_lt : word < 2 ^ b := lt_of_lt_of_le (bitsToNat_lt_two_pow _)
    (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
  have hfr_idx_lt : word * (b + 1) + rem < 2 ^ b * (b + 1) := by nlinarith
  have hsup_len : (buildBinRankData B).superTable.length = N / s + 1 := by
    dsimp only [buildBinRankData]; rw [List.length_map, List.length_range, ← hN_eq, ← hs_eq]
  have hblk_len : (buildBinRankData B).blockTable.length = N / b + 1 := by
    dsimp only [buildBinRankData]; rw [List.length_map, List.length_range, ← hN_eq, ← hb_eq]
  have hfr_len : (buildBinRankData B).frTable.length = 2 ^ b * (b + 1) := by
    dsimp only [buildBinRankData]; rw [List.length_map, List.length_range, ← hN_eq, ← hb_eq]
  change (offS + sb * wN + wN ≤ (buildBinRankData B).bits.length ∧ _) ∧
    (offB + blk * wS + wS ≤ (buildBinRankData B).bits.length ∧ _) ∧
    (blk * b + b ≤ (buildBinRankData B).bits.length ∧ _) ∧
    (offF + (word * (b + 1) + rem) * wB + wB ≤ (buildBinRankData B).bits.length ∧ _)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : (sb + 1) * wN ≤ (N / s + 1) * wN := Nat.mul_le_mul_right wN hsb_lt
    have h2 : (sb + 1) * wN = sb * wN + wN := by ring
    omega
  · have hbits_eq : (buildBinRankData B).bits =
        (buildBinRankData B).rawPadded ++ encodeArray wN (buildBinRankData B).superTable ++
        (encodeArray wS (buildBinRankData B).blockTable ++
          encodeArray wB (buildBinRankData B).frTable) := by
      simp only [buildBinRankData, List.append_assoc, ← hN_eq, ← hb_eq, ← hs_eq, ← hwN_eq,
        ← hwS_eq, ← hwB_eq]
    have hbd : sb * wN + wN ≤ (encodeArray wN (buildBinRankData B).superTable).length := by
      rw [hlen_encS]
      have h1 : (sb + 1) * wN ≤ (N / s + 1) * wN := Nat.mul_le_mul_right wN hsb_lt
      have h2 : (sb + 1) * wN = sb * wN + wN := by ring
      omega
    rw [hbits_eq, ← hlen_raw, slice_append_middle _ _ _ hbd,
      bitsToNat_slice_encodeArray wN (buildBinRankData B).superTable sb
        (by rw [hsup_len]; exact hsb_lt)]
    apply Nat.mod_eq_of_lt
    rw [hwN_eq]
    apply lt_two_pow_bitWidth
    simp only [buildBinRankData, List.getElem_map, List.getElem_range]
    rw [bitRank1_eq]
    exact (List.count_le_length).trans (by rw [List.length_take]; omega)
  · have h1 : (blk + 1) * wS ≤ (N / b + 1) * wS := Nat.mul_le_mul_right wS hblk_lt
    have h2 : (blk + 1) * wS = blk * wS + wS := by ring
    omega
  · have hbits_eq : (buildBinRankData B).bits =
        ((buildBinRankData B).rawPadded ++ encodeArray wN (buildBinRankData B).superTable) ++
        encodeArray wS (buildBinRankData B).blockTable ++
        encodeArray wB (buildBinRankData B).frTable := by
      simp only [buildBinRankData, List.append_assoc, ← hN_eq, ← hb_eq, ← hs_eq, ← hwN_eq,
        ← hwS_eq, ← hwB_eq]
    have hpre_len : ((buildBinRankData B).rawPadded ++
        encodeArray wN (buildBinRankData B).superTable).length = offB := by
      rw [List.length_append, hlen_raw, hlen_encS]; exact hoffB_def.symm
    have hbd : blk * wS + wS ≤ (encodeArray wS (buildBinRankData B).blockTable).length := by
      rw [hlen_encB]
      have h1 : (blk + 1) * wS ≤ (N / b + 1) * wS := Nat.mul_le_mul_right wS hblk_lt
      have h2 : (blk + 1) * wS = blk * wS + wS := by ring
      omega
    rw [hbits_eq, ← hpre_len, slice_append_middle _ _ _ hbd,
      bitsToNat_slice_encodeArray wS (buildBinRankData B).blockTable blk
        (by rw [hblk_len]; exact hblk_lt)]
    apply Nat.mod_eq_of_lt
    rw [hwS_eq]
    apply lt_two_pow_bitWidth
    simp only [buildBinRankData, List.getElem_map, List.getElem_range, ← hN_eq, ← hb_eq, ← hs_eq]
    have hle1 : (blk * b / s) * s ≤ blk * b := Nat.div_mul_le_self (blk * b) s
    have hlt1 : blk * b < (blk * b / s) * s + s := by
      have := Nat.div_add_mod (blk * b) s
      have := Nat.mod_lt (blk * b) (by omega : 0 < s)
      linarith [Nat.mul_comm s (blk * b / s)]
    have hdiff : bitRank1 B (blk * b) - bitRank1 B ((blk * b / s) * s) ≤
        blk * b - (blk * b / s) * s := by
      have hadd := bitRank1_add B ((blk * b / s) * s) (blk * b - (blk * b / s) * s)
      rw [Nat.add_sub_cancel' hle1] at hadd
      have hcnt : ((B.drop ((blk * b / s) * s)).take (blk * b - (blk * b / s) * s)).count true ≤
          blk * b - (blk * b / s) * s := (List.count_le_length).trans (List.length_take_le _ _)
      omega
    omega
  · have h1 : (blk + 1) * b ≤ (N / b + 1) * b := Nat.mul_le_mul_right b hblk_lt
    have h2 : (blk + 1) * b = blk * b + b := by ring
    have hoffS_def : offS = (N / b + 1) * b := by rw [hoffS_eq]; rfl
    omega
  · have hbits_eq : (buildBinRankData B).bits = [] ++ (buildBinRankData B).rawPadded ++
        (encodeArray wN (buildBinRankData B).superTable ++
          encodeArray wS (buildBinRankData B).blockTable ++
          encodeArray wB (buildBinRankData B).frTable) := by
      simp only [List.nil_append, buildBinRankData, List.append_assoc, ← hN_eq, ← hb_eq, ← hs_eq,
        ← hwN_eq, ← hwS_eq, ← hwB_eq]
    have hle : blk * b + b ≤ (buildBinRankData B).rawPadded.length := by
      rw [hlen_raw]
      have hoffS_def : offS = (N / b + 1) * b := by rw [hoffS_eq]; rfl
      have h1 : (blk + 1) * b ≤ (N / b + 1) * b := Nat.mul_le_mul_right b hblk_lt
      have h2 : (blk + 1) * b = blk * b + b := by ring
      omega
    have hsl := slice_append_middle [] (buildBinRankData B).rawPadded
      (encodeArray wN (buildBinRankData B).superTable ++
        encodeArray wS (buildBinRankData B).blockTable ++
        encodeArray wB (buildBinRankData B).frTable) hle
    simp only [List.length_nil, Nat.zero_add] at hsl
    rw [hbits_eq, hsl]
  · have h1 : (word * (b + 1) + rem + 1) * wB ≤ 2 ^ b * (b + 1) * wB :=
      Nat.mul_le_mul_right wB hfr_idx_lt
    have h2 : (word * (b + 1) + rem + 1) * wB = (word * (b + 1) + rem) * wB + wB := by ring
    omega
  · have hbits_eq : (buildBinRankData B).bits =
        ((buildBinRankData B).rawPadded ++ encodeArray wN (buildBinRankData B).superTable ++
          encodeArray wS (buildBinRankData B).blockTable) ++
        encodeArray wB (buildBinRankData B).frTable ++ [] := by
      simp only [List.append_nil, buildBinRankData, List.append_assoc, ← hN_eq, ← hb_eq, ← hs_eq,
        ← hwN_eq, ← hwS_eq, ← hwB_eq]
    have hpre_len : ((buildBinRankData B).rawPadded ++
        encodeArray wN (buildBinRankData B).superTable ++
        encodeArray wS (buildBinRankData B).blockTable).length = offF := by
      rw [List.length_append, List.length_append, hlen_raw, hlen_encS, hlen_encB]
      rw [hoffF_def, hoffB_def]
    have hbd : (word * (b + 1) + rem) * wB + wB ≤
        (encodeArray wB (buildBinRankData B).frTable).length := by
      rw [hlen_encF]
      have h1 : (word * (b + 1) + rem + 1) * wB ≤ 2 ^ b * (b + 1) * wB :=
        Nat.mul_le_mul_right wB hfr_idx_lt
      have h2 : (word * (b + 1) + rem + 1) * wB = (word * (b + 1) + rem) * wB + wB := by ring
      omega
    rw [hbits_eq, ← hpre_len, slice_append_middle _ _ _ hbd,
      bitsToNat_slice_encodeArray wB (buildBinRankData B).frTable (word * (b + 1) + rem)
        (by rw [hfr_len]; exact hfr_idx_lt)]
    apply Nat.mod_eq_of_lt
    rw [hwB_eq]
    apply lt_two_pow_bitWidth
    simp only [buildBinRankData, List.getElem_map, List.getElem_range, ← hN_eq, ← hb_eq]
    rw [bitRank1_eq]
    exact (List.count_le_length).trans (by rw [List.length_take, length_natToBits]; omega)

/-- Helper lemma wrapping a single `readBitsCode.rename BinRankReg.subMap` call. -/
private lemma binRank_callRead {w addr pos len : ℕ} {bits : List Bool} {u : Data 20}
    (hw : 4 ≤ w) (hlp : 1 ≤ len) (hlt : len < w) (hbd : pos + len ≤ bits.length)
    (hbits : BitsAt (addr + 8) w bits u.mem)
    (hfit_addr : Fits w (addr + 8 + wordCount w bits.length))
    (hfit_pos : Fits w (pos + len))
    (hsb : u.regs BinRankReg.sBase = addr + 8)
    (hsp : u.regs BinRankReg.sPos = pos)
    (hsl : u.regs BinRankReg.sLen = len) :
    ∃ v, ExecWithin w (readBitsCode.rename BinRankReg.subMap) u v 18 ∧
      v.regs BinRankReg.sOut = bitsToNat ((bits.drop pos).take len) ∧
      v.regs BinRankReg.sBase = addr + 8 ∧
      (∀ r : Fin 20, r.val < 10 → v.regs r = u.regs r) ∧
      v.mem = u.mem := by
  have hc := readBitsCode_exec (w := w) (base := addr + 8) (pos := pos) (len := len)
    (bits := bits) (x := u.comap BinRankReg.subMap) (by omega) hlp hlt hbd hbits hfit_addr
    hfit_pos hsb hsp hsl
  rcases hc with ⟨z, hz, hz_out, hz_base, _, _, hz_mem⟩
  refine ⟨z.extend BinRankReg.subMap u, hz.rename BinRankReg.subMap_injective, ?_, ?_, ?_, hz_mem⟩
  · dsimp only [Data.extend, BinRankReg.sOut]
    rw [BinRankReg.subMap_injective.extend_apply, hz_out]
  · dsimp only [Data.extend, BinRankReg.sBase]
    rw [BinRankReg.subMap_injective.extend_apply, hz_base]
  · intro r hr
    dsimp only [Data.extend]
    apply Function.extend_apply'
    rintro ⟨k, hk⟩
    have := congrArg Fin.val hk
    dsimp only [BinRankReg.subMap] at this
    omega

/-- Straight-line phase 1 of `binRank1Code` on plain `ℕ` parameters. -/
private lemma binRank_p1 {w addr i b s wN offS bound : ℕ} {x : Data 20}
    (hbound : bound < 2 ^ w)
    (h1 : addr + 8 ≤ bound) (h2 : i ≤ bound) (h3 : offS + i / s * wN ≤ bound)
    (hbase : x.regs BinRankReg.base = addr) (hidx : x.regs BinRankReg.idx = i)
    (hm0 : x.mem addr = b) (hm1 : x.mem (addr + 1) = s)
    (hm2 : x.mem (addr + 2) = wN) (hm5 : x.mem (addr + 5) = offS) :
    ∃ x1, ExecWithin w (open BinRankReg in ram[
        rb ← *base; tmp ← #1; tmp ← base + tmp; rs ← *tmp; tmp ← #8; sBase ← base + tmp;
        rsb ← idx / rs; rblk ← idx / rb; rrem ← idx % rb; tmp ← #2; tmp ← base + tmp;
        sLen ← *tmp; tmp ← #5; tmp ← base + tmp; tmp ← *tmp; sPos ← rsb * sLen;
        sPos ← tmp + sPos]) x x1 17 ∧
      x1.regs BinRankReg.base = addr ∧ x1.regs BinRankReg.idx = i ∧
      x1.regs BinRankReg.rb = b ∧ x1.regs BinRankReg.rs = s ∧
      x1.regs BinRankReg.rblk = i / b ∧ x1.regs BinRankReg.rrem = i % b ∧
      x1.regs BinRankReg.sBase = addr + 8 ∧ x1.regs BinRankReg.sLen = wN ∧
      x1.regs BinRankReg.sPos = offS + i / s * wN ∧ x1.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf2 : Fits w 2 := hfit 2 (by omega)
  have hf5 : Fits w 5 := hfit 5 (by omega)
  have hf8 : Fits w 8 := hfit 8 (by omega)
  have hfb1 : Fits w (addr + 1) := hfit _ (by omega)
  have hfb2 : Fits w (addr + 2) := hfit _ (by omega)
  have hfb5 : Fits w (addr + 5) := hfit _ (by omega)
  have hfb8 : Fits w (addr + 8) := hfit _ (by omega)
  have hfsb : Fits w (i / s) := hfit _ (by have := Nat.div_le_self i s; omega)
  have hfblk : Fits w (i / b) := hfit _ (by have := Nat.div_le_self i b; omega)
  have hfrem : Fits w (i % b) := hfit _ (by have := Nat.mod_le i b; omega)
  have hfmul : Fits w (i / s * wN) := hfit _ (by omega)
  have hfpos : Fits w (offS + i / s * wN) := hfit _ (by omega)
  wram_exec [hbase, hidx, hm0, hm1, hm2, hm5, hf1, hf2, hf5, hf8, hfb1, hfb2, hfb5, hfb8,
    hfsb, hfblk, hfrem, hfmul, hfpos]
  wram_simp [hbase, hidx]

/-- Straight-line phase 2 of `binRank1Code`. -/
private lemma binRank_p2 {w addr i b blk rem vSuper wS offB bound : ℕ} {x2 : Data 20}
    (hbound : bound < 2 ^ w)
    (h1 : addr + 6 ≤ bound) (h2 : offB + blk * wS ≤ bound)
    (h2_out : x2.regs BinRankReg.sOut = vSuper) (h2_base : x2.regs BinRankReg.base = addr)
    (h2_idx : x2.regs BinRankReg.idx = i) (h2_rb : x2.regs BinRankReg.rb = b)
    (h2_rblk : x2.regs BinRankReg.rblk = blk) (h2_rrem : x2.regs BinRankReg.rrem = rem)
    (h2_sBase : x2.regs BinRankReg.sBase = addr + 8)
    (hm3 : x2.mem (addr + 3) = wS) (hm6 : x2.mem (addr + 6) = offB) :
    ∃ x3, ExecWithin w (open BinRankReg in ram[
        racc ← sOut; tmp ← #3; tmp ← base + tmp; sLen ← *tmp; tmp ← #6; tmp ← base + tmp;
        tmp ← *tmp; sPos ← rblk * sLen; sPos ← tmp + sPos]) x2 x3 9 ∧
      x3.regs BinRankReg.base = addr ∧ x3.regs BinRankReg.idx = i ∧
      x3.regs BinRankReg.rb = b ∧ x3.regs BinRankReg.rblk = blk ∧
      x3.regs BinRankReg.rrem = rem ∧ x3.regs BinRankReg.racc = vSuper ∧
      x3.regs BinRankReg.sBase = addr + 8 ∧ x3.regs BinRankReg.sLen = wS ∧
      x3.regs BinRankReg.sPos = offB + blk * wS ∧ x3.mem = x2.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf3 : Fits w 3 := hfit 3 (by omega)
  have hf6 : Fits w 6 := hfit 6 (by omega)
  have hfb3 : Fits w (addr + 3) := hfit _ (by omega)
  have hfb6 : Fits w (addr + 6) := hfit _ (by omega)
  have hfmul : Fits w (blk * wS) := hfit _ (by omega)
  have hfpos : Fits w (offB + blk * wS) := hfit _ (by omega)
  wram_exec [h2_out, h2_base, h2_rblk, hm3, hm6, hf3, hf6, hfb3, hfb6, hfmul, hfpos]
  wram_simp [h2_base, h2_idx, h2_rb, h2_rblk, h2_rrem, h2_sBase]

/-- Straight-line phase 3 of `binRank1Code`. -/
private lemma binRank_p3 {w addr i b blk rem vSuper vBlock bound : ℕ} {x4 : Data 20}
    (hbound : bound < 2 ^ w)
    (h1 : vSuper + vBlock ≤ bound) (h2 : blk * b ≤ bound)
    (h4_base : x4.regs BinRankReg.base = addr) (h4_idx : x4.regs BinRankReg.idx = i)
    (h4_rb : x4.regs BinRankReg.rb = b) (h4_rblk : x4.regs BinRankReg.rblk = blk)
    (h4_rrem : x4.regs BinRankReg.rrem = rem) (h4_racc : x4.regs BinRankReg.racc = vSuper)
    (h4_out : x4.regs BinRankReg.sOut = vBlock) (h4_sBase : x4.regs BinRankReg.sBase = addr + 8) :
    ∃ x5, ExecWithin w (open BinRankReg in ram[racc ← racc + sOut; sLen ← rb; sPos ← rblk * rb])
        x4 x5 3 ∧
      x5.regs BinRankReg.base = addr ∧ x5.regs BinRankReg.idx = i ∧
      x5.regs BinRankReg.rb = b ∧ x5.regs BinRankReg.rrem = rem ∧
      x5.regs BinRankReg.racc = vSuper + vBlock ∧ x5.regs BinRankReg.sBase = addr + 8 ∧
      x5.regs BinRankReg.sLen = b ∧ x5.regs BinRankReg.sPos = blk * b ∧ x5.mem = x4.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hfacc : Fits w (vSuper + vBlock) := hfit _ h1
  have hfpos : Fits w (blk * b) := hfit _ h2
  wram_exec [h4_racc, h4_out, h4_rb, h4_rblk, hfacc, hfpos]
  wram_simp [h4_base, h4_idx, h4_rb, h4_rrem, h4_sBase]

/-- Straight-line phase 4 of `binRank1Code`. -/
private lemma binRank_p4 {w addr i b rem word vAcc wB offF bound : ℕ} {x6 : Data 20}
    (hbound : bound < 2 ^ w) (hwB_pos : 1 ≤ wB)
    (h1 : addr + 7 ≤ bound) (h2 : b + 1 ≤ bound)
    (h3 : offF + (word * (b + 1) + rem) * wB ≤ bound)
    (h6_base : x6.regs BinRankReg.base = addr) (h6_idx : x6.regs BinRankReg.idx = i)
    (h6_rb : x6.regs BinRankReg.rb = b) (h6_rrem : x6.regs BinRankReg.rrem = rem)
    (h6_racc : x6.regs BinRankReg.racc = vAcc) (h6_out : x6.regs BinRankReg.sOut = word)
    (h6_sBase : x6.regs BinRankReg.sBase = addr + 8)
    (hm4 : x6.mem (addr + 4) = wB) (hm7 : x6.mem (addr + 7) = offF) :
    ∃ x7, ExecWithin w (open BinRankReg in ram[
        tmp ← #1; tmp ← rb + tmp; sPos ← sOut * tmp; sPos ← sPos + rrem;
        tmp ← #4; tmp ← base + tmp; sLen ← *tmp; sPos ← sPos * sLen;
        tmp ← #7; tmp ← base + tmp; tmp ← *tmp; sPos ← tmp + sPos]) x6 x7 12 ∧
      x7.regs BinRankReg.base = addr ∧ x7.regs BinRankReg.idx = i ∧
      x7.regs BinRankReg.racc = vAcc ∧ x7.regs BinRankReg.sBase = addr + 8 ∧
      x7.regs BinRankReg.sLen = wB ∧
      x7.regs BinRankReg.sPos = offF + (word * (b + 1) + rem) * wB ∧ x7.mem = x6.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun v hv ↦ by change v < 2 ^ w; omega
  refine WP.exists_execWithin ?_
  have hf1 : Fits w 1 := hfit 1 (by omega)
  have hf4 : Fits w 4 := hfit 4 (by omega)
  have hf7 : Fits w 7 := hfit 7 (by omega)
  have hfb4 : Fits w (addr + 4) := hfit _ (by omega)
  have hfb7 : Fits w (addr + 7) := hfit _ (by omega)
  have hfb1 : Fits w (b + 1) := hfit _ h2
  have hfw2_le : word * (b + 1) + rem ≤ (word * (b + 1) + rem) * wB :=
    Nat.le_mul_of_pos_right _ hwB_pos
  have hfw1 : Fits w (word * (b + 1)) := hfit _ (by omega)
  have hfw2 : Fits w (word * (b + 1) + rem) := hfit _ (by omega)
  have hfw3 : Fits w ((word * (b + 1) + rem) * wB) := hfit _ (by omega)
  have hfw4 : Fits w (offF + (word * (b + 1) + rem) * wB) := hfit _ h3
  wram_exec [h6_rb, h6_out, h6_rrem, h6_base, hm4, hm7,
    hf1, hf4, hf7, hfb4, hfb7, hfb1, hfw1, hfw2, hfw3, hfw4]
  wram_simp [h6_base, h6_idx, h6_racc, h6_sBase]

/-- Straight-line phase 5 of `binRank1Code`. -/
private lemma binRank_p5 {w addr i vAcc vFR bound : ℕ} {x8 : Data 20}
    (hbound : bound < 2 ^ w) (h1 : vAcc + vFR ≤ bound)
    (h8_base : x8.regs BinRankReg.base = addr) (h8_idx : x8.regs BinRankReg.idx = i)
    (h8_racc : x8.regs BinRankReg.racc = vAcc) (h8_out : x8.regs BinRankReg.sOut = vFR) :
    ∃ y, ExecWithin w (open BinRankReg in ram[out ← racc + sOut]) x8 y 1 ∧
      y.regs BinRankReg.out = vAcc + vFR ∧ y.regs BinRankReg.base = addr ∧
      y.regs BinRankReg.idx = i ∧ y.mem = x8.mem := by
  refine WP.exists_execWithin ?_
  have hf : Fits w (vAcc + vFR) := by change vAcc + vFR < 2 ^ w; omega
  wram_exec [h8_racc, h8_out, hf]
  wram_simp [h8_base, h8_idx]

/-- Existential query specification bundling `binRank_slices` + `binRank1_decomp` into plain `ℕ`
values so `binRank1Code_exec` never unfolds `buildBinRankData`. -/
private lemma binRank_query_spec (B : List Bool) {i : ℕ} (hi : i ≤ B.length) :
    let N := B.length
    let b := rankBlockSize N
    let s := rankSuperSize N
    let wN := bitWidth N
    let wS := bitWidth s
    let wB := bitWidth b
    let bits := (buildBinRankData B).bits
    ∃ vSuper vBlock word vFR : ℕ,
      vSuper + vBlock + vFR = bitRank1 B i ∧
      binRankOffSuper N + (i / s) * wN + wN ≤ bits.length ∧
      bitsToNat ((bits.drop (binRankOffSuper N + (i / s) * wN)).take wN) = vSuper ∧
      binRankOffBlock N + (i / b) * wS + wS ≤ bits.length ∧
      bitsToNat ((bits.drop (binRankOffBlock N + (i / b) * wS)).take wS) = vBlock ∧
      (i / b) * b + b ≤ bits.length ∧
      bitsToNat ((bits.drop ((i / b) * b)).take b) = word ∧
      binRankOffFR N + (word * (b + 1) + i % b) * wB + wB ≤ bits.length ∧
      bitsToNat ((bits.drop (binRankOffFR N + (word * (b + 1) + i % b) * wB)).take wB) = vFR ∧
      N ≤ bits.length ∧ b + 1 ≤ bits.length := by
  dsimp only
  obtain ⟨⟨hs1, hs2⟩, ⟨hb1, hb2⟩, ⟨hr1, hr2⟩, ⟨hf1, hf2⟩⟩ := binRank_slices B hi
  have hdec := binRank1_decomp B hi
  have hlenD := length_buildBinRankData_bits B
  have hb_pos : 1 ≤ rankBlockSize B.length := by dsimp [rankBlockSize]; omega
  have hwB_pos : 1 ≤ bitWidth (rankBlockSize B.length) := one_le_bitWidth _
  have hN_le : B.length ≤ (buildBinRankData B).bits.length := by
    dsimp only [binRankOffFR, binRankOffBlock, binRankOffSuper] at hlenD
    have hlt : B.length < (B.length / rankBlockSize B.length + 1) * rankBlockSize B.length := by
      have := Nat.lt_div_mul_add (by omega : 0 < rankBlockSize B.length) (a := B.length)
      linarith [Nat.add_mul (B.length / rankBlockSize B.length) 1 (rankBlockSize B.length)]
    omega
  have hb1_le : rankBlockSize B.length + 1 ≤ (buildBinRankData B).bits.length := by
    dsimp only at hlenD
    have h2b : 1 ≤ 2 ^ rankBlockSize B.length := Nat.one_le_two_pow
    have h1 : rankBlockSize B.length + 1 ≤
        2 ^ rankBlockSize B.length * (rankBlockSize B.length + 1) *
          bitWidth (rankBlockSize B.length) := by
      calc rankBlockSize B.length + 1
          = 1 * (rankBlockSize B.length + 1) * 1 := by ring
        _ ≤ 2 ^ rankBlockSize B.length * (rankBlockSize B.length + 1) *
              bitWidth (rankBlockSize B.length) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h2b) hwB_pos
    omega
  exact ⟨_, _, _, _, hdec, hs1, hs2, hb1, hb2, hr1, hr2, hf1, hf2, hN_le, hb1_le⟩

/-- Plain-`ℕ` driver for `binRank1Code`, isolating `ExecWithin` from `buildBinRankData`. -/
private lemma binRank1Code_exec_core
    {w addr i N b s wN wS wB offS offB offF vSuper vBlock word vFR ans : ℕ}
    {bits : List Bool} {x : Data 20}
    (hw : 4 ≤ w)
    (hbound : addr + bits.length + 16 < 2 ^ w)
    (hi : i ≤ N) (hans_le : ans ≤ N)
    (hb_pos : 1 ≤ b) (hwN_pos : 1 ≤ wN) (hwS_pos : 1 ≤ wS) (hwB_pos : 1 ≤ wB)
    (hwN_lt : wN < w) (hb_lt : b < w) (hwS_lt : wS < w) (hwB_lt : wB < w)
    (hN_le : N ≤ bits.length) (hb1_le : b + 1 ≤ bits.length)
    (hsum : vSuper + vBlock + vFR = ans)
    (hs1 : offS + (i / s) * wN + wN ≤ bits.length)
    (hs2 : bitsToNat ((bits.drop (offS + (i / s) * wN)).take wN) = vSuper)
    (hb1 : offB + (i / b) * wS + wS ≤ bits.length)
    (hb2 : bitsToNat ((bits.drop (offB + (i / b) * wS)).take wS) = vBlock)
    (hr1 : (i / b) * b + b ≤ bits.length)
    (hr2 : bitsToNat ((bits.drop ((i / b) * b)).take b) = word)
    (hf1 : offF + (word * (b + 1) + i % b) * wB + wB ≤ bits.length)
    (hf2 : bitsToNat ((bits.drop (offF + (word * (b + 1) + i % b) * wB)).take wB) = vFR)
    (hm0 : x.mem addr = b) (hm1 : x.mem (addr + 1) = s)
    (hm2 : x.mem (addr + 2) = wN) (hm3 : x.mem (addr + 3) = wS)
    (hm4 : x.mem (addr + 4) = wB) (hm5 : x.mem (addr + 5) = offS)
    (hm6 : x.mem (addr + 6) = offB) (hm7 : x.mem (addr + 7) = offF)
    (hbitsAt : BitsAt (addr + 8) w bits x.mem)
    (hbase : x.regs BinRankReg.base = addr)
    (hidx : x.regs BinRankReg.idx = i) :
    ∃ y, ExecWithin w binRank1Code x y 120 ∧
      y.regs BinRankReg.out = ans ∧
      y.regs BinRankReg.base = addr ∧
      y.regs BinRankReg.idx = i ∧
      y.mem = x.mem := by
  have hle_b : ∀ v, v ≤ bits.length → v ≤ addr + bits.length + 16 :=
    fun v hv ↦ le_trans hv (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hfit_b : ∀ v, v ≤ bits.length → Fits w v :=
    fun v hv ↦ lt_of_le_of_lt (hle_b v hv) hbound
  have haddr8 : addr + 8 ≤ addr + bits.length + 16 := by
    calc addr + 8 ≤ addr + bits.length + 8 := Nat.add_le_add_right (Nat.le_add_right _ _) 8
      _ ≤ addr + bits.length + 16 := Nat.add_le_add_left (by decide) _
  have haddr7 : addr + 7 ≤ addr + bits.length + 16 :=
    le_trans (Nat.add_le_add_left (by decide) _) haddr8
  have haddr6 : addr + 6 ≤ addr + bits.length + 16 :=
    le_trans (Nat.add_le_add_left (by decide) _) haddr8
  have hfit_addr : Fits w (addr + 8 + wordCount w bits.length) := by
    have hw1 : 1 ≤ w := le_trans (by decide) hw
    have hwc := wordCount_le (nBits := bits.length) hw1
    have h1 : addr + 8 + wordCount w bits.length ≤ addr + bits.length + 16 := by
      have h2 : addr + 8 + (bits.length + 1) = addr + bits.length + 9 := by ring
      calc addr + 8 + wordCount w bits.length
          ≤ addr + 8 + (bits.length + 1) := Nat.add_le_add_left hwc _
        _ = addr + bits.length + 9 := h2
        _ ≤ addr + bits.length + 16 := Nat.add_le_add_left (by decide) _
    exact lt_of_le_of_lt h1 hbound
  unfold binRank1Code
  rcases binRank_p1 hbound haddr8 (hle_b _ (le_trans hi hN_le))
      (hle_b _ (le_trans (Nat.le_add_right _ _) hs1)) hbase hidx hm0 hm1 hm2 hm5 with
    ⟨x1, hx1, h1_base, h1_idx, h1_rb, _, h1_rblk, h1_rrem, h1_sBase, h1_sLen, h1_sPos, h1_mem⟩
  rcases binRank_callRead hw hwN_pos hwN_lt hs1 (h1_mem ▸ hbitsAt) hfit_addr
      (hfit_b _ hs1) h1_sBase h1_sPos h1_sLen with
    ⟨x2, hx2, h2_out, h2_sBase, h2_keep, h2_mem⟩
  rw [hs2] at h2_out
  rw [h1_mem] at h2_mem
  rcases binRank_p2 hbound haddr6 (hle_b _ (le_trans (Nat.le_add_right _ _) hb1)) h2_out
      ((h2_keep _ (by decide)).trans h1_base) ((h2_keep _ (by decide)).trans h1_idx)
      ((h2_keep _ (by decide)).trans h1_rb) ((h2_keep _ (by decide)).trans h1_rblk)
      ((h2_keep _ (by decide)).trans h1_rrem) h2_sBase (h2_mem ▸ hm3) (h2_mem ▸ hm6) with
    ⟨x3, hx3, h3_base, h3_idx, h3_rb, h3_rblk, h3_rrem, h3_racc, h3_sBase, h3_sLen, h3_sPos, h3_mem⟩
  rw [h2_mem] at h3_mem
  rcases binRank_callRead hw hwS_pos hwS_lt hb1 (h3_mem ▸ hbitsAt) hfit_addr
      (hfit_b _ hb1) h3_sBase h3_sPos h3_sLen with
    ⟨x4, hx4, h4_out, h4_sBase, h4_keep, h4_mem⟩
  rw [hb2] at h4_out
  rw [h3_mem] at h4_mem
  have hvSB_le : vSuper + vBlock ≤ ans := hsum ▸ Nat.le_add_right _ _
  rcases binRank_p3 hbound (hle_b _ (le_trans hvSB_le (le_trans hans_le hN_le)))
      (hle_b _ (le_trans (Nat.le_add_right _ _) hr1))
      ((h4_keep _ (by decide)).trans h3_base) ((h4_keep _ (by decide)).trans h3_idx)
      ((h4_keep _ (by decide)).trans h3_rb) ((h4_keep _ (by decide)).trans h3_rblk)
      ((h4_keep _ (by decide)).trans h3_rrem) ((h4_keep _ (by decide)).trans h3_racc)
      h4_out h4_sBase with
    ⟨x5, hx5, h5_base, h5_idx, h5_rb, h5_rrem, h5_racc, h5_sBase, h5_sLen, h5_sPos, h5_mem⟩
  rw [h4_mem] at h5_mem
  rcases binRank_callRead hw hb_pos hb_lt hr1 (h5_mem ▸ hbitsAt) hfit_addr
      (hfit_b _ hr1) h5_sBase h5_sPos h5_sLen with
    ⟨x6, hx6, h6_out, h6_sBase, h6_keep, h6_mem⟩
  rw [hr2] at h6_out
  rw [h5_mem] at h6_mem
  rcases binRank_p4 hbound hwB_pos haddr7 (hle_b _ hb1_le)
      (hle_b _ (le_trans (Nat.le_add_right _ _) hf1))
      ((h6_keep _ (by decide)).trans h5_base) ((h6_keep _ (by decide)).trans h5_idx)
      ((h6_keep _ (by decide)).trans h5_rb) ((h6_keep _ (by decide)).trans h5_rrem)
      ((h6_keep _ (by decide)).trans h5_racc) h6_out h6_sBase (h6_mem ▸ hm4) (h6_mem ▸ hm7) with
    ⟨x7, hx7, h7_base, h7_idx, h7_racc, h7_sBase, h7_sLen, h7_sPos, h7_mem⟩
  rw [h6_mem] at h7_mem
  rcases binRank_callRead hw hwB_pos hwB_lt hf1 (h7_mem ▸ hbitsAt) hfit_addr
      (hfit_b _ hf1) h7_sBase h7_sPos h7_sLen with
    ⟨x8, hx8, h8_out, _, h8_keep, h8_mem⟩
  rw [hf2] at h8_out
  rw [h7_mem] at h8_mem
  rcases binRank_p5 hbound (hle_b _ (le_trans (hsum ▸ le_rfl) (le_trans hans_le hN_le)))
      ((h8_keep _ (by decide)).trans h7_base) ((h8_keep _ (by decide)).trans h7_idx)
      ((h8_keep _ (by decide)).trans h7_racc) h8_out with
    ⟨y, hy, hy_out, hy_base, hy_idx, hy_mem⟩
  rw [h8_mem] at hy_mem
  have hseq := hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq hy)))))))
  exact ⟨y, hseq.mono (by decide), hy_out.trans hsum, hy_base, hy_idx, hy_mem⟩

/-- `binRank1Code` computes `bitRank1 B i` in at most `120` Word-RAM instructions without
modifying memory or the input registers `base`, `idx`. -/
theorem binRank1Code_exec {w addr i : ℕ} {B : List Bool} {x : Data 20}
    (hw : 4 ≤ w)
    (hbits_fit : Fits w (addr + (buildBinRankData B).bits.length + 16))
    (hwidth_lt : bitWidth B.length < w)
    (hb_lt : rankBlockSize B.length < w)
    (hs_lt : bitWidth (rankSuperSize B.length) < w)
    (hwb_lt : bitWidth (rankBlockSize B.length) < w)
    (hi : i ≤ B.length)
    (hlayout : BinRankAt addr w B x.mem)
    (hbase : x.regs BinRankReg.base = addr)
    (hidx : x.regs BinRankReg.idx = i) :
    ∃ y, ExecWithin w binRank1Code x y 120 ∧
      y.regs BinRankReg.out = bitRank1 B i ∧
      y.regs BinRankReg.base = addr ∧
      y.regs BinRankReg.idx = i ∧
      y.mem = x.mem := by
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hbitsAt⟩ := hlayout
  obtain ⟨vSuper, vBlock, word, vFR, hsum, hs1, hs2, hb1, hb2, hr1, hr2, hf1, hf2, hN_le, hb1_le⟩ :=
    binRank_query_spec B hi
  have hb_pos : 1 ≤ rankBlockSize B.length := by dsimp [rankBlockSize]; omega
  exact binRank1Code_exec_core hw hbits_fit hi ((bitRank1_le B i).trans hi)
    hb_pos (one_le_bitWidth _) (one_le_bitWidth _) (one_le_bitWidth _)
    hwidth_lt hb_lt hs_lt hwb_lt hN_le hb1_le hsum
    hs1 hs2 hb1 hb2 hr1 hr2 hf1 hf2 (by simpa using hm0) hm1 hm2 hm3 hm4 hm5 hm6 hm7
    hbitsAt hbase hidx

/-- Explicit bit-overhead bound for `buildBinRankData B` valid for all `N ≥ 16`:
`(buildBinRankData B).bits.length ≤ N + 16 * N * (Nat.log 2 (Nat.log 2 N) + 2) / Nat.log 2 N +
  Nat.sqrt N * (Nat.log 2 N + 2) ^ 2 + 4 * Nat.log 2 N + 8`. -/
theorem binRankBits_le (B : List Bool) (hN : 16 ≤ B.length) :
    let N := B.length
    let L := Nat.log 2 N
    (buildBinRankData B).bits.length ≤
      N + 16 * N * (Nat.log 2 L + 2) / L + Nat.sqrt N * (L + 2) ^ 2 + 4 * L + 8 := by
  dsimp only
  set N := B.length
  set L := Nat.log 2 N
  set b := rankBlockSize N
  set s := rankSuperSize N
  have hL4 : 4 ≤ L := by
    have : Nat.log 2 16 ≤ Nat.log 2 N := Nat.log_mono_right hN
    have h16 : Nat.log 2 16 = 4 := by decide
    omega
  have hb_eq : b = L / 2 := by dsimp [b, rankBlockSize]; omega
  have hb_ge2 : 2 ≤ b := by omega
  have hb_le : b ≤ L := by omega
  have hk_eq : rankBlocksPerSuper N = L := by dsimp [rankBlocksPerSuper]; omega
  have hs_eq : s = b * L := by dsimp [s, rankSuperSize]; rw [hk_eq]
  have hs_le : s ≤ L * L := by rw [hs_eq]; exact Nat.mul_le_mul_right L hb_le
  have hs_pos : 1 ≤ s := by rw [hs_eq]; nlinarith
  have h2b_le_sqrt : 2 ^ b ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    calc 2 ^ b * 2 ^ b = 2 ^ (b + b) := (pow_add 2 b b).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hraw : (N / b + 1) * b ≤ N + L := by
    have h1 : N / b * b ≤ N := Nat.div_mul_le_self N b
    have h2 : (N / b + 1) * b = N / b * b + b := by ring
    omega
  have hsup : (N / s + 1) * bitWidth N ≤ 4 * N / L + L + 1 := by
    rw [bitWidth_eq]
    have hL_le2b : L ≤ 2 * b + 1 := by omega
    have hmul : N / s * (L + 1) ≤ 4 * N / L := by
      have h1 : N / s * s ≤ N := Nat.div_mul_le_self N s
      have h2 : L * (L + 1) ≤ 4 * s := by rw [hs_eq]; nlinarith
      have h3 : N / s * (L + 1) * L ≤ 4 * N := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr h3
    have hstep : (N / s + 1) * (L + 1) = N / s * (L + 1) + (L + 1) := by ring
    change (N / s + 1) * (L + 1) ≤ 4 * N / L + L + 1
    omega
  have hlog_s : bitWidth s ≤ 2 * Nat.log 2 L + 3 := by
    rw [bitWidth_eq]
    have hlt : s < 2 ^ (2 * Nat.log 2 L + 2) := by
      have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
      calc s ≤ L * L := hs_le
        _ < 2 ^ (Nat.log 2 L + 1) * 2 ^ (Nat.log 2 L + 1) := Nat.mul_lt_mul'' hL_lt hL_lt
        _ = 2 ^ (2 * Nat.log 2 L + 2) := by rw [← pow_add]; congr 1; omega
    have hlog := Nat.log_lt_of_lt_pow (by omega : s ≠ 0) hlt
    omega
  have hblk : (N / b + 1) * bitWidth s ≤
      12 * N * (Nat.log 2 L + 2) / L + 2 * L + 3 := by
    have h1 : N / b * b ≤ N := Nat.div_mul_le_self N b
    have h2 : L ≤ 3 * b := by omega
    have h3 : N / b * L ≤ 3 * N := by nlinarith
    have h4 : N / b * bitWidth s * L ≤ 12 * N * (Nat.log 2 L + 2) := by nlinarith
    have h5 : N / b * bitWidth s ≤ 12 * N * (Nat.log 2 L + 2) / L :=
      (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr h4
    have hlogL_le : Nat.log 2 L ≤ L := Nat.log_le_self 2 L
    have : (N / b + 1) * bitWidth s = N / b * bitWidth s + bitWidth s := by ring
    omega
  have hfr : 2 ^ b * (b + 1) * bitWidth b ≤ Nat.sqrt N * (L + 2) ^ 2 := by
    have hwb_le : bitWidth b ≤ L + 2 := by
      rw [bitWidth_eq]; have := Nat.log_le_self 2 b; omega
    have hb1_le : b + 1 ≤ L + 2 := by omega
    calc 2 ^ b * (b + 1) * bitWidth b
        ≤ Nat.sqrt N * (L + 2) * (L + 2) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul h2b_le_sqrt hb1_le) hwb_le
      _ = Nat.sqrt N * (L + 2) ^ 2 := by ring
  have hsum_div : 4 * N / L + 12 * N * (Nat.log 2 L + 2) / L ≤
      16 * N * (Nat.log 2 L + 2) / L := by
    have h1 : 4 * N / L * L ≤ 4 * N := Nat.div_mul_le_self _ _
    have h2 : 12 * N * (Nat.log 2 L + 2) / L * L ≤ 12 * N * (Nat.log 2 L + 2) :=
      Nat.div_mul_le_self _ _
    have h3 : (4 * N / L + 12 * N * (Nat.log 2 L + 2) / L) * L ≤
        16 * N * (Nat.log 2 L + 2) := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr h3
  rw [length_buildBinRankData_bits B]
  change (N / b + 1) * b + (N / s + 1) * bitWidth N + (N / b + 1) * bitWidth s +
      2 ^ b * (b + 1) * bitWidth b ≤ _
  omega

/-- Constant bit-length bound for `buildBinRankData B` when `B.length < 16`. -/
theorem binRankBits_le_small {B : List Bool} (hB : B.length < 16) :
    (buildBinRankData B).bits.length ≤ 400 := by
  rw [length_buildBinRankData_bits]
  set N := B.length
  have hlog : Nat.log 2 N ≤ 3 := by
    by_cases h0 : N = 0
    · simp [h0]
    · have h1 : Nat.log 2 N < 4 := Nat.log_lt_of_lt_pow h0 (by omega : N < 2 ^ 4); omega
  have hb : rankBlockSize N = 1 := by dsimp [rankBlockSize]; omega
  have hbps : rankBlocksPerSuper N ≤ 3 := by dsimp [rankBlocksPerSuper]; omega
  have hs : rankSuperSize N ≤ 3 := by dsimp [rankSuperSize]; rw [hb]; omega
  have hs_pos : 1 ≤ rankSuperSize N := by dsimp [rankSuperSize, rankBlocksPerSuper]; rw [hb]; omega
  have hwN : bitWidth N ≤ 4 := by rw [bitWidth_eq]; omega
  have hwS : bitWidth (rankSuperSize N) ≤ 3 := by
    rw [bitWidth_eq]
    have h1 : Nat.log 2 (rankSuperSize N) < 2 :=
      Nat.log_lt_of_lt_pow (by omega) (by omega : _ < 2 ^ 2)
    omega
  have hwB : bitWidth 1 = 1 := by rw [bitWidth_eq]; simp
  rw [hb, hwB]
  have h1 : N / rankSuperSize N ≤ N := Nat.div_le_self _ _
  have h2 : (N / rankSuperSize N + 1) * bitWidth N ≤ 16 * 4 := Nat.mul_le_mul (by omega) hwN
  have h3 : (N / 1 + 1) * bitWidth (rankSuperSize N) ≤ 16 * 3 := Nat.mul_le_mul (by omega) hwS
  omega

end Papers.arxiv_2311_02427
