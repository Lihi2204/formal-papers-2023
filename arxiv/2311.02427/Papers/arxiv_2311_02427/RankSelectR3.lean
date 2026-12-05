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

public import Papers.arxiv_2311_02427.RankSelectData
public import Papers.arxiv_2311_02427.BinarySelect
public import Papers.arxiv_2311_02427.PermDS

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Alphabet Chunked Permutation Word-RAM Operations (Lemma 8, Regime 3)

This module constructs the `Cslib.WordRAM` memory layouts `R3ChunkAt` and `R3At`, disjoint
packer `packR3Mem`, and fixed `Cslib.WordRAM.Code .standard 52` query programs for Regime 3 of
Lemma 8 (`lem:rankselect`, Golynski–Munro–Rao 2006):

* `r3SelectCode`: worst-case `O(1)` (`≤ 1,200` Word-RAM instructions, zero loops) `select(c, k)`.
* `r3AccessCode`: worst-case `O(log log A)` (`≤ 600 + 140 * r3PermParam A`) `access(i)`.
* `r3RankCode`: worst-case `O(log log A)`
  (`≤ 1,700 + 180 * (Nat.log 2 (r3XFastBits A) + 2) + 55 * (Nat.log 2 (r3SampleStep A) + 2)`)
  `rank(c, i)`.

## Main definitions

* `Papers.arxiv_2311_02427.R3ChunkAt`, `R3At`, `packR3Mem`, `r3Words`, `R3Fits`: chunked
  Word-RAM memory layout and word-size fit predicate.
* `Papers.arxiv_2311_02427.r3SelectCode`, `r3AccessCode`: fixed Word-RAM select/access
  programs (see `RankSelectR3Rank` for `r3RankCode`).

## Main results

* `Papers.arxiv_2311_02427.packR3Mem_spec`, `r3At_of_eq_on`, `packR3Mem_eq_of_outside`:
  memory-packing and disjointness theorems.
* `Papers.arxiv_2311_02427.r3SelectCode_exec`, `r3AccessCode_exec`:
  worst-case Word-RAM correctness and complexity theorems.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Per-Chunk Memory Layout `R3ChunkAt` -/

/-- Word address of chunk `r`'s `A_r` `select1` structure inside chunk base `addr`. -/
@[expose] noncomputable def r3ChunkA1Addr (addr : ℕ) : ℕ := addr + 6

/-- Word address of chunk `r`'s `A_r` `select0` structure inside chunk base `addr`. -/
@[expose] noncomputable def r3ChunkA0Addr (addr w A : ℕ) (S : List ℕ) (r : ℕ) : ℕ :=
  r3ChunkA1Addr addr + binSelectWords w (r3ChunkA A S r)

/-- Word address of chunk `r`'s bucket permutation structure inside chunk base `addr`. -/
@[expose] noncomputable def r3ChunkPermAddr (addr w A : ℕ) (S : List ℕ) (r : ℕ) : ℕ :=
  r3ChunkA0Addr addr w A S r + binSelectWords w ((r3ChunkA A S r).map (!·))

/-- Word address of chunk `r`'s X-fast trie structure inside chunk base `addr`. -/
@[expose] noncomputable def r3ChunkXFAddr (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (r : ℕ) : ℕ :=
  r3ChunkPermAddr addr w A S r + permWords w (r3ChunkPerm hS r) (r3PermParam A)

/-- Word address of chunk `r`'s bit-packed sample offsets inside chunk base `addr`. -/
@[expose] noncomputable def r3ChunkOffsAddr (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (r : ℕ) : ℕ :=
  r3ChunkXFAddr addr w A S hS r +
    xfastWords w (r3XFastBits A) (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r))

/-- Total `w`-bit words occupied by chunk `r`. -/
@[expose] noncomputable def r3ChunkWords (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (r : ℕ) : ℕ :=
  r3ChunkOffsAddr 0 w A S hS r +
    wordCount w (encodeArray (bitWidth A) (r3SampleOffs A (r3Chunk A S r))).length

theorem r3ChunkWords_ge_six (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    6 ≤ r3ChunkWords w A S hS r := by
  dsimp only [r3ChunkWords, r3ChunkOffsAddr, r3ChunkXFAddr, r3ChunkPermAddr,
    r3ChunkA0Addr, r3ChunkA1Addr]; omega

theorem r3ChunkOffsAddr_shift (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkOffsAddr addr w A S hS r = addr + r3ChunkOffsAddr 0 w A S hS r := by
  dsimp only [r3ChunkOffsAddr, r3ChunkXFAddr, r3ChunkPermAddr, r3ChunkA0Addr, r3ChunkA1Addr]
  omega

/-- Per-chunk Word-RAM layout predicate (`6`-word header + `A_r` select1/select0 + `PermAt` +
`XFastAt` + bit-packed `sampleOffs`). -/
@[expose] def R3ChunkAt (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  let Ar := r3ChunkA A S r
  let T := r3Chunk A S r
  mem (addr + 0) = r3ChunkA1Addr addr ∧
  mem (addr + 1) = r3ChunkA0Addr addr w A S r ∧
  mem (addr + 2) = r3ChunkPermAddr addr w A S r ∧
  mem (addr + 3) = r3ChunkXFAddr addr w A S hS r ∧
  mem (addr + 4) = r3ChunkOffsAddr addr w A S hS r ∧
  mem (addr + 5) = bitWidth A ∧
  BinSelectAt (r3ChunkA1Addr addr) w Ar mem ∧
  BinSelectAt (r3ChunkA0Addr addr w A S r) w (Ar.map (!·)) mem ∧
  PermAt (r3ChunkPermAddr addr w A S r) w (r3ChunkPerm hS r) (r3PermParam A) mem ∧
  XFastAt (r3ChunkXFAddr addr w A S hS r) w (r3XFastBits A)
    (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)) mem ∧
  BitsAt (r3ChunkOffsAddr addr w A S hS r) w (encodeArray (bitWidth A) (r3SampleOffs A T)) mem

/-- Disjoint packer for chunk `r` into `[addr, addr + r3ChunkWords w A S hS r)`. -/
noncomputable def packR3ChunkMem (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let Ar := r3ChunkA A S r
  let T := r3Chunk A S r
  let m1 := packBitsMem (r3ChunkOffsAddr addr w A S hS r) w
    (encodeArray (bitWidth A) (r3SampleOffs A T)) mem
  let m2 := packXFastMem (r3ChunkXFAddr addr w A S hS r) w (r3XFastBits A)
    (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)) m1
  let m3 := packPermMem (r3ChunkPermAddr addr w A S r) w (r3ChunkPerm hS r) (r3PermParam A) m2
  let m4 := packBinSelectMem (r3ChunkA0Addr addr w A S r) w (Ar.map (!·)) m3
  let m5 := packBinSelectMem (r3ChunkA1Addr addr) w Ar m4
  fun a ↦
    if a = addr + 0 then r3ChunkA1Addr addr
    else if a = addr + 1 then r3ChunkA0Addr addr w A S r
    else if a = addr + 2 then r3ChunkPermAddr addr w A S r
    else if a = addr + 3 then r3ChunkXFAddr addr w A S hS r
    else if a = addr + 4 then r3ChunkOffsAddr addr w A S hS r
    else if a = addr + 5 then bitWidth A
    else m5 a

theorem packR3ChunkMem_eq_of_outside {addr w A a : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A)
    (r : ℕ) (mem : ℕ → ℕ) (hout : a < addr ∨ addr + r3ChunkWords w A S hS r ≤ a) :
    packR3ChunkMem addr w A S hS r mem a = mem a := by
  have hsh := r3ChunkOffsAddr_shift addr w A S hS r
  dsimp only [packR3ChunkMem, r3ChunkWords, r3ChunkOffsAddr, r3ChunkXFAddr, r3ChunkPermAddr,
    r3ChunkA0Addr, r3ChunkA1Addr] at hout hsh ⊢
  have hne : ∀ k < 6, a ≠ addr + k := by intro k hk; omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), ↓reduceIte]
  rw [packBinSelectMem_eq_of_outside _ _ (by omega)]
  rw [packBinSelectMem_eq_of_outside _ _ (by omega)]
  rw [packPermMem_eq_of_outside _ _ _ (by omega)]
  rw [packXFastMem_eq_of_outside _ _ (by omega)]
  exact packBitsMem_eq_of_outside _ _ (by omega)

theorem r3ChunkAt_of_eq_on {addr w A : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {r : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (h : R3ChunkAt addr w A S hS r mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + r3ChunkWords w A S hS r → mem₂ a = mem₁ a) :
    R3ChunkAt addr w A S hS r mem₂ := by
  have hsh := r3ChunkOffsAddr_shift addr w A S hS r
  have hcw : r3ChunkWords w A S hS r = r3ChunkOffsAddr 0 w A S hS r +
      wordCount w (encodeArray (bitWidth A) (r3SampleOffs A (r3Chunk A S r))).length := rfl
  have h01 : r3ChunkA1Addr addr = addr + 6 := rfl
  have h12 : r3ChunkA0Addr addr w A S r =
      r3ChunkA1Addr addr + binSelectWords w (r3ChunkA A S r) := rfl
  have h23 : r3ChunkPermAddr addr w A S r =
      r3ChunkA0Addr addr w A S r + binSelectWords w ((r3ChunkA A S r).map (!·)) := rfl
  have h34 : r3ChunkXFAddr addr w A S hS r =
      r3ChunkPermAddr addr w A S r + permWords w (r3ChunkPerm hS r) (r3PermParam A) := rfl
  have h45 : r3ChunkOffsAddr addr w A S hS r =
      r3ChunkXFAddr addr w A S hS r +
        xfastWords w (r3XFastBits A) (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)) := rfl
  obtain ⟨m0, m1, m2, m3, m4, m5, hA1, hA0, hP, hXF, hOff⟩ := h
  refine ⟨by rw [heq _ (by omega) (by omega)]; exact m0,
    by rw [heq _ (by omega) (by omega)]; exact m1,
    by rw [heq _ (by omega) (by omega)]; exact m2,
    by rw [heq _ (by omega) (by omega)]; exact m3,
    by rw [heq _ (by omega) (by omega)]; exact m4,
    by rw [heq _ (by omega) (by omega)]; exact m5,
    binSelectAt_of_eq_on hA1 fun a ha1 ha2 ↦ heq a (by omega) (by omega),
    binSelectAt_of_eq_on hA0 fun a ha1 ha2 ↦ heq a (by omega) (by omega),
    permAt_of_eq_on hP fun a ha1 ha2 ↦ heq a (by omega) (by omega),
    xfastAt_of_eq_on hXF fun a ha1 ha2 ↦ heq a (by omega) (by omega), ?_⟩
  rw [bitsAt_iff] at hOff ⊢; intro q hq; rw [heq _ (by omega) (by omega)]; exact hOff q hq

theorem packR3ChunkMem_spec (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ)
    (mem : ℕ → ℕ) : R3ChunkAt addr w A S hS r (packR3ChunkMem addr w A S hS r mem) := by
  have h01 : r3ChunkA1Addr addr = addr + 6 := rfl
  have h12 : r3ChunkA0Addr addr w A S r =
      r3ChunkA1Addr addr + binSelectWords w (r3ChunkA A S r) := rfl
  have h23 : r3ChunkPermAddr addr w A S r =
      r3ChunkA0Addr addr w A S r + binSelectWords w ((r3ChunkA A S r).map (!·)) := rfl
  have h34 : r3ChunkXFAddr addr w A S hS r =
      r3ChunkPermAddr addr w A S r + permWords w (r3ChunkPerm hS r) (r3PermParam A) := rfl
  have h45 : r3ChunkOffsAddr addr w A S hS r =
      r3ChunkXFAddr addr w A S hS r +
        xfastWords w (r3XFastBits A) (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)) := rfl
  set mOff := packBitsMem (r3ChunkOffsAddr addr w A S hS r) w
      (encodeArray (bitWidth A) (r3SampleOffs A (r3Chunk A S r))) mem
  set mXF := packXFastMem (r3ChunkXFAddr addr w A S hS r) w (r3XFastBits A)
    (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)) mOff
  set mP := packPermMem (r3ChunkPermAddr addr w A S r) w (r3ChunkPerm hS r) (r3PermParam A) mXF
  have hhdr : ∀ a, addr + 6 ≤ a →
      packR3ChunkMem addr w A S hS r mem a =
      packBinSelectMem (r3ChunkA1Addr addr) w (r3ChunkA A S r)
        (packBinSelectMem (r3ChunkA0Addr addr w A S r) w ((r3ChunkA A S r).map (!·)) mP) a := by
    intro a ha
    dsimp only [packR3ChunkMem]
    have hne : ∀ k < 6, a ≠ addr + k := by intro k hk; omega
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), ↓reduceIte]
    rfl
  refine ⟨by simp [packR3ChunkMem], by simp [packR3ChunkMem], by simp [packR3ChunkMem],
    by simp [packR3ChunkMem], by simp [packR3ChunkMem], by simp [packR3ChunkMem], ?_, ?_, ?_,
    ?_, ?_⟩
  · exact binSelectAt_of_eq_on (binSelectAt_packBinSelectMem _ _ _ _)
      fun a ha _ ↦ hhdr a (by omega)
  · refine binSelectAt_of_eq_on (binSelectAt_packBinSelectMem _ _ _ mP)
      fun a ha _ ↦ ?_
    rw [hhdr a (by omega), packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega))]
  · refine permAt_of_eq_on (permAt_packPermMem _ _ _ _ mXF) fun a ha _ ↦ ?_
    rw [hhdr a (by omega), packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega)),
      packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega))]
  · refine xfastAt_of_eq_on (xfastAt_packXFastMem _ _ _ _ mOff) fun a ha _ ↦ ?_
    rw [hhdr a (by omega), packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega)),
      packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega))]
    dsimp only [mP]
    rw [packPermMem_eq_of_outside _ _ _ (Or.inr (by omega))]
  · rw [bitsAt_iff]; intro q hq
    rw [hhdr _ (by omega), packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega)),
      packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega))]
    dsimp only [mP, mXF]
    rw [packPermMem_eq_of_outside _ _ _ (Or.inr (by omega)),
      packXFastMem_eq_of_outside _ _ (Or.inr (by omega))]
    exact (bitsAt_iff.mp (bitsAt_packBitsMem _ _ _ _)) q hq

/-! ### Top-Level Regime 3 Layout `R3At` -/

/-- Word address of global `X` `BinSelectAt` (`select1`). -/
@[expose] def r3X1Addr (addr A : ℕ) (S : List ℕ) : ℕ :=
  addr + 7 + r3NumChunks A S.length

/-- Word address of global `X.map (!·)` `BinSelectAt` (`select0`). -/
@[expose] def r3X0Addr (addr w A : ℕ) (S : List ℕ) : ℕ :=
  r3X1Addr addr A S + binSelectWords w (r3GlobalX A S)

/-- Word address of chunk `r` (prefix sum of chunk word sizes after `X0`). -/
@[expose] noncomputable def r3ChunkAddr (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (r : ℕ) : ℕ :=
  r3X0Addr addr w A S + binSelectWords w ((r3GlobalX A S).map (!·)) +
    ((List.range r).map fun j ↦ r3ChunkWords w A S hS j).sum

/-- Total `w`-bit words occupied by Regime 3 (`R3At`). -/
@[expose] noncomputable def r3Words (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) : ℕ :=
  r3ChunkAddr 0 w A S hS (r3NumChunks A S.length)

theorem r3ChunkAddr_shift (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkAddr addr w A S hS r = addr + r3ChunkAddr 0 w A S hS r := by
  dsimp only [r3ChunkAddr, r3X0Addr, r3X1Addr]; omega

theorem r3ChunkAddr_succ (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkAddr addr w A S hS (r + 1) = r3ChunkAddr addr w A S hS r + r3ChunkWords w A S hS r := by
  dsimp only [r3ChunkAddr]
  rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

theorem r3ChunkAddr_mono (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) : r3ChunkAddr addr w A S hS r₁ ≤ r3ChunkAddr addr w A S hS r₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m _ ih => rw [r3ChunkAddr_succ]; omega

/-- Top-level Regime 3 memory layout predicate (`7`-word header + `C`-word chunk pointer table +
global `X` select1/select0 + `C` chunk blocks). -/
@[expose] def R3At (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (mem : ℕ → ℕ) : Prop :=
  let C := r3NumChunks A S.length
  let X := r3GlobalX A S
  mem (addr + 0) = A ∧
  mem (addr + 1) = S.length ∧
  mem (addr + 2) = C ∧
  mem (addr + 3) = r3SampleStep A ∧
  mem (addr + 4) = r3X1Addr addr A S ∧
  mem (addr + 5) = r3X0Addr addr w A S ∧
  mem (addr + 6) = addr + 7 ∧
  (∀ r < C, mem (addr + 7 + r) = r3ChunkAddr addr w A S hS r) ∧
  BinSelectAt (r3X1Addr addr A S) w X mem ∧
  BinSelectAt (r3X0Addr addr w A S) w (X.map (!·)) mem ∧
  (∀ r < C, R3ChunkAt (r3ChunkAddr addr w A S hS r) w A S hS r mem)

private noncomputable def packR3Chunks (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | k + 1, mem =>
    packR3ChunkMem (r3ChunkAddr addr w A S hS k) w A S hS k (packR3Chunks addr w A S hS k mem)

private theorem packR3Chunks_outside (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    ∀ k a mem, (a < r3ChunkAddr addr w A S hS 0 ∨ r3ChunkAddr addr w A S hS k ≤ a) →
      packR3Chunks addr w A S hS k mem a = mem a
  | 0, _, _, _ => rfl
  | k + 1, a, mem, hout => by
    have hsucc := r3ChunkAddr_succ addr w A S hS k
    have hmono := r3ChunkAddr_mono addr w A S hS (Nat.zero_le k)
    dsimp only [packR3Chunks]
    rw [packR3ChunkMem_eq_of_outside hS k _ (by omega)]
    exact packR3Chunks_outside addr w A S hS k a mem (by omega)

private theorem packR3Chunks_spec (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    ∀ k r (_ : r < k) mem,
      R3ChunkAt (r3ChunkAddr addr w A S hS r) w A S hS r (packR3Chunks addr w A S hS k mem)
  | 0, _, hr, _ => by omega
  | k + 1, r, hr, mem => by
    dsimp only [packR3Chunks]
    by_cases hrc : r = k
    · subst hrc; exact packR3ChunkMem_spec _ _ _ _ _ _ _
    · have hrk : r < k := by omega
      have hsucc := r3ChunkAddr_succ addr w A S hS r
      have hmono := r3ChunkAddr_mono addr w A S hS (show r + 1 ≤ k by omega)
      refine r3ChunkAt_of_eq_on (packR3Chunks_spec addr w A S hS k r hrk mem) fun a _ ha2 ↦ ?_
      exact packR3ChunkMem_eq_of_outside hS k _ (Or.inl (by omega))

/-- Disjoint memory packer for `R3At` placing all structures inside `[addr, addr + r3Words)`. -/
noncomputable def packR3Mem (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let C := r3NumChunks A S.length
  let X := r3GlobalX A S
  let m1 := packR3Chunks addr w A S hS C mem
  let m2 := packBinSelectMem (r3X0Addr addr w A S) w (X.map (!·)) m1
  let m3 := packBinSelectMem (r3X1Addr addr A S) w X m2
  fun a ↦
    if a = addr + 0 then A
    else if a = addr + 1 then S.length
    else if a = addr + 2 then C
    else if a = addr + 3 then r3SampleStep A
    else if a = addr + 4 then r3X1Addr addr A S
    else if a = addr + 5 then r3X0Addr addr w A S
    else if a = addr + 6 then addr + 7
    else if addr + 7 ≤ a ∧ a < addr + 7 + C then r3ChunkAddr addr w A S hS (a - (addr + 7))
    else m3 a

theorem r3ChunkAddr_zero (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    r3ChunkAddr addr w A S hS 0 =
      r3X0Addr addr w A S + binSelectWords w ((r3GlobalX A S).map (!·)) := by
  simp [r3ChunkAddr]

theorem r3_layout_addr_eqs (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    r3ChunkAddr addr w A S hS (r3NumChunks A S.length) = addr + r3Words w A S hS ∧
    r3ChunkAddr addr w A S hS 0 ≤ r3ChunkAddr addr w A S hS (r3NumChunks A S.length) ∧
    r3X1Addr addr A S = addr + 7 + r3NumChunks A S.length ∧
    r3X0Addr addr w A S = r3X1Addr addr A S + binSelectWords w (r3GlobalX A S) ∧
    r3ChunkAddr addr w A S hS 0 =
      r3X0Addr addr w A S + binSelectWords w ((r3GlobalX A S).map (!·)) :=
  ⟨r3ChunkAddr_shift addr w A S hS _, r3ChunkAddr_mono addr w A S hS (Nat.zero_le _),
    rfl, rfl, r3ChunkAddr_zero addr w A S hS⟩

theorem packR3Mem_eq_of_outside {addr w A a : ℕ} {S : List ℕ} (hS : ∀ v ∈ S, v < A)
    (mem : ℕ → ℕ) (hout : a < addr ∨ addr + r3Words w A S hS ≤ a) :
    packR3Mem addr w A S hS mem a = mem a := by
  obtain ⟨hsh, h0, hX1, hX0, hc0⟩ := r3_layout_addr_eqs addr w A S hS
  dsimp only [packR3Mem]
  have hne : ∀ k < 7, a ≠ addr + k := by intro k hk; omega
  have hntab : ¬ (addr + 7 ≤ a ∧ a < addr + 7 + r3NumChunks A S.length) := by omega
  simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hntab, ↓reduceIte]
  rw [packBinSelectMem_eq_of_outside _ _ (by omega),
    packBinSelectMem_eq_of_outside _ _ (by omega)]
  exact packR3Chunks_outside addr w A S hS _ a mem (by omega)

theorem r3At_of_eq_on {addr w A : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {mem₁ mem₂ : ℕ → ℕ}
    (h : R3At addr w A S hS mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + r3Words w A S hS → mem₂ a = mem₁ a) :
    R3At addr w A S hS mem₂ := by
  obtain ⟨hsh, h0, hX1, hX0, hc0⟩ := r3_layout_addr_eqs addr w A S hS
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, mTab, hB1, hB0, hC⟩ := h
  refine ⟨by rw [heq _ (by omega) (by omega)]; exact m0,
    by rw [heq _ (by omega) (by omega)]; exact m1,
    by rw [heq _ (by omega) (by omega)]; exact m2,
    by rw [heq _ (by omega) (by omega)]; exact m3,
    by rw [heq _ (by omega) (by omega)]; exact m4,
    by rw [heq _ (by omega) (by omega)]; exact m5,
    by rw [heq _ (by omega) (by omega)]; exact m6,
    fun r hr ↦ by rw [heq _ (by omega) (by omega)]; exact mTab r hr,
    binSelectAt_of_eq_on hB1 fun a ha1 ha2 ↦ heq a (by omega) (by omega),
    binSelectAt_of_eq_on hB0 fun a ha1 ha2 ↦ heq a (by omega) (by omega), fun r hr ↦ ?_⟩
  have hm1 := r3ChunkAddr_mono addr w A S hS (Nat.zero_le r)
  have hsu := r3ChunkAddr_succ addr w A S hS r
  have hm2 := r3ChunkAddr_mono addr w A S hS (show r + 1 ≤ r3NumChunks A S.length from hr)
  exact r3ChunkAt_of_eq_on (hC r hr) fun a ha1 ha2 ↦ heq a (by omega) (by omega)

theorem packR3Mem_spec (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (mem : ℕ → ℕ) :
    R3At addr w A S hS (packR3Mem addr w A S hS mem) := by
  have hX1 : r3X1Addr addr A S = addr + 7 + r3NumChunks A S.length := rfl
  have hX0 : r3X0Addr addr w A S = r3X1Addr addr A S + binSelectWords w (r3GlobalX A S) := rfl
  have hc0 : r3ChunkAddr addr w A S hS 0 =
      r3X0Addr addr w A S + binSelectWords w ((r3GlobalX A S).map (!·)) := by simp [r3ChunkAddr]
  have hhdr : ∀ a, r3X1Addr addr A S ≤ a →
      packR3Mem addr w A S hS mem a =
      packBinSelectMem (r3X1Addr addr A S) w (r3GlobalX A S)
        (packBinSelectMem (r3X0Addr addr w A S) w ((r3GlobalX A S).map (!·))
          (packR3Chunks addr w A S hS (r3NumChunks A S.length) mem)) a := by
    intro a ha; dsimp only [packR3Mem]
    have hne : ∀ k < 7, a ≠ addr + k := by intro k hk; omega
    have hnt : ¬ (addr + 7 ≤ a ∧ a < addr + 7 + r3NumChunks A S.length) := by omega
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hnt, ↓reduceIte]
  refine ⟨by simp [packR3Mem], by simp [packR3Mem], by simp [packR3Mem], by simp [packR3Mem],
    by simp [packR3Mem], by simp [packR3Mem], by simp [packR3Mem], ?_, ?_, ?_, ?_⟩
  · intro r hr; dsimp only [packR3Mem]
    have hne : ∀ k < 7, addr + 7 + r ≠ addr + k := by intro k hk; omega
    have hin : addr + 7 ≤ addr + 7 + r ∧ addr + 7 + r < addr + 7 + r3NumChunks A S.length := by
      omega
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hin, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · exact binSelectAt_of_eq_on (binSelectAt_packBinSelectMem _ _ _ _)
      fun a ha _ ↦ hhdr a ha
  · refine binSelectAt_of_eq_on (binSelectAt_packBinSelectMem _ _ _
        (packR3Chunks addr w A S hS (r3NumChunks A S.length) mem)) fun a ha _ ↦ ?_
    rw [hhdr a (by omega), packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega))]
  · intro r hr
    have hm1 := r3ChunkAddr_mono addr w A S hS (Nat.zero_le r)
    refine r3ChunkAt_of_eq_on (packR3Chunks_spec addr w A S hS _ r hr mem) fun a ha _ ↦ ?_
    rw [hhdr a (by omega), packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega)),
      packBinSelectMem_eq_of_outside _ _ (Or.inr (by omega))]

/-! ### Word-RAM Register File & Subroutines (`Fin 52`) -/

-- Register indices for Regime 3 Word-RAM programs (`0..15` outer, `16..51` subroutine window).
namespace R3Reg
/-- Base address register. -/ @[expose] def base : Fin 52 := 0
/-- First query argument register. -/ @[expose] def arg1 : Fin 52 := 1
/-- Second query argument register. -/ @[expose] def arg2 : Fin 52 := 2
/-- Output register. -/ @[expose] def out : Fin 52 := 3
/-- Alphabet size scratch register. -/ @[expose] def rA : Fin 52 := 4
/-- Chunk count scratch register. -/ @[expose] def rC : Fin 52 := 5
/-- Current chunk address scratch register. -/ @[expose] def rChunk : Fin 52 := 6
/-- Chunk index scratch register. -/ @[expose] def rR : Fin 52 := 7
/-- Local chunk index scratch register. -/ @[expose] def rJ : Fin 52 := 8
/-- Binary-search lower bound register. -/ @[expose] def rLo : Fin 52 := 9
/-- Binary-search upper bound register. -/ @[expose] def rHi : Fin 52 := 10
/-- Binary-search midpoint register. -/ @[expose] def rMid : Fin 52 := 11
/-- Bucket start offset register. -/ @[expose] def rLoC : Fin 52 := 12
/-- Auxiliary scratch register. -/ @[expose] def rAux : Fin 52 := 13
/-- First temporary register. -/ @[expose] def t1 : Fin 52 := 14
/-- Second temporary register. -/ @[expose] def t2 : Fin 52 := 15

theorem t1_val : t1.val = 14 := rfl
theorem t2_val : t2.val = 15 := rfl
end R3Reg

/-- Register embedding for `binSelect1Code` inside `Fin 52`. -/
@[expose] def r3BSMap : Fin 24 → Fin 52 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- Register embedding for `permFwdCode` inside `Fin 52`. -/
@[expose] def r3FwdMap : Fin 16 → Fin 52 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- Register embedding for `permInvCode` inside `Fin 52`. -/
@[expose] def r3InvMap : Fin 32 → Fin 52 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- Register embedding for `xfastPredCode` inside `Fin 52`. -/
@[expose] def r3XFMap : Fin 36 → Fin 52 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- Register embedding for `readBitsCode` inside `Fin 52`. -/
@[expose] def r3RBMap : Fin 10 → Fin 52 := fun k ↦ ⟨16 + k.val, by omega⟩

theorem r3FwdMap_val (k : Fin 16) : (r3FwdMap k).val = 16 + k.val := rfl
theorem r3XFMap_val (k : Fin 36) : (r3XFMap k).val = 16 + k.val := rfl
theorem r3RBMap_val (k : Fin 10) : (r3RBMap k).val = 16 + k.val := rfl

theorem r3BSMap_inj : Function.Injective r3BSMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r3BSMap] at this; omega
theorem r3FwdMap_inj : Function.Injective r3FwdMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r3FwdMap] at this; omega
theorem r3InvMap_inj : Function.Injective r3InvMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r3InvMap] at this; omega
theorem r3XFMap_inj : Function.Injective r3XFMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r3XFMap] at this; omega
theorem r3RBMap_inj : Function.Injective r3RBMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r3RBMap] at this; omega

theorem r3_extend_lt16 {m : ℕ} {f : Fin m → Fin 52} (hf : ∀ i, 16 ≤ (f i).val)
    (w1 : Data m) (u : Data 52) (r : Fin 52) (hr : r.val < 16) :
    (w1.extend f u).regs r = u.regs r := by
  dsimp [Data.extend]; rw [Function.extend_apply']; intro ⟨i, hi⟩
  have := hf i; rw [hi] at this; omega

-- Aliases for subroutine input/output registers inside `Fin 52`.
namespace R3Reg
/-- `binSelect1Code` base register. -/ @[expose] def bsBase : Fin 52 := r3BSMap BinSelectReg.base
/-- `binSelect1Code` rank register. -/ @[expose] def bsRk : Fin 52 := r3BSMap BinSelectReg.rk
/-- `binSelect1Code` output register. -/ @[expose] def bsOut : Fin 52 := r3BSMap BinSelectReg.out
/-- `permFwdCode` base register. -/ @[expose] def pfBase : Fin 52 := r3FwdMap PermFwdReg.base
/-- `permFwdCode` index register. -/ @[expose] def pfIdx : Fin 52 := r3FwdMap PermFwdReg.idx
/-- `permFwdCode` output register. -/ @[expose] def pfOut : Fin 52 := r3FwdMap PermFwdReg.out
/-- `permInvCode` base register. -/ @[expose] def piBase : Fin 52 := r3InvMap PermInvReg.base
/-- `permInvCode` target register. -/ @[expose] def piTarget : Fin 52 := r3InvMap PermInvReg.target
/-- `permInvCode` output register. -/ @[expose] def piOut : Fin 52 := r3InvMap PermInvReg.out
/-- `xfastPredCode` base register. -/ @[expose] def xfBase : Fin 52 := r3XFMap XFastReg.base
/-- `xfastPredCode` key register. -/ @[expose] def xfKey : Fin 52 := r3XFMap XFastReg.key
/-- `xfastPredCode` found flag register. -/ @[expose] def xfFound : Fin 52 := r3XFMap XFastReg.found
/-- `xfastPredCode` output register. -/ @[expose] def xfOut : Fin 52 := r3XFMap XFastReg.out
/-- `readBitsCode` base register. -/ @[expose] def rbBase : Fin 52 := r3RBMap ReadBitsReg.base
/-- `readBitsCode` bit position register. -/ @[expose] def rbPos : Fin 52 := r3RBMap ReadBitsReg.pos
/-- `readBitsCode` bit length register. -/ @[expose] def rbLen : Fin 52 := r3RBMap ReadBitsReg.len
/-- `readBitsCode` output register. -/ @[expose] def rbOut : Fin 52 := r3RBMap ReadBitsReg.out

theorem pfBase_val : pfBase.val = 16 := rfl
theorem pfIdx_val : pfIdx.val = 17 := rfl
theorem xfBase_val : xfBase.val = 16 := rfl
theorem xfKey_val : xfKey.val = 17 := rfl
theorem rbBase_val : rbBase.val = 16 := rfl
theorem rbPos_val : rbPos.val = 17 := rfl
theorem rbLen_val : rbLen.val = 18 := rfl
end R3Reg

/-- Reusable `O(1)` unary prefix-sum subroutine: given `bsBase = addr(B.map (!·))` and `t1 = p`
(`p ≤ xs.length`), computes `t2 ← prefixSum xs p` in `≤ 270` steps without altering `0..14`. -/
def r3PrefSumSub : Code .standard 52 :=
  open R3Reg in
  .seq (ram[t2 ← #0])
    (.branch (.eq t1 t2) (ram[t2 ← #0])
      (.seq (ram[t2 ← #1; bsRk ← t1 - t2])
        (.seq (binSelect1Code.rename r3BSMap) (ram[t2 ← bsOut - bsRk]))))

/-! ### `r3SelectCode`, `r3AccessCode`, and `r3RankCode` Programs -/

/-- `r3SelectCode`: worst-case `O(1)` (`≤ 1,200` instructions, zero loops) `select(c, k)`. -/
def r3SelectCode : Code .standard 52 :=
  open R3Reg in
  let p1 : Code .standard 52 := ram[
    rA ← *base; t1 ← #2; t1 ← base + t1; rC ← *t1;
    t1 ← #5; t1 ← base + t1; bsBase ← *t1;
    rAux ← arg1 * rC; t1 ← rAux]
  let p2 : Code .standard 52 := ram[
    rJ ← t2 + arg2; t1 ← #4; t1 ← base + t1; bsBase ← *t1; bsRk ← rJ]
  let p3 : Code .standard 52 := ram[
    t1 ← bsOut - rJ; rR ← t1 - rAux;
    t2 ← #5; t2 ← base + t2; bsBase ← *t2]
  let p4 : Code .standard 52 := ram[
    rJ ← rJ - t2; t1 ← #6; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rR; rChunk ← *t1;
    t1 ← #1; t1 ← rChunk + t1; bsBase ← *t1; t1 ← arg1]
  let p5 : Code .standard 52 := ram[
    t1 ← #2; t1 ← rChunk + t1; pfBase ← *t1; pfIdx ← t2 + rJ]
  let p6 : Code .standard 52 := ram[t1 ← rR * rA; out ← t1 + pfOut]
  p1.seq <| r3PrefSumSub.seq <| p2.seq <| (binSelect1Code.rename r3BSMap).seq <|
  p3.seq <| r3PrefSumSub.seq <| p4.seq <| r3PrefSumSub.seq <|
  p5.seq <| (permFwdCode.rename r3FwdMap).seq p6

/-- `r3AccessCode`: worst-case `O(log log A)` (`≤ 600 + 140 * r3PermParam A`) `access(i)`. -/
def r3AccessCode : Code .standard 52 :=
  open R3Reg in
  let p1 : Code .standard 52 := ram[
    rA ← *base; rR ← arg1 / rA; rJ ← arg1 % rA;
    t1 ← #6; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rR; rChunk ← *t1;
    t1 ← #2; t1 ← rChunk + t1; piBase ← *t1; piTarget ← rJ]
  let p2 : Code .standard 52 := ram[rJ ← piOut; bsBase ← *rChunk; bsRk ← rJ]
  let p3 : Code .standard 52 := ram[out ← bsOut - rJ]
  p1.seq <| (permInvCode.rename r3InvMap).seq <|
  p2.seq <| (binSelect1Code.rename r3BSMap).seq p3

/-! ### Word-Size Fit Bundle `R3Fits` & Correctness Proofs -/

/-- Convenience hypothesis bundle ensuring all Regime 3 addresses, widths, and sub-structures fit
in `w`-bit words. -/
@[expose] def R3Fits (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) : Prop :=
  let X := r3GlobalX A S
  let C := r3NumChunks A S.length
  5 ≤ w ∧
  Fits w (addr + r3Words w A S hS + 64) ∧
  Fits w (max (A * A + 64) (S.length + A * C + r3SampleStep A + 64)) ∧
  Fits w (r3X1Addr addr A S + (buildBinSelectData X).bits.length + 32) ∧
  Fits w (r3X0Addr addr w A S + (buildBinSelectData (X.map (!·))).bits.length + 32) ∧
  bitWidth X.length < w ∧ bitWidth (selT1 X.length) < w ∧
  bitWidth (selB X.length) < w ∧ selB X.length < w ∧
  bitWidth A < w ∧
  (∀ r < C,
    let cAddr := r3ChunkAddr addr w A S hS r
    let T := r3Chunk A S r
    let Ar := r3ChunkA A S r
    let π := r3ChunkPerm hS r
    let t := r3PermParam A
    let K := r3SampleKeys A T
    let Lx := r3XFastBits A
    let hK := r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)
    let F := buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
      (xfastNodes Lx K) (xfastNodes_lt hK) (xfastVal Lx K)
    Fits w (r3ChunkA1Addr cAddr + (buildBinSelectData Ar).bits.length + 32) ∧
    Fits w (r3ChunkA0Addr cAddr w A S r + (buildBinSelectData (Ar.map (!·))).bits.length + 32) ∧
    bitWidth Ar.length < w ∧ bitWidth (selT1 Ar.length) < w ∧
    bitWidth (selB Ar.length) < w ∧ selB Ar.length < w ∧
    Fits w (r3ChunkPermAddr cAddr w A S r + (buildPermData π t).arrBits.length + 16) ∧
    Fits w (r3ChunkPermAddr cAddr w A S r + permRankOffset w π t +
      (buildBinRankData (permShortcutBits π t)).bits.length +
      (buildPermData π t).arrBits.length + 32) ∧
    bitWidth T.length < w ∧ rankBlockSize T.length < w ∧
    bitWidth (rankSuperSize T.length) < w ∧ bitWidth (rankBlockSize T.length) < w ∧
    Fits w (max (r3ChunkXFAddr cAddr w A S hS r + 10 + F.bits.length + 16)
      (max (fksPrime ((Lx + 1) * 2 ^ Lx) * ((Lx + 1) * 2 ^ Lx) + (Lx + 1) * 2 ^ Lx + 1)
        (K.length * K.length + 2 * Lx + 4))) ∧
    F.wDir < w ∧ F.wSlot < w ∧
    Fits w (r3ChunkOffsAddr cAddr w A S hS r +
      (encodeArray (bitWidth A) (r3SampleOffs A T)).length + 16))

/-- Specification of `r3PrefSumSub`: computes `t2 ← prefixSum xs p` in `≤ 270` steps without
modifying `mem` or registers `0..14`. -/
theorem r3PrefSumSub_exec {w bAddr p : ℕ} {xs : List ℕ} {u : Data 52}
    (hw : 5 ≤ w) (hfit_b : Fits w (bAddr +
      (buildBinSelectData ((unaryEncode xs).map (!·))).bits.length + 32))
    (hwN : bitWidth (unaryEncode xs).length < w)
    (hwM : bitWidth (selT1 (unaryEncode xs).length) < w)
    (hwB : bitWidth (selB (unaryEncode xs).length) < w)
    (hb : selB (unaryEncode xs).length < w)
    (hp : p ≤ xs.length) (hfit_p : Fits w (prefixSum xs p + p + 1))
    (hbs : BinSelectAt bAddr w ((unaryEncode xs).map (!·)) u.mem)
    (hBase : u.regs R3Reg.bsBase = bAddr) (hT1 : u.regs R3Reg.t1 = p) :
    ∃ z, ExecWithin w r3PrefSumSub u z 270 ∧
      z.regs R3Reg.t2 = prefixSum xs p ∧
      (∀ r : Fin 52, r.val < 15 → z.regs r = u.regs r) ∧
      z.mem = u.mem := by
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := lt_of_le_of_lt (by omega : 1 ≤ 2 ^ 5 - 1)
    (by have : 2 ^ 5 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw; omega)
  have hinit : ∃ u1, ExecWithin w (open R3Reg in (ram[t2 ← #0] : Code .standard 52)) u u1 1 ∧
      u1.regs R3Reg.t2 = 0 ∧ (∀ r : Fin 52, r ≠ R3Reg.t2 → u1.regs r = u.regs r) ∧
      u1.mem = u.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0]
    exact ⟨by wram_simp, fun r hr ↦ by rw [Data.set_regs_of_ne hr], rfl⟩
  rcases hinit with ⟨u1, hu1, h1t2, h1k, h1m⟩
  have h1t1 : u1.regs R3Reg.t1 = p := (h1k _ (by decide)).trans hT1
  have h1bsB : u1.regs R3Reg.bsBase = bAddr := (h1k _ (by decide)).trans hBase
  unfold r3PrefSumSub
  by_cases hp0 : p = 0
  · subst hp0
    have hbr : ∃ z, ExecWithin w (open R3Reg in (ram[t2 ← #0] : Code .standard 52)) u1 z 1 ∧
        z.regs R3Reg.t2 = 0 ∧ (∀ r : Fin 52, r ≠ R3Reg.t2 → z.regs r = u1.regs r) ∧
        z.mem = u1.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hf0]
      exact ⟨by wram_simp, fun r hr ↦ by rw [Data.set_regs_of_ne hr], rfl⟩
    rcases hbr with ⟨z, hz, hzt2, hzk, hzm⟩
    refine ⟨z, (hu1.seq (hz.branch_pos (cond := .eq R3Reg.t1 R3Reg.t2)
        (by change u1.regs R3Reg.t1 = u1.regs R3Reg.t2; rw [h1t1, h1t2]))).mono (by decide),
      hzt2, fun r hr ↦ ?_, hzm.trans h1m⟩
    have hne : r ≠ R3Reg.t2 := fun he ↦ by subst he; simp [R3Reg.t2] at hr
    exact (hzk r hne).trans (h1k r hne)
  · have hpm : p - 1 < ((unaryEncode xs).map (!·)).count true := by
      have hcnt : ∀ l : List Bool, (l.map (!·)).count true = l.count false := by
        intro l; induction l with | nil => simp | cons b bs ih => cases b <;> simp [ih]
      rw [hcnt, unaryEncode_count_false]; omega
    have hfp1 : Fits w (p - 1) := lt_of_le_of_lt (by omega) hfit_p
    have hprep : ∃ u2, ExecWithin w
        (open R3Reg in (ram[t2 ← #1; bsRk ← t1 - t2] : Code .standard 52)) u1 u2 2 ∧
        u2.regs R3Reg.bsBase = bAddr ∧ u2.regs R3Reg.bsRk = p - 1 ∧
        (∀ r : Fin 52, r.val < 15 → u2.regs r = u1.regs r) ∧ u2.mem = u1.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [h1t1, hf1, hfp1]
      refine ⟨by wram_simp [h1bsB], by wram_simp [h1t1], fun r hr ↦ ?_, rfl⟩
      have hne1 : r ≠ R3Reg.bsRk := fun he ↦ by subst he; simp [R3Reg.bsRk, r3BSMap] at hr
      have hne2 : r ≠ R3Reg.t2 := fun he ↦ by subst he; simp [R3Reg.t2] at hr
      rw [Data.set_regs_of_ne hne1, Data.set_regs_of_ne hne2]
    rcases hprep with ⟨u2, hu2, h2b, h2rk, h2k, h2m⟩
    have hlen_map : ((unaryEncode xs).map (!·)).length = (unaryEncode xs).length :=
      List.length_map _
    rcases binSelect1Code_exec hw hfit_b (by rwa [hlen_map]) (by rwa [hlen_map])
        (by rwa [hlen_map]) (by rwa [hlen_map]) hpm (h2m ▸ h1m ▸ hbs)
        (x := u2.comap r3BSMap) h2b h2rk with ⟨w3, hw3, hw3o, _, hw3rk, hw3m⟩
    set u3 := w3.extend r3BSMap u2
    have hu3 : ExecWithin w (binSelect1Code.rename r3BSMap) u2 u3 260 := hw3.rename r3BSMap_inj
    have h3o : u3.regs R3Reg.bsOut = bitSelect0 (unaryEncode xs) (p - 1) := by
      change Function.extend r3BSMap w3.regs u2.regs (r3BSMap BinSelectReg.out) = _
      rw [r3BSMap_inj.extend_apply, hw3o]; rfl
    have h3rk : u3.regs R3Reg.bsRk = p - 1 := by
      change Function.extend r3BSMap w3.regs u2.regs (r3BSMap BinSelectReg.rk) = _
      rw [r3BSMap_inj.extend_apply, hw3rk]
    have h3k : ∀ r : Fin 52, r.val < 16 → u3.regs r = u2.regs r :=
      r3_extend_lt16 (fun _ ↦ by dsimp [r3BSMap]; omega) w3 u2
    have hsub_eq : bitSelect0 (unaryEncode xs) (p - 1) - (p - 1) = prefixSum xs p :=
      (unaryEncode_prefixSum_of_bitSelect0 (by omega) hp).symm
    have hfin : ∃ z, ExecWithin w (open R3Reg in (ram[t2 ← bsOut - bsRk] : Code .standard 52))
        u3 z 1 ∧ z.regs R3Reg.t2 = prefixSum xs p ∧
        (∀ r : Fin 52, r ≠ R3Reg.t2 → z.regs r = u3.regs r) ∧ z.mem = u3.mem := by
      have hfsub : Fits w (bitSelect0 (unaryEncode xs) (p - 1) - (p - 1)) := by
        rw [hsub_eq]; exact lt_of_le_of_lt (by omega) hfit_p
      refine WP.exists_execWithin ?_
      wram_exec [h3o, h3rk, hfsub]
      exact ⟨by wram_simp [h3o, h3rk, hsub_eq], fun r hr ↦ by rw [Data.set_regs_of_ne hr], rfl⟩
    rcases hfin with ⟨z, hz, hzt2, hzk, hzm⟩
    refine ⟨z, (hu1.seq ((hu2.seq (hu3.seq hz)).branch_neg (cond := .eq R3Reg.t1 R3Reg.t2)
        (by change u1.regs R3Reg.t1 ≠ u1.regs R3Reg.t2; rw [h1t1, h1t2]; exact hp0))).mono
        (by decide), hzt2, fun r hr ↦ ?_, hzm.trans (hw3m.trans (h2m.trans h1m))⟩
    have hne : r ≠ R3Reg.t2 := fun he ↦ by subst he; simp [R3Reg.t2] at hr
    exact (hzk r hne).trans ((h3k r (by omega)).trans ((h2k r hr).trans (h1k r hne)))

/-- **`r3SelectCode` correctness**: returns `strSelect S c k` in at most `1,200` Word-RAM
instructions (`O(1)` worst-case time, zero loops) without modifying memory or input registers. -/
theorem r3SelectCode_exec {w addr A c k : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 52}
    (hA : 2 ≤ A) (hfits : R3Fits addr w A S hS) (hc : c < A) (hk : k < S.count c)
    (hlayout : R3At addr w A S hS x.mem)
    (hbase : x.regs R3Reg.base = addr) (harg1 : x.regs R3Reg.arg1 = c)
    (harg2 : x.regs R3Reg.arg2 = k) :
    ∃ y, ExecWithin w r3SelectCode x y 1200 ∧
      y.regs R3Reg.out = strSelect S c k ∧
      y.regs R3Reg.base = addr ∧ y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = k ∧
      y.mem = x.mem := by
  have ⟨hw5, hfitW, hfitMax, hfitX1, hfitX0, hwXN, hwXM, hwXB, hXb, _, hChunkFits⟩ := hfits
  have ⟨hm0, _, hm2, _, hm4, hm5, hm6, hmTab, hX1At, hX0At, hCAt⟩ := hlayout
  have hfitB : ∀ v, v ≤ addr + r3Words w A S hS + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hfitW
  have hfitM : ∀ v, v ≤ S.length + A * r3NumChunks A S.length + r3SampleStep A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_right _ _)) hfitMax
  have hN_pos : 1 ≤ S.length := by have := List.count_le_length (a := c) (l := S); omega
  have hC_pos : 1 ≤ r3NumChunks A S.length := r3NumChunks_pos (by omega) hN_pos
  have hsh := r3ChunkAddr_shift addr w A S hS (r3NumChunks A S.length)
  have hc0 : r3ChunkAddr addr w A S hS 0 =
      r3X0Addr addr w A S + binSelectWords w ((r3GlobalX A S).map (!·)) := by simp [r3ChunkAddr]
  have hm0' : x.mem addr = A := by simpa using hm0
  set C := r3NumChunks A S.length
  set xs := r3GlobalCounts A S
  set gc := prefixSum xs (c * C)
  set pos1 := bitSelect1 (r3GlobalX A S) (gc + k)
  set p := pos1 - (gc + k)
  set r := p - c * C
  set kloc := gc + k - prefixSum xs p
  have hdec := r3_global_select_decomp (by omega) hS hc hk
  change gc + k < (r3GlobalX A S).count true ∧ c * C ≤ p ∧ p < (c + 1) * C ∧
    r < C ∧ kloc < (r3Chunk A S r).count c ∧
    strSelect S c k = r * A + strSelect (r3Chunk A S r) c kloc at hdec
  obtain ⟨hgck_lt, hp_ge, hp_lt_next, hr_lt, hkloc_lt, hsel_eq⟩ := hdec
  have hcC_le : c * C ≤ A * C := Nat.mul_le_mul_right C (le_of_lt hc)
  have hxs_len : xs.length = A * C := r3GlobalCounts_length A S
  have hxs_sum : xs.sum = S.length := r3GlobalCounts_sum (by omega) hS
  have hgc_le : gc ≤ S.length := by rw [← hxs_sum]; exact prefixSum_le_sum xs _
  have hp_le : p ≤ A * C := by
    have : (c + 1) * C ≤ A * C := Nat.mul_le_mul_right C hc; omega
  have hprefP_le : prefixSum xs p ≤ S.length := by rw [← hxs_sum]; exact prefixSum_le_sum xs p
  -- Step 1: `p1`
  have hp1 : ∃ u1, ExecWithin w (open R3Reg in ram[
      rA ← *base; t1 ← #2; t1 ← base + t1; rC ← *t1;
      t1 ← #5; t1 ← base + t1; bsBase ← *t1; rAux ← arg1 * rC; t1 ← rAux]) x u1 9 ∧
      u1.regs R3Reg.base = addr ∧ u1.regs R3Reg.arg1 = c ∧ u1.regs R3Reg.arg2 = k ∧
      u1.regs R3Reg.rA = A ∧ u1.regs R3Reg.rC = C ∧ u1.regs R3Reg.rAux = c * C ∧
      u1.regs R3Reg.t1 = c * C ∧ u1.regs R3Reg.bsBase = r3X0Addr addr w A S ∧
      u1.mem = x.mem := by
    have hf2 := hfitB 2 (by omega); have hf5 := hfitB 5 (by omega)
    have hfa2 := hfitB (addr + 2) (by omega); have hfa5 := hfitB (addr + 5) (by omega)
    have hfcC := hfitM (c * C) (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hbase, harg1, harg2, hm0', hm2, hm5, hf2, hf5, hfa2, hfa5, hfcC]
    wram_simp [hbase, harg1, harg2, hm0', hm2, hm5]
  rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1a2, h1A, h1C, h1Aux, h1t1, h1bsB, h1m⟩
  -- Step 2: `r3PrefSumSub` -> `t2 = gc`
  rcases r3PrefSumSub_exec (xs := xs) hw5 hfitX0 hwXN hwXM hwXB hXb (by omega)
      (hfitM _ (by change gc + c * C + 1 ≤ _; omega)) (h1m ▸ hX0At) h1bsB h1t1 with
      ⟨u2, hu2, h2t2, h2k, h2m⟩
  rw [h1m] at h2m
  have h2t2' : u2.regs R3Reg.t2 = gc := h2t2
  have h2b := (h2k R3Reg.base (by decide)).trans h1b
  have h2a1 := (h2k R3Reg.arg1 (by decide)).trans h1a1
  have h2a2 := (h2k R3Reg.arg2 (by decide)).trans h1a2
  have h2A := (h2k R3Reg.rA (by decide)).trans h1A
  have h2Aux := (h2k R3Reg.rAux (by decide)).trans h1Aux
  -- Step 3: `p2` + `binSelect1Code` on `X` -> `bsOut = pos1`
  have hp2 : ∃ u3, ExecWithin w (open R3Reg in ram[
      rJ ← t2 + arg2; t1 ← #4; t1 ← base + t1; bsBase ← *t1; bsRk ← rJ]) u2 u3 5 ∧
      u3.regs R3Reg.bsBase = r3X1Addr addr A S ∧ u3.regs R3Reg.bsRk = gc + k ∧
      u3.regs R3Reg.rJ = gc + k ∧
      (∀ r : Fin 52, r.val < 14 → r ≠ R3Reg.rJ → u3.regs r = u2.regs r) ∧ u3.mem = x.mem := by
    have hfgk : Fits w (gc + k) := hfitM _ (by
      have hct : (r3GlobalX A S).count true = xs.sum := unaryEncode_count_true xs
      omega)
    have hf4 := hfitB 4 (by omega); have hfa4 := hfitB (addr + 4) (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [h2b, h2a2, h2t2', h2m ▸ hm4, hfgk, hf4, hfa4]
    refine ⟨by wram_simp [h2b, h2m ▸ hm4], by wram_simp [h2t2', h2a2], by wram_simp [h2t2', h2a2],
      fun r hr hne ↦ ?_, h2m⟩
    have h1 : r ≠ R3Reg.bsRk := fun he ↦ by subst he; simp [R3Reg.bsRk, r3BSMap] at hr
    have h2 : r ≠ R3Reg.bsBase := fun he ↦ by subst he; simp [R3Reg.bsBase, r3BSMap] at hr
    have h3 : r ≠ R3Reg.t1 := fun he ↦ by subst he; simp [R3Reg.t1] at hr
    rw [Data.set_regs_of_ne h1, Data.set_regs_of_ne h2, Data.set_regs_of_ne h3,
      Data.set_regs_of_ne h3, Data.set_regs_of_ne hne]
  rcases hp2 with ⟨u3, hu3, h3bsB, h3bsRk, h3J, h3k, h3m⟩
  rcases binSelect1Code_exec hw5 hfitX1 hwXN hwXM hwXB hXb hgck_lt (h3m ▸ hX1At)
      (x := u3.comap r3BSMap) h3bsB h3bsRk with ⟨w4, hw4, hw4o, _, _, hw4m⟩
  set u4 := w4.extend r3BSMap u3
  have hu4 : ExecWithin w (binSelect1Code.rename r3BSMap) u3 u4 260 := hw4.rename r3BSMap_inj
  have h4o : u4.regs R3Reg.bsOut = pos1 := by
    change Function.extend r3BSMap w4.regs u3.regs (r3BSMap BinSelectReg.out) = _
    rw [r3BSMap_inj.extend_apply, hw4o]
  have h4k : ∀ r : Fin 52, r.val < 16 → u4.regs r = u3.regs r :=
    r3_extend_lt16 (fun _ ↦ by dsimp [r3BSMap]; omega) w4 u3
  have h4m : u4.mem = x.mem := hw4m.trans h3m
  have h4b := (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h2b)
  have h4a1 := (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h2a1)
  have h4a2 := (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h2a2)
  have h4A := (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h2A)
  have h4Aux := (h4k _ (by decide)).trans ((h3k _ (by decide) (by decide)).trans h2Aux)
  have h4J := (h4k _ (by decide)).trans h3J
  -- Step 4: `p3` + `r3PrefSumSub` -> `t2 = prefixSum xs p`
  have hp3 : ∃ u5, ExecWithin w (open R3Reg in ram[
      t1 ← bsOut - rJ; rR ← t1 - rAux; t2 ← #5; t2 ← base + t2; bsBase ← *t2]) u4 u5 5 ∧
      u5.regs R3Reg.t1 = p ∧ u5.regs R3Reg.rR = r ∧ u5.regs R3Reg.bsBase = r3X0Addr addr w A S ∧
      (∀ r : Fin 52, r.val < 14 → r ≠ R3Reg.rR → u5.regs r = u4.regs r) ∧ u5.mem = x.mem := by
    have hfp := hfitM p (by omega); have hfr := hfitM r (by omega)
    have hf5 := hfitB 5 (by omega); have hfa5 := hfitB (addr + 5) (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [h4o, h4J, h4Aux, h4b, h4m ▸ hm5, hfp, hfr, hf5, hfa5]
    refine ⟨by wram_simp [h4o, h4J]; rfl, by wram_simp [h4o, h4J, h4Aux]; rfl,
      by wram_simp [h4b, h4m ▸ hm5], fun r hr hne ↦ ?_, h4m⟩
    have h1 : r ≠ R3Reg.bsBase := fun he ↦ by subst he; simp [R3Reg.bsBase, r3BSMap] at hr
    have h2 : r ≠ R3Reg.t2 := fun he ↦ by subst he; simp [R3Reg.t2] at hr
    have h3 : r ≠ R3Reg.t1 := fun he ↦ by subst he; simp [R3Reg.t1] at hr
    rw [Data.set_regs_of_ne h1, Data.set_regs_of_ne h2, Data.set_regs_of_ne h2,
      Data.set_regs_of_ne hne, Data.set_regs_of_ne h3]
  rcases hp3 with ⟨u5, hu5, h5t1, h5R, h5bsB, h5k, h5m⟩
  rcases r3PrefSumSub_exec (xs := xs) hw5 hfitX0 hwXN hwXM hwXB hXb (by omega)
      (hfitM _ (by omega)) (h5m ▸ hX0At) h5bsB h5t1 with ⟨u6, hu6, h6t2, h6k, h6m⟩
  rw [h5m] at h6m
  have h65 : ∀ r : Fin 52, r.val < 14 → r ≠ R3Reg.rR → u6.regs r = u4.regs r :=
    fun r hr hne ↦ (h6k r (by omega)).trans (h5k r hr hne)
  have h6b := (h65 _ (by decide) (by decide)).trans h4b
  have h6a1 := (h65 _ (by decide) (by decide)).trans h4a1
  have h6a2 := (h65 _ (by decide) (by decide)).trans h4a2
  have h6A := (h65 _ (by decide) (by decide)).trans h4A
  have h6J := (h65 _ (by decide) (by decide)).trans h4J
  have h6R := (h6k _ (by decide)).trans h5R
  -- Step 5: `p4` + `r3PrefSumSub` on chunk `r`'s `A_r` -> `t2 = bucketLo A T c`
  set cAddr := r3ChunkAddr addr w A S hS r
  set T := r3Chunk A S r
  set Ar := r3ChunkA A S r
  obtain ⟨hc0m, hc1m, hc2m, _, _, _, _, hAr0At, hPermAt, _, _⟩ := hCAt r hr_lt
  obtain ⟨_, hfitA0, hwAN, hwAM, hwAB, hAb, hfitPF, _, hwTN, _, _, _, _, _, _, _⟩ :=
    hChunkFits r hr_lt
  have hAr_len : Ar.length = T.length + A := r3ChunkA_length hS r
  have hT_le_A : T.length ≤ A := r3Chunk_length_le A S r
  have htab_b : addr + 7 + r ≤ addr + r3Words w A S hS + 64 := by
    have h0 := r3ChunkAddr_mono addr w A S hS (Nat.zero_le (r3NumChunks A S.length))
    have hX1 : r3X1Addr addr A S = addr + 7 + r3NumChunks A S.length := rfl
    have hX0 : r3X0Addr addr w A S = r3X1Addr addr A S + binSelectWords w (r3GlobalX A S) := rfl
    have hr_lt' : r < r3NumChunks A S.length := hr_lt
    have hsh' : r3ChunkAddr addr w A S hS (r3NumChunks A S.length) =
        addr + r3ChunkAddr 0 w A S hS (r3NumChunks A S.length) := hsh
    change addr + 7 + r ≤ addr + r3ChunkAddr 0 w A S hS (r3NumChunks A S.length) + 64
    clear * - h0 hX1 hX0 hc0 hr_lt' hsh'; omega
  have hcAddr_b : cAddr + 6 ≤ addr + r3Words w A S hS + 64 := by
    have hsu := r3ChunkAddr_succ addr w A S hS r
    have hm := r3ChunkAddr_mono addr w A S hS (show r + 1 ≤ r3NumChunks A S.length from hr_lt)
    have hcw : 6 ≤ r3ChunkWords w A S hS r := by
      dsimp only [r3ChunkWords, r3ChunkOffsAddr, r3ChunkXFAddr, r3ChunkPermAddr,
        r3ChunkA0Addr, r3ChunkA1Addr]; omega
    have hsh' : r3ChunkAddr addr w A S hS (r3NumChunks A S.length) =
        addr + r3ChunkAddr 0 w A S hS (r3NumChunks A S.length) := hsh
    change r3ChunkAddr addr w A S hS r + 6 ≤
      addr + r3ChunkAddr 0 w A S hS (r3NumChunks A S.length) + 64
    clear * - hsu hm hcw hsh'; omega
  have hp4 : ∃ u7, ExecWithin w (open R3Reg in ram[
      rJ ← rJ - t2; t1 ← #6; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rR; rChunk ← *t1;
      t1 ← #1; t1 ← rChunk + t1; bsBase ← *t1; t1 ← arg1]) u6 u7 10 ∧
      u7.regs R3Reg.rJ = kloc ∧ u7.regs R3Reg.rChunk = cAddr ∧
      u7.regs R3Reg.bsBase = r3ChunkA0Addr cAddr w A S r ∧ u7.regs R3Reg.t1 = c ∧
      (∀ r : Fin 52, r.val < 14 → r ≠ R3Reg.rJ → r ≠ R3Reg.rChunk → u7.regs r = u6.regs r) ∧
      u7.mem = x.mem := by
    have hA_le_AC : A ≤ A * C := Nat.le_mul_of_pos_right A hC_pos
    have hfkl : Fits w kloc := hfitM kloc (by
      have := List.count_le_length (a := c) (l := T); omega)
    have hf6 := hfitB 6 (by omega); have hf1 := hfitB 1 (by omega)
    have hfa6 := hfitB (addr + 6) (by omega); have hfa7r := hfitB (addr + 7 + r) htab_b
    have hfc1 := hfitB (cAddr + 1) (by omega)
    have hmTab' : u6.mem (addr + 7 + r) = cAddr := h6m ▸ hmTab r hr_lt
    have hc1m' : u6.mem (cAddr + 1) = r3ChunkA0Addr cAddr w A S r := h6m ▸ hc1m
    refine WP.exists_execWithin ?_
    wram_exec [h6J, h6t2, h6b, h6R, h6a1, h6m ▸ hm6, hmTab', hc1m',
      hfkl, hf6, hf1, hfa6, hfa7r, hfc1]
    refine ⟨by wram_simp [h6J, h6t2]; rfl, by wram_simp [h6b, h6R, h6m ▸ hm6, hmTab'],
      by wram_simp [h6b, h6R, h6m ▸ hm6, hmTab', hc1m'],
      by wram_simp [h6a1], fun r hr hne1 hne2 ↦ ?_, h6m⟩
    have h1 : r ≠ R3Reg.bsBase := fun he ↦ by subst he; simp [R3Reg.bsBase, r3BSMap] at hr
    have h2 : r ≠ R3Reg.t1 := fun he ↦ by subst he; simp [R3Reg.t1] at hr
    wram_simp [hne1, hne2, h1, h2]
  rcases hp4 with ⟨u7, hu7, h7J, h7Ch, h7bsB, h7t1, h7k, h7m⟩
  have hlo_le : bucketLo A T c ≤ T.length := by
    have h1 := prefixSum_le_sum (r3ChunkCounts A S r) c
    rwa [r3ChunkCounts_sum hS r] at h1
  have hT_le_S : T.length ≤ S.length := by
    dsimp only [T]; rw [r3Chunk_eq]; simp
  rcases r3PrefSumSub_exec (xs := r3ChunkCounts A S r) hw5 hfitA0 hwAN hwAM hwAB hAb
      (by rw [r3ChunkCounts_length]; exact le_of_lt hc)
      (hfitM _ (by
        have h1 : A ≤ A * C := Nat.le_mul_of_pos_right A hC_pos
        change bucketLo A T c + c + 1 ≤ S.length + A * C + r3SampleStep A + 64
        clear * - hlo_le hT_le_S hc h1; omega))
      (h7m ▸ hAr0At) h7bsB h7t1 with ⟨u8, hu8, h8t2, h8k, h8m⟩
  rw [h7m] at h8m
  have h8t2' : u8.regs R3Reg.t2 = bucketLo A T c := h8t2
  have h86 : ∀ r : Fin 52, r.val < 14 → r ≠ R3Reg.rJ → r ≠ R3Reg.rChunk → u8.regs r = u6.regs r :=
    fun r hr h1 h2 ↦ (h8k r (by omega)).trans (h7k r hr h1 h2)
  have h8b := (h86 _ (by decide) (by decide) (by decide)).trans h6b
  have h8a1 := (h86 _ (by decide) (by decide) (by decide)).trans h6a1
  have h8a2 := (h86 _ (by decide) (by decide) (by decide)).trans h6a2
  have h8A := (h86 _ (by decide) (by decide) (by decide)).trans h6A
  have h8R := (h86 _ (by decide) (by decide) (by decide)).trans h6R
  have h8J := (h8k _ (by decide)).trans h7J
  have h8Ch := (h8k _ (by decide)).trans h7Ch
  -- Step 6: `p5` + `permFwdCode` -> `pfOut = strSelect T c kloc`
  have hq_lt : bucketLo A T c + kloc < T.length := by
    have h1 : bucketLo A T (c + 1) ≤ bucketLo A T A := prefixSum_mono _ hc
    have hkloc_lt' : kloc < T.count c := hkloc_lt
    rw [bucketLo_succ T hc, bucketLo_top (r3Chunk_lt hS r)] at h1
    change bucketLo A T c + T.count c ≤ T.length at h1; omega
  have hp5 : ∃ u9, ExecWithin w (open R3Reg in ram[
      t1 ← #2; t1 ← rChunk + t1; pfBase ← *t1; pfIdx ← t2 + rJ]) u8 u9 4 ∧
      u9.regs R3Reg.pfBase = r3ChunkPermAddr cAddr w A S r ∧
      u9.regs R3Reg.pfIdx = bucketLo A T c + kloc ∧
      (∀ r : Fin 52, r.val < 14 → u9.regs r = u8.regs r) ∧ u9.mem = x.mem := by
    have hf2 := hfitB 2 (by omega); have hfc2 := hfitB (cAddr + 2) (by omega)
    have hfq : Fits w (bucketLo A T c + kloc) := hfitM _ (by
      have h1 : A ≤ A * C := Nat.le_mul_of_pos_right A hC_pos; omega)
    have hc2m' : u8.mem (cAddr + 2) = r3ChunkPermAddr cAddr w A S r := h8m ▸ hc2m
    refine WP.exists_execWithin ?_
    wram_exec [h8Ch, h8t2', h8J, hc2m', hf2, hfc2, hfq]
    refine ⟨by wram_simp [h8Ch, hc2m'], by wram_simp [h8t2', h8J], fun r hr ↦ ?_, h8m⟩
    have h1 : r ≠ R3Reg.pfIdx := fun he ↦ by subst he; simp [R3Reg.pfIdx, r3FwdMap] at hr
    have h2 : r ≠ R3Reg.pfBase := fun he ↦ by subst he; simp [R3Reg.pfBase, r3FwdMap] at hr
    have h3 : r ≠ R3Reg.t1 := fun he ↦ by subst he; simp [R3Reg.t1] at hr
    wram_simp [h1, h2, h3]
  rcases hp5 with ⟨u9, hu9, h9pfB, h9pfI, h9k, h9m⟩
  rcases permFwdCode_exec (by omega) hfitPF hwTN hq_lt (h9m ▸ hPermAt)
      (x := u9.comap r3FwdMap) h9pfB h9pfI with ⟨w10, hw10, hw10o, _, _, hw10m⟩
  set u10 := w10.extend r3FwdMap u9
  have hu10 : ExecWithin w (permFwdCode.rename r3FwdMap) u9 u10 30 := hw10.rename r3FwdMap_inj
  have h10o : u10.regs R3Reg.pfOut = strSelect T c kloc := by
    change Function.extend r3FwdMap w10.regs u9.regs (r3FwdMap PermFwdReg.out) = _
    rw [r3FwdMap_inj.extend_apply, hw10o]
    exact bucketPerm_apply_eq (r3Chunk_lt hS r) hc hkloc_lt hq_lt
  have h10k : ∀ r : Fin 52, r.val < 16 → u10.regs r = u9.regs r :=
    r3_extend_lt16 (fun _ ↦ by dsimp [r3FwdMap]; omega) w10 u9
  have h10m : u10.mem = x.mem := hw10m.trans h9m
  have h10b := (h10k _ (by decide)).trans ((h9k _ (by decide)).trans h8b)
  have h10a1 := (h10k _ (by decide)).trans ((h9k _ (by decide)).trans h8a1)
  have h10a2 := (h10k _ (by decide)).trans ((h9k _ (by decide)).trans h8a2)
  have h10A := (h10k _ (by decide)).trans ((h9k _ (by decide)).trans h8A)
  have h10R := (h10k _ (by decide)).trans ((h9k _ (by decide)).trans h8R)
  -- Step 7: `p6` -> `out = r * A + strSelect T c kloc = strSelect S c k`
  have hp6 : ∃ y, ExecWithin w (open R3Reg in ram[t1 ← rR * rA; out ← t1 + pfOut]) u10 y 2 ∧
      y.regs R3Reg.out = strSelect S c k ∧ y.regs R3Reg.base = addr ∧
      y.regs R3Reg.arg1 = c ∧ y.regs R3Reg.arg2 = k ∧ y.mem = x.mem := by
    have hrA_le : r * A ≤ A * C := by
      rw [Nat.mul_comm r A]; exact Nat.mul_le_mul_left A (le_of_lt hr_lt)
    have hfrA := hfitM (r * A) (by omega)
    have hfout : Fits w (r * A + strSelect T c kloc) := by
      rw [← hsel_eq]; exact hfitM _ (le_trans (le_of_lt (strSelect_lt hk)) (by omega))
    refine WP.exists_execWithin ?_
    wram_exec [h10R, h10A, h10o, hfrA, hfout]
    refine ⟨by wram_simp [h10R, h10A, h10o]; exact hsel_eq.symm, by wram_simp [h10b],
      by wram_simp [h10a1], by wram_simp [h10a2], h10m⟩
  rcases hp6 with ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
  unfold r3SelectCode
  exact ⟨y, (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq (hu7.seq
      (hu8.seq (hu9.seq (hu10.seq hy)))))))))).mono (by decide), hyo, hyb, hya1, hya2, hym⟩

/-- **`r3AccessCode` correctness**: returns `S[i]` in at most `600 + 140 * r3PermParam A` Word-RAM
instructions (`O(log log A)` time) without modifying memory or input registers. -/
theorem r3AccessCode_exec {w addr A i : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A} {x : Data 52}
    (hA : 2 ≤ A) (hfits : R3Fits addr w A S hS) (hi : i < S.length)
    (hlayout : R3At addr w A S hS x.mem)
    (hbase : x.regs R3Reg.base = addr) (harg1 : x.regs R3Reg.arg1 = i) :
    ∃ y, ExecWithin w r3AccessCode x y (600 + 140 * r3PermParam A) ∧
      y.regs R3Reg.out = S[i]'hi ∧
      y.regs R3Reg.base = addr ∧ y.regs R3Reg.arg1 = i ∧ y.mem = x.mem := by
  have ⟨hw5, hfitW, hfitMax, _, _, _, _, _, _, _, hChunkFits⟩ := hfits
  have ⟨hm0, _, _, _, _, _, hm6, hmTab, _, _, hCAt⟩ := hlayout
  have hfitB : ∀ v, v ≤ addr + r3Words w A S hS + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt hv hfitW
  have hfitM : ∀ v, v ≤ S.length + A * r3NumChunks A S.length + r3SampleStep A + 64 → Fits w v :=
    fun _ hv ↦ lt_of_le_of_lt (le_trans hv (le_max_right _ _)) hfitMax
  have hsh := r3ChunkAddr_shift addr w A S hS (r3NumChunks A S.length)
  have hm0' : x.mem addr = A := by simpa using hm0
  set r := i / A; set j := i % A
  have hdec := r3_rank_decomp (by omega : 1 ≤ A) S 0 hi
  have hr_lt : r < r3NumChunks A S.length := hdec.1
  have hj_lt : j < (r3Chunk A S r).length := hdec.2.1
  have hjA : j < A := Nat.mod_lt i (by omega)
  have hij : r * A + j = i := by dsimp only [r, j]; rw [Nat.mul_comm, Nat.div_add_mod]
  set cAddr := r3ChunkAddr addr w A S hS r
  set T := r3Chunk A S r
  set Ar := r3ChunkA A S r
  obtain ⟨hc0m, _, hc2m, _, _, _, hAr1At, _, hPermAt, _, _⟩ := hCAt r hr_lt
  obtain ⟨hfitA1, _, hwAN, hwAM, hwAB, hAb, _, hfitPI, hwTN, hbTN, hsTN, hwbTN, _, _, _, _⟩ :=
    hChunkFits r hr_lt
  have htab_b : addr + 7 + r ≤ addr + r3Words w A S hS + 64 := by
    obtain ⟨hsh', h0, hX1, hX0, hc0⟩ := r3_layout_addr_eqs addr w A S hS
    omega
  have hcAddr_b : cAddr + 6 ≤ addr + r3Words w A S hS + 64 := by
    have hsu := r3ChunkAddr_succ addr w A S hS r
    have hm := r3ChunkAddr_mono addr w A S hS (show r + 1 ≤ r3NumChunks A S.length from hr_lt)
    have hcw := r3ChunkWords_ge_six w A S hS r
    change r3ChunkAddr addr w A S hS r + 6 ≤
      addr + r3ChunkAddr 0 w A S hS (r3NumChunks A S.length) + 64
    omega
  -- Step 1: `p1`
  have hp1 : ∃ u1, ExecWithin w (open R3Reg in ram[
      rA ← *base; rR ← arg1 / rA; rJ ← arg1 % rA;
      t1 ← #6; t1 ← base + t1; t1 ← *t1; t1 ← t1 + rR; rChunk ← *t1;
      t1 ← #2; t1 ← rChunk + t1; piBase ← *t1; piTarget ← rJ]) x u1 12 ∧
      u1.regs R3Reg.base = addr ∧ u1.regs R3Reg.arg1 = i ∧ u1.regs R3Reg.rChunk = cAddr ∧
      u1.regs R3Reg.piBase = r3ChunkPermAddr cAddr w A S r ∧ u1.regs R3Reg.piTarget = j ∧
      u1.mem = x.mem := by
    have hfr := hfitM r (le_trans (Nat.div_le_self i A) (by omega))
    have hfj := hfitM j (le_trans (Nat.mod_le i A) (by omega))
    have hf6 := hfitB 6 (by omega); have hf2 := hfitB 2 (by omega)
    have hfa6 := hfitB (addr + 6) (by omega); have hfa7r : Fits w (addr + 7 + i / A) :=
      hfitB (addr + 7 + r) htab_b
    have hfc2 := hfitB (cAddr + 2) (by omega)
    have hmTab' : x.mem (addr + 7 + i / A) = cAddr := hmTab r hr_lt
    have hc2m' : x.mem (cAddr + 2) = r3ChunkPermAddr cAddr w A S r := hc2m
    refine WP.exists_execWithin ?_
    wram_exec [hbase, harg1, hm0', hm6, hmTab', hc2m', hfr, hfj, hf6, hf2, hfa6, hfa7r, hfc2]
    wram_simp [hbase, harg1, hm0', hm6, hmTab', hc2m']; rfl
  rcases hp1 with ⟨u1, hu1, h1b, h1a1, h1Ch, h1piB, h1piT, h1m⟩
  -- Step 2: `permInvCode` -> `piOut = (π⁻¹ j).val`
  rcases permInvCode_exec (r3PermParam_pos A) hw5 hfitPI hwTN hbTN hsTN hwbTN hj_lt
      (h1m ▸ hPermAt) (x := u1.comap r3InvMap) h1piB h1piT with ⟨w2, hw2, hw2o, _, _, hw2m⟩
  set u2 := w2.extend r3InvMap u1
  have hu2 : ExecWithin w (permInvCode.rename r3InvMap) u1 u2 (260 + 140 * r3PermParam A) :=
    hw2.rename r3InvMap_inj
  set q := ((r3ChunkPerm hS r).symm ⟨j, hj_lt⟩).val
  have h2o : u2.regs R3Reg.piOut = q := by
    change Function.extend r3InvMap w2.regs u1.regs (r3InvMap PermInvReg.out) = _
    rw [r3InvMap_inj.extend_apply, hw2o]
  have h2k : ∀ r : Fin 52, r.val < 16 → u2.regs r = u1.regs r :=
    r3_extend_lt16 (fun _ ↦ by dsimp [r3InvMap]; omega) w2 u1
  have h2m : u2.mem = x.mem := hw2m.trans h1m
  have h2b := (h2k _ (by decide)).trans h1b
  have h2a1 := (h2k _ (by decide)).trans h1a1
  have h2Ch := (h2k _ (by decide)).trans h1Ch
  -- Step 3: `p2` + `binSelect1Code` on `Ar` -> `bsOut = bitSelect1 Ar q`
  have hsym := bucketPerm_symm_sym (r3Chunk_lt hS r) hj_lt
  have hq_cnt : q < Ar.count true := hsym.1
  have hp2 : ∃ u3, ExecWithin w (open R3Reg in (ram[
      rJ ← piOut; bsBase ← *rChunk; bsRk ← rJ] : Code .standard 52)) u2 u3 3 ∧
      u3.regs R3Reg.base = addr ∧ u3.regs R3Reg.arg1 = i ∧ u3.regs R3Reg.rJ = q ∧
      u3.regs R3Reg.bsBase = r3ChunkA1Addr cAddr ∧ u3.regs R3Reg.bsRk = q ∧ u3.mem = x.mem := by
    have hc0m' : u2.mem cAddr = r3ChunkA1Addr cAddr := by simpa [h2m] using hc0m
    refine WP.exists_execWithin ?_
    wram_exec [h2o, h2Ch, hc0m']
    wram_simp [h2b, h2a1, h2o, h2Ch, hc0m', h2m]
  rcases hp2 with ⟨u3, hu3, h3b, h3a1, h3J, h3bsB, h3bsRk, h3m⟩
  rcases binSelect1Code_exec hw5 hfitA1 hwAN hwAM hwAB hAb hq_cnt (h3m ▸ hAr1At)
      (x := u3.comap r3BSMap) h3bsB h3bsRk with ⟨w4, hw4, hw4o, _, _, hw4m⟩
  set u4 := w4.extend r3BSMap u3
  have hu4 : ExecWithin w (binSelect1Code.rename r3BSMap) u3 u4 260 := hw4.rename r3BSMap_inj
  have h4o : u4.regs R3Reg.bsOut = bitSelect1 Ar q := by
    change Function.extend r3BSMap w4.regs u3.regs (r3BSMap BinSelectReg.out) = _
    rw [r3BSMap_inj.extend_apply, hw4o]
  have h4k : ∀ r : Fin 52, r.val < 16 → u4.regs r = u3.regs r :=
    r3_extend_lt16 (fun _ ↦ by dsimp [r3BSMap]; omega) w4 u3
  have h4m : u4.mem = x.mem := hw4m.trans h3m
  have h4b := (h4k _ (by decide)).trans h3b
  have h4a1 := (h4k _ (by decide)).trans h3a1
  have h4J := (h4k _ (by decide)).trans h3J
  -- Step 4: `p3` -> `out = bitSelect1 Ar q - q = T[j] = S[i]`
  have hans : bitSelect1 Ar q - q = S[i]'hi := by
    have h1 : bitSelect1 Ar q - q = T[j]'hj_lt := hsym.2
    rw [h1]
    have h2 := r3Chunk_getElem (S := S) hjA (by rw [hij]; exact hi)
    have h3 : S[r * A + j]'(by rw [hij]; exact hi) = S[i]'hi := by congr 1
    exact h2.trans h3
  have hp3 : ∃ y, ExecWithin w (open R3Reg in (ram[out ← bsOut - rJ] : Code .standard 52)) u4 y 1 ∧
      y.regs R3Reg.out = S[i]'hi ∧ y.regs R3Reg.base = addr ∧ y.regs R3Reg.arg1 = i ∧
      y.mem = x.mem := by
    have hfans : Fits w (bitSelect1 Ar q - q) := by
      rw [hans]
      have hA_le : A ≤ A * r3NumChunks A S.length :=
        Nat.le_mul_of_pos_right A (r3NumChunks_pos (by omega) (by omega))
      exact hfitM _ (le_trans (le_of_lt (hS _ (List.getElem_mem hi))) (by omega))
    refine WP.exists_execWithin ?_
    wram_exec [h4o, h4J, hfans]
    exact ⟨by wram_simp [h4o, h4J, hans], by wram_simp [h4b], by wram_simp [h4a1], h4m⟩
  rcases hp3 with ⟨y, hy, hyo, hyb, hya1, hym⟩
  unfold r3AccessCode
  exact ⟨y, (hu1.seq (hu2.seq (hu3.seq (hu4.seq hy)))).mono (by omega), hyo, hyb, hya1, hym⟩

/-! ### Semantic Characterization Equations for Regime 3 Layout Addresses -/

theorem r3ChunkA1Addr_eq (addr : ℕ) : r3ChunkA1Addr addr = addr + 6 := rfl

theorem r3ChunkA0Addr_eq (addr w A : ℕ) (S : List ℕ) (r : ℕ) :
    r3ChunkA0Addr addr w A S r = r3ChunkA1Addr addr + binSelectWords w (r3ChunkA A S r) := rfl

theorem r3ChunkPermAddr_eq (addr w A : ℕ) (S : List ℕ) (r : ℕ) :
    r3ChunkPermAddr addr w A S r =
      r3ChunkA0Addr addr w A S r + binSelectWords w ((r3ChunkA A S r).map (!·)) := rfl

theorem r3ChunkXFAddr_eq (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkXFAddr addr w A S hS r =
      r3ChunkPermAddr addr w A S r + permWords w (r3ChunkPerm hS r) (r3PermParam A) := rfl

theorem r3ChunkOffsAddr_eq (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkOffsAddr addr w A S hS r =
      r3ChunkXFAddr addr w A S hS r +
        xfastWords w (r3XFastBits A) (r3SampleKeys_lt (A := A) (r3Chunk_length_le A S r)) := rfl

theorem r3ChunkWords_eq (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkWords w A S hS r =
      r3ChunkOffsAddr 0 w A S hS r +
        wordCount w (encodeArray (bitWidth A) (r3SampleOffs A (r3Chunk A S r))).length := rfl

theorem r3X1Addr_eq (addr A : ℕ) (S : List ℕ) :
    r3X1Addr addr A S = addr + 7 + r3NumChunks A S.length := rfl

theorem r3X0Addr_eq (addr w A : ℕ) (S : List ℕ) :
    r3X0Addr addr w A S = r3X1Addr addr A S + binSelectWords w (r3GlobalX A S) := rfl

theorem r3ChunkAddr_eq (addr w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) (r : ℕ) :
    r3ChunkAddr addr w A S hS r =
      r3X0Addr addr w A S + binSelectWords w ((r3GlobalX A S).map (!·)) +
        ((List.range r).map fun j ↦ r3ChunkWords w A S hS j).sum := rfl

theorem r3Words_eq (w A : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A) :
    r3Words w A S hS = r3ChunkAddr 0 w A S hS (r3NumChunks A S.length) := rfl

end Papers.arxiv_2311_02427
