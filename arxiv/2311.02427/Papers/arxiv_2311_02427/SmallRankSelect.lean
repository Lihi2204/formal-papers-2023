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

public import Papers.arxiv_2311_02427.SmallRankSelectBounds
import Mathlib.Tactic.Ring

/-!
# Small-Alphabet Word-RAM Rank / Select / Access (Lemma 8, Regime 1)

This module packs `buildR1Data A S` into Word-RAM memory (`R1At`, `packR1Mem`) and gives
verified `O(1)`-time Word-RAM programs `r1AccessCode` (`≤ 60` instrs), `r1RankCode` (`≤ 130`
instrs), and `r1SelectCode` (`≤ 380` instrs) for all `2 ≤ A` and sequences `S` over `Fin A`.
-/

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

public section

/-! ### Bit Offsets and Word-RAM Memory Layout for Regime 1 -/

/-- Bit offset of `frAccess` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffFrA (A : ℕ) (S : List ℕ) : ℕ :=
  (buildR1Data A S).rawBlocks.length * r1BlockWidth A S.length

/-- Bit offset of `frRank` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffFrR (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffFrA A S + (buildR1Data A S).frAccess.length * bitWidth A

/-- Bit offset of `frSelect` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffFrS (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffFrR A S + (buildR1Data A S).frRank.length * bitWidth (r1BlockSize A S.length)

/-- Bit offset of `superRank` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffSR (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffFrS A S + (buildR1Data A S).frSelect.length * bitWidth (r1BlockSize A S.length)

/-- Bit offset of `blockRank` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffBR (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffSR A S + (buildR1Data A S).superRank.length * bitWidth S.length

/-- Bit offset of `cSuperBase` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffCB (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffBR A S + (buildR1Data A S).blockRank.length * bitWidth (r1RankSuperSize A S.length)

/-- Bit offset of `superDir` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffSD (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffCB A S + (buildR1Data A S).cSuperBase.length * r1PtrWidth A S.length

/-- Bit offset of `longSuperArr` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffLS (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffSD A S + (buildR1Data A S).superDir.length * r1PtrWidth A S.length

/-- Bit offset of `miniDir` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffMD (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffLS A S + (buildR1Data A S).longSuperArr.length * bitWidth S.length

/-- Bit offset of `longMiniArr` inside `(buildR1Data A S).bits`. -/
@[expose] def r1OffLM (A : ℕ) (S : List ℕ) : ℕ :=
  r1OffMD A S + (buildR1Data A S).miniDir.length * bitWidth (r1SelT1 S.length)

/-- Number of `w`-bit words occupied by a packed Regime 1 structure (28-word header + bits). -/
@[expose] def r1Words (w A : ℕ) (S : List ℕ) : ℕ :=
  28 + wordCount w (buildR1Data A S).bits.length

theorem r1Words_eq (w A : ℕ) (S : List ℕ) :
    r1Words w A S = 28 + wordCount w (buildR1Data A S).bits.length := rfl

/-- Memory layout predicate stating `buildR1Data A S` is bit-packed at word address `addr`. -/
@[expose] def R1At (addr w A : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : Prop :=
  let N := S.length
  let b := r1BlockSize A N
  let s1 := r1RankSuperSize A N
  mem (addr + 0) = A ∧
  mem (addr + 1) = N ∧
  mem (addr + 2) = b ∧
  mem (addr + 3) = s1 ∧
  mem (addr + 4) = r1NumBlocks A N ∧
  mem (addr + 5) = r1NumRankSupers A N ∧
  mem (addr + 6) = r1L N ∧
  mem (addr + 7) = r1SelS1 N ∧
  mem (addr + 8) = r1SelS2 N ∧
  mem (addr + 9) = r1BlockWidth A N ∧
  mem (addr + 10) = bitWidth A ∧
  mem (addr + 11) = bitWidth b ∧
  mem (addr + 12) = bitWidth N ∧
  mem (addr + 13) = bitWidth s1 ∧
  mem (addr + 14) = r1PtrWidth A N ∧
  mem (addr + 15) = bitWidth (r1SelT1 N) ∧
  mem (addr + 16) = 0 ∧
  mem (addr + 17) = r1OffFrA A S ∧
  mem (addr + 18) = r1OffFrR A S ∧
  mem (addr + 19) = r1OffFrS A S ∧
  mem (addr + 20) = r1OffSR A S ∧
  mem (addr + 21) = r1OffBR A S ∧
  mem (addr + 22) = r1OffCB A S ∧
  mem (addr + 23) = r1OffSD A S ∧
  mem (addr + 24) = r1OffLS A S ∧
  mem (addr + 25) = r1OffMD A S ∧
  mem (addr + 26) = r1OffLM A S ∧
  mem (addr + 27) = b + 1 ∧
  BitsAt (addr + 28) w (buildR1Data A S).bits mem

/-- Explicit memory packer placing `buildR1Data A S` into `[addr, addr + r1Words w A S)`. -/
def packR1Mem (addr w A : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let N := S.length
  let b := r1BlockSize A N
  let s1 := r1RankSuperSize A N
  let memB := packBitsMem (addr + 28) w (buildR1Data A S).bits mem
  fun a ↦
    if a = addr + 0 then A
    else if a = addr + 1 then N
    else if a = addr + 2 then b
    else if a = addr + 3 then s1
    else if a = addr + 4 then r1NumBlocks A N
    else if a = addr + 5 then r1NumRankSupers A N
    else if a = addr + 6 then r1L N
    else if a = addr + 7 then r1SelS1 N
    else if a = addr + 8 then r1SelS2 N
    else if a = addr + 9 then r1BlockWidth A N
    else if a = addr + 10 then bitWidth A
    else if a = addr + 11 then bitWidth b
    else if a = addr + 12 then bitWidth N
    else if a = addr + 13 then bitWidth s1
    else if a = addr + 14 then r1PtrWidth A N
    else if a = addr + 15 then bitWidth (r1SelT1 N)
    else if a = addr + 16 then 0
    else if a = addr + 17 then r1OffFrA A S
    else if a = addr + 18 then r1OffFrR A S
    else if a = addr + 19 then r1OffFrS A S
    else if a = addr + 20 then r1OffSR A S
    else if a = addr + 21 then r1OffBR A S
    else if a = addr + 22 then r1OffCB A S
    else if a = addr + 23 then r1OffSD A S
    else if a = addr + 24 then r1OffLS A S
    else if a = addr + 25 then r1OffMD A S
    else if a = addr + 26 then r1OffLM A S
    else if a = addr + 27 then b + 1
    else memB a

theorem packR1Mem_spec {addr w A : ℕ} (S : List ℕ) (mem : ℕ → ℕ) :
    R1At addr w A S (packR1Mem addr w A S mem) := by
  dsimp only [R1At, packR1Mem]
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  rw [bitsAt_iff]
  intro j hj
  have hneq : ∀ k < 28, addr + 28 + j ≠ addr + k := by intro k hk; omega
  simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
    hneq 4 (by omega), hneq 5 (by omega), hneq 6 (by omega), hneq 7 (by omega),
    hneq 8 (by omega), hneq 9 (by omega), hneq 10 (by omega), hneq 11 (by omega),
    hneq 12 (by omega), hneq 13 (by omega), hneq 14 (by omega), hneq 15 (by omega),
    hneq 16 (by omega), hneq 17 (by omega), hneq 18 (by omega), hneq 19 (by omega),
    hneq 20 (by omega), hneq 21 (by omega), hneq 22 (by omega), hneq 23 (by omega),
    hneq 24 (by omega), hneq 25 (by omega), hneq 26 (by omega), hneq 27 (by omega), ↓reduceIte]
  exact (bitsAt_iff.mp (bitsAt_packBitsMem (addr + 28) w (buildR1Data A S).bits mem)) j hj

theorem r1At_of_eq_on {addr w A : ℕ} {S : List ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : R1At addr w A S mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + r1Words w A S → mem₂ a = mem₁ a) :
    R1At addr w A S mem₂ := by
  rcases h with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15,
    m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, mB⟩
  have hrw : r1Words w A S = 28 + wordCount w (buildR1Data A S).bits.length := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [heq _ (by omega) (by omega)]; exact m4
  · rw [heq _ (by omega) (by omega)]; exact m5
  · rw [heq _ (by omega) (by omega)]; exact m6
  · rw [heq _ (by omega) (by omega)]; exact m7
  · rw [heq _ (by omega) (by omega)]; exact m8
  · rw [heq _ (by omega) (by omega)]; exact m9
  · rw [heq _ (by omega) (by omega)]; exact m10
  · rw [heq _ (by omega) (by omega)]; exact m11
  · rw [heq _ (by omega) (by omega)]; exact m12
  · rw [heq _ (by omega) (by omega)]; exact m13
  · rw [heq _ (by omega) (by omega)]; exact m14
  · rw [heq _ (by omega) (by omega)]; exact m15
  · rw [heq _ (by omega) (by omega)]; exact m16
  · rw [heq _ (by omega) (by omega)]; exact m17
  · rw [heq _ (by omega) (by omega)]; exact m18
  · rw [heq _ (by omega) (by omega)]; exact m19
  · rw [heq _ (by omega) (by omega)]; exact m20
  · rw [heq _ (by omega) (by omega)]; exact m21
  · rw [heq _ (by omega) (by omega)]; exact m22
  · rw [heq _ (by omega) (by omega)]; exact m23
  · rw [heq _ (by omega) (by omega)]; exact m24
  · rw [heq _ (by omega) (by omega)]; exact m25
  · rw [heq _ (by omega) (by omega)]; exact m26
  · rw [heq _ (by omega) (by omega)]; exact m27
  · rw [bitsAt_iff] at mB ⊢; intro q hq; rw [heq _ (by omega) (by omega)]; exact mB q hq

theorem packR1Mem_eq_of_outside {addr w A a : ℕ} (S : List ℕ) (mem : ℕ → ℕ)
    (hout : a < addr ∨ addr + r1Words w A S ≤ a) :
    packR1Mem addr w A S mem a = mem a := by
  dsimp only [packR1Mem, r1Words] at hout ⊢
  have hneq : ∀ k < 28, a ≠ addr + k := by intro k hk; omega
  simp only [hneq 0 (by omega), hneq 1 (by omega), hneq 2 (by omega), hneq 3 (by omega),
    hneq 4 (by omega), hneq 5 (by omega), hneq 6 (by omega), hneq 7 (by omega),
    hneq 8 (by omega), hneq 9 (by omega), hneq 10 (by omega), hneq 11 (by omega),
    hneq 12 (by omega), hneq 13 (by omega), hneq 14 (by omega), hneq 15 (by omega),
    hneq 16 (by omega), hneq 17 (by omega), hneq 18 (by omega), hneq 19 (by omega),
    hneq 20 (by omega), hneq 21 (by omega), hneq 22 (by omega), hneq 23 (by omega),
    hneq 24 (by omega), hneq 25 (by omega), hneq 26 (by omega), hneq 27 (by omega), ↓reduceIte]
  exact packBitsMem_eq_of_outside _ mem (by omega)

/-! ### Bit-Slice Extraction for All 11 Packed Arrays -/

private lemma r1_slice_array {pre suf : List Bool} {arr : List ℕ} {bw i : ℕ}
    (hvals : ∀ v ∈ arr, v < 2 ^ bw) (hi : i < arr.length) :
    pre.length + i * bw + bw ≤ (pre ++ encodeArray bw arr ++ suf).length ∧
    bitsToNat (((pre ++ encodeArray bw arr ++ suf).drop (pre.length + i * bw)).take bw) =
      arr[i]'hi := by
  have hstep : i * bw + bw ≤ arr.length * bw := by
    have h1 : (i + 1) * bw ≤ arr.length * bw := Nat.mul_le_mul_right bw hi
    have h2 : (i + 1) * bw = i * bw + bw := by ring
    omega
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, length_encodeArray]; omega
  · have hmid := slice_append_middle pre (encodeArray bw arr) suf (pos := i * bw) (len := bw)
      (by rw [length_encodeArray]; exact hstep)
    rw [hmid, bitsToNat_slice_encodeArray bw arr i hi,
      Nat.mod_eq_of_lt (hvals _ (List.getElem_mem hi))]

theorem r1_read_arrays {A : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A) :
    let D := buildR1Data A S
    let N := S.length
    let b := r1BlockSize A N
    let s1 := r1RankSuperSize A N
    let wBlk := r1BlockWidth A N
    let wA := bitWidth A
    let wB := bitWidth b
    let wN := bitWidth N
    let wS1 := bitWidth s1
    let wPtr := r1PtrWidth A N
    let wT1 := bitWidth (r1SelT1 N)
    (∀ i (hi : i < D.rawBlocks.length), i * wBlk + wBlk ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (i * wBlk)).take wBlk) = D.rawBlocks[i]'hi) ∧
    (∀ i (hi : i < D.frAccess.length), r1OffFrA A S + i * wA + wA ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffFrA A S + i * wA)).take wA) = D.frAccess[i]'hi) ∧
    (∀ i (hi : i < D.frRank.length), r1OffFrR A S + i * wB + wB ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffFrR A S + i * wB)).take wB) = D.frRank[i]'hi) ∧
    (∀ i (hi : i < D.frSelect.length), r1OffFrS A S + i * wB + wB ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffFrS A S + i * wB)).take wB) = D.frSelect[i]'hi) ∧
    (∀ i (hi : i < D.superRank.length), r1OffSR A S + i * wN + wN ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffSR A S + i * wN)).take wN) = D.superRank[i]'hi) ∧
    (∀ i (hi : i < D.blockRank.length), r1OffBR A S + i * wS1 + wS1 ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffBR A S + i * wS1)).take wS1) = D.blockRank[i]'hi) ∧
    (∀ i (hi : i < D.cSuperBase.length), r1OffCB A S + i * wPtr + wPtr ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffCB A S + i * wPtr)).take wPtr) = D.cSuperBase[i]'hi) ∧
    (∀ i (hi : i < D.superDir.length), r1OffSD A S + i * wPtr + wPtr ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffSD A S + i * wPtr)).take wPtr) = D.superDir[i]'hi) ∧
    (∀ i (hi : i < D.longSuperArr.length), r1OffLS A S + i * wN + wN ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffLS A S + i * wN)).take wN) = D.longSuperArr[i]'hi) ∧
    (∀ i (hi : i < D.miniDir.length), r1OffMD A S + i * wT1 + wT1 ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffMD A S + i * wT1)).take wT1) = D.miniDir[i]'hi) ∧
    (∀ i (hi : i < D.longMiniArr.length), r1OffLM A S + i * wT1 + wT1 ≤ D.bits.length ∧
      bitsToNat ((D.bits.drop (r1OffLM A S + i * wT1)).take wT1) = D.longMiniArr[i]'hi) := by
  intro D N b s1 wBlk wA wB wN wS1 wPtr wT1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := r1_array_values_lt hA hS
  have hbits := (buildR1Data_spec A S).2.2.2.2.2.2.2.2.2.2.2.2.2
  set e0 := encodeArray wBlk D.rawBlocks
  set e1 := encodeArray wA D.frAccess
  set e2 := encodeArray wB D.frRank
  set e3 := encodeArray wB D.frSelect
  set e4 := encodeArray wN D.superRank
  set e5 := encodeArray wS1 D.blockRank
  set e6 := encodeArray wPtr D.cSuperBase
  set e7 := encodeArray wPtr D.superDir
  set e8 := encodeArray wN D.longSuperArr
  set e9 := encodeArray wT1 D.miniDir
  set e10 := encodeArray wT1 D.longMiniArr
  have hbits' : D.bits = e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 := hbits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hsplit : D.bits = [] ++ e0 ++
        (e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have h := r1_slice_array (pre := [])
      (suf := e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10) h1 hi
    rw [← hsplit] at h
    simpa [List.length_nil, Nat.zero_add] using h
  · intro i hi
    have hsplit : D.bits = e0 ++ e1 ++ (e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : e0.length = r1OffFrA A S := by simp [e0, length_encodeArray, r1OffFrA, D, wBlk, N]
    rw [hsplit, ← hpre]
    exact r1_slice_array h2 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1) ++ e2 ++ (e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1).length = r1OffFrR A S := by
      simp [e0, e1, length_encodeArray, r1OffFrR, r1OffFrA, D, wBlk, wA, N]
    rw [hsplit, ← hpre]
    exact r1_slice_array h3 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2) ++ e3 ++ (e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2).length = r1OffFrS A S := by
      simp [e0, e1, e2, length_encodeArray, r1OffFrS, r1OffFrR, r1OffFrA, D, wBlk, wA, wB, N, b,
        Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h4 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2 ++ e3) ++ e4 ++ (e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2 ++ e3).length = r1OffSR A S := by
      simp [e0, e1, e2, e3, length_encodeArray, r1OffSR, r1OffFrS, r1OffFrR, r1OffFrA, D,
        wBlk, wA, wB, N, b, Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h5 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2 ++ e3 ++ e4) ++ e5 ++ (e6 ++ e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2 ++ e3 ++ e4).length = r1OffBR A S := by
      simp [e0, e1, e2, e3, e4, length_encodeArray, r1OffBR, r1OffSR, r1OffFrS, r1OffFrR,
        r1OffFrA, D, wBlk, wA, wB, wN, N, b, Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h6 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5) ++ e6 ++ (e7 ++ e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5).length = r1OffCB A S := by
      simp [e0, e1, e2, e3, e4, e5, length_encodeArray, r1OffCB, r1OffBR, r1OffSR, r1OffFrS,
        r1OffFrR, r1OffFrA, D, wBlk, wA, wB, wN, wS1, N, b, s1, Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h7 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6) ++ e7 ++ (e8 ++ e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6).length = r1OffSD A S := by
      simp [e0, e1, e2, e3, e4, e5, e6, length_encodeArray, r1OffSD, r1OffCB, r1OffBR, r1OffSR,
        r1OffFrS, r1OffFrR, r1OffFrA, D, wBlk, wA, wB, wN, wS1, wPtr, N, b, s1, Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h8 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7) ++ e8 ++ (e9 ++ e10) := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7).length = r1OffLS A S := by
      simp [e0, e1, e2, e3, e4, e5, e6, e7, length_encodeArray, r1OffLS, r1OffSD, r1OffCB,
        r1OffBR, r1OffSR, r1OffFrS, r1OffFrR, r1OffFrA, D, wBlk, wA, wB, wN, wS1, wPtr, N, b, s1,
        Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h9 hi
  · intro i hi
    have hsplit : D.bits = (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8) ++ e9 ++ e10 :=
      hbits'
    have hpre : (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8).length = r1OffMD A S := by
      simp [e0, e1, e2, e3, e4, e5, e6, e7, e8, length_encodeArray, r1OffMD, r1OffLS, r1OffSD,
        r1OffCB, r1OffBR, r1OffSR, r1OffFrS, r1OffFrR, r1OffFrA, D, wBlk, wA, wB, wN, wS1,
        wPtr, N, b, s1, Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h10 hi
  · intro i hi
    have hsplit : D.bits =
        (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9) ++ e10 ++ [] := by
      rw [hbits']; simp [List.append_assoc]
    have hpre : (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9).length =
        r1OffLM A S := by
      simp [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, length_encodeArray, r1OffLM, r1OffMD,
        r1OffLS, r1OffSD, r1OffCB, r1OffBR, r1OffSR, r1OffFrS, r1OffFrR, r1OffFrA, D, wBlk,
        wA, wB, wN, wS1, wPtr, wT1, N, b, s1, Nat.add_assoc]
    rw [hsplit, ← hpre]
    exact r1_slice_array h11 hi

/-! ### Register Map and `readBitsCode` Wrapper for Regime 1 (`Fin 26`) -/

-- Named register indices (`Fin 26`) for Regime 1 Word-RAM programs.
namespace R1Reg
/-- Base address register. -/ @[expose] def base : Fin 26 := 0
/-- First query argument register. -/ @[expose] def arg1 : Fin 26 := 1
/-- Second query argument register. -/ @[expose] def arg2 : Fin 26 := 2
/-- Output register. -/ @[expose] def out : Fin 26 := 3
/-- Alphabet size scratch register. -/ @[expose] def rA : Fin 26 := 4
/-- Block size scratch register. -/ @[expose] def rB : Fin 26 := 5
/-- Quotient/block index scratch register. -/ @[expose] def rQ : Fin 26 := 6
/-- Offset scratch register. -/ @[expose] def rOff : Fin 26 := 7
/-- Packed block value scratch register. -/ @[expose] def rBlk : Fin 26 := 8
/-- Long/short flag scratch register. -/ @[expose] def rFlag : Fin 26 := 9
/-- First directory pointer scratch register. -/ @[expose] def rPtr1 : Fin 26 := 10
/-- Second directory pointer scratch register. -/ @[expose] def rPtr2 : Fin 26 := 11
/-- Remainder scratch register. -/ @[expose] def rRem : Fin 26 := 12
/-- First temporary register. -/ @[expose] def rTmp : Fin 26 := 13
/-- Second temporary register. -/ @[expose] def rTmp2 : Fin 26 := 14
/-- Bit-width scratch register. -/ @[expose] def rW : Fin 26 := 15
/-- `readBitsCode` base address register. -/ @[expose] def sBase : Fin 26 := 16
/-- `readBitsCode` bit position register. -/ @[expose] def sPos : Fin 26 := 17
/-- `readBitsCode` bit length register. -/ @[expose] def sLen : Fin 26 := 18
/-- `readBitsCode` output register. -/ @[expose] def sOut : Fin 26 := 19

theorem sBase_val : sBase.val = 16 := rfl
theorem sPos_val : sPos.val = 17 := rfl
theorem sLen_val : sLen.val = 18 := rfl
end R1Reg

/-- Injective map embedding `readBitsCode`'s 10 registers into slots `16 .. 25`. -/
@[expose] def r1ReadMap : Fin 10 → Fin 26 := fun i ↦ ⟨16 + i.val, by omega⟩

theorem r1ReadMap_injective : Function.Injective r1ReadMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [r1ReadMap] at this; omega

/-- Embedded `readBitsCode` subroutine inside `Fin 26`. -/
@[expose] def r1CallRead : Code .standard 26 := readBitsCode.rename r1ReadMap

private lemma r1_extend_lt16 (w1 : Data 10) (u : Data 26) (r : Fin 26) (hr : r.val < 16) :
    (w1.extend r1ReadMap u).regs r = u.regs r := by
  dsimp [Data.extend]
  rw [Function.extend_apply']
  intro ⟨i, hi⟩
  have := congrArg Fin.val hi; dsimp [r1ReadMap] at this; omega

theorem r1CallRead_exec {w addr A bitPos bitLen : ℕ} {S : List ℕ} {u : Data 26}
    (hw : 5 ≤ w) (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hbitsAt : BitsAt (addr + 28) w (buildR1Data A S).bits u.mem)
    (hlen_pos : 1 ≤ bitLen) (hlen_lt : bitLen < w)
    (hslice : bitPos + bitLen ≤ (buildR1Data A S).bits.length)
    (hsBase : u.regs R1Reg.sBase = addr + 28)
    (hsPos : u.regs R1Reg.sPos = bitPos)
    (hsLen : u.regs R1Reg.sLen = bitLen) :
    ∃ v, ExecWithin w r1CallRead u v 18 ∧
      v.regs R1Reg.sOut = bitsToNat (((buildR1Data A S).bits.drop bitPos).take bitLen) ∧
      v.regs R1Reg.sBase = addr + 28 ∧
      v.regs R1Reg.sPos = bitPos ∧
      v.regs R1Reg.sLen = bitLen ∧
      (∀ r : Fin 26, r.val < 16 → v.regs r = u.regs r) ∧
      v.mem = u.mem := by
  have hfit_pos : Fits w (bitPos + bitLen) := lt_of_le_of_lt (by omega) hbits_fit
  have hfit_addr : Fits w (addr + 28 + wordCount w (buildR1Data A S).bits.length) := by
    have hwc : wordCount w (buildR1Data A S).bits.length ≤ (buildR1Data A S).bits.length + 1 := by
      rw [wordCount_eq]
      have h2 : (buildR1Data A S).bits.length + w - 1 <
          w * ((buildR1Data A S).bits.length + 2) := by
        have : w * ((buildR1Data A S).bits.length + 2) =
            (buildR1Data A S).bits.length * w + 2 * w := by ring
        have : (buildR1Data A S).bits.length ≤ (buildR1Data A S).bits.length * w :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h3 := Nat.div_lt_of_lt_mul h2
      omega
    exact lt_of_le_of_lt (by omega) hbits_fit
  rcases readBitsCode_exec (w := w) (base := addr + 28) (pos := bitPos) (len := bitLen)
      (bits := (buildR1Data A S).bits) (x := u.comap r1ReadMap)
      (by omega : 2 ≤ w) hlen_pos hlen_lt hslice hbitsAt hfit_addr hfit_pos
      hsBase hsPos hsLen with
    ⟨w1, hw1, hout, hwb, hwp, hwl, hwm⟩
  refine ⟨w1.extend r1ReadMap u, hw1.rename r1ReadMap_injective, ?_, ?_, ?_, ?_,
    fun r hr ↦ r1_extend_lt16 w1 u r hr, hwm⟩
  · change Function.extend r1ReadMap w1.regs u.regs (r1ReadMap 3) = _
    rw [r1ReadMap_injective.extend_apply]; exact hout
  · change Function.extend r1ReadMap w1.regs u.regs (r1ReadMap 0) = _
    rw [r1ReadMap_injective.extend_apply]; exact hwb
  · change Function.extend r1ReadMap w1.regs u.regs (r1ReadMap 1) = _
    rw [r1ReadMap_injective.extend_apply]; exact hwp
  · change Function.extend r1ReadMap w1.regs u.regs (r1ReadMap 2) = _
    rw [r1ReadMap_injective.extend_apply]; exact hwl


/-! ### Regime 1 Word-RAM `access` Program (`≤ 60` instructions) -/

private def r1AccessPrep1 : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #2; rTmp ← base + rTmp; rB ← *rTmp;
    rQ ← arg1 / rB; rOff ← arg1 % rB;
    rTmp ← #28; sBase ← base + rTmp;
    rTmp ← #9; rTmp ← base + rTmp; sLen ← *rTmp;
    sPos ← rQ * sLen]

private def r1AccessPrep2 : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← sOut * rB; rTmp ← rTmp + rOff;
    rTmp2 ← #10; rTmp2 ← base + rTmp2; sLen ← *rTmp2;
    rTmp ← rTmp * sLen;
    rTmp2 ← #17; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]

/-- Copy the `ReadBits` output register `R1Reg.sOut` into `R1Reg.out`. -/
@[expose] def r1CopyOut : Code .standard 26 :=
  open R1Reg in ram[out ← sOut]

/-- Word-RAM `access(i)` program for Regime 1 (`≤ 60` instructions). -/
def r1AccessCode : Code .standard 26 :=
  r1AccessPrep1.seq <| r1CallRead.seq <| r1AccessPrep2.seq <| r1CallRead.seq r1CopyOut

private lemma r1AccessPrep1_exec {w addr i b wBlk bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (_hb : 0 < b)
    (hi : i ≤ bound) (hpos : (i / b) * wBlk ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = i)
    (hm2 : x.mem (addr + 2) = b) (hm9 : x.mem (addr + 9) = wBlk) :
    ∃ y, ExecWithin w r1AccessPrep1 x y 11 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = i ∧ y.regs R1Reg.rB = b ∧
      y.regs R1Reg.rQ = i / b ∧ y.regs R1Reg.rOff = i % b ∧
      y.regs R1Reg.sBase = addr + 28 ∧ y.regs R1Reg.sLen = wBlk ∧
      y.regs R1Reg.sPos = (i / b) * wBlk ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hf2 := hfit 2 (by omega); have hf9 := hfit 9 (by omega); have hf28 := hfit 28 (by omega)
  have hfa2 := hfit (addr + 2) (by omega); have hfa9 := hfit (addr + 9) (by omega)
  have hfa28 := hfit (addr + 28) haddr
  have hfq := hfit (i / b) ((Nat.div_le_self i b).trans hi)
  have hfo := hfit (i % b) ((Nat.mod_le i b).trans hi)
  have hfp := hfit (i / b * wBlk) hpos
  refine WP.exists_execWithin ?_
  unfold r1AccessPrep1
  wram_exec [hbase, harg1, hm2, hm9, hf2, hf9, hf28, hfa2, hfa9, hfa28, hfq, hfo, hfp]
  wram_simp [hbase, harg1, hm2, hm9]

private lemma r1AccessPrep2_exec {w addr blk b off wA oFrA bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwA : 1 ≤ wA)
    (hpos : oFrA + (blk * b + off) * wA ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hB : x.regs R1Reg.rB = b)
    (hOff : x.regs R1Reg.rOff = off) (hOut : x.regs R1Reg.sOut = blk)
    (hm10 : x.mem (addr + 10) = wA) (hm17 : x.mem (addr + 17) = oFrA) :
    ∃ y, ExecWithin w r1AccessPrep2 x y 10 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = wA ∧
      y.regs R1Reg.sPos = oFrA + (blk * b + off) * wA ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : blk * b + off ≤ (blk * b + off) * wA := Nat.le_mul_of_pos_right _ hwA
  have hfb := hfit (blk * b) (by omega)
  have hfi := hfit (blk * b + off) (by omega)
  have hf10 := hfit 10 (by omega); have hf17 := hfit 17 (by omega)
  have hfa10 := hfit (addr + 10) (by omega); have hfa17 := hfit (addr + 17) (by omega)
  have hfm := hfit ((blk * b + off) * wA) (by omega)
  have hfp := hfit (oFrA + (blk * b + off) * wA) hpos
  refine WP.exists_execWithin ?_
  unfold r1AccessPrep2
  wram_exec [hbase, hB, hOff, hOut, hm10, hm17, hfb, hfi, hf10, hf17, hfa10, hfa17, hfm, hfp]
  wram_simp [hbase, hB, hOff, hOut, hm10, hm17]

theorem r1CopyOut_exec {w val : ℕ} {x : Data 26} (hsOut : x.regs R1Reg.sOut = val) :
    ∃ y, ExecWithin w r1CopyOut x y 1 ∧
      y.regs R1Reg.out = val ∧ y.regs R1Reg.base = x.regs R1Reg.base ∧
      y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧ y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧
      y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold r1CopyOut
  wram_exec [hsOut]
  wram_simp

/-- **`r1AccessCode` correctness**: returns `S[i]` in at most `60` Word-RAM instructions. -/
theorem r1AccessCode_exec {w addr A i : ℕ} {S : List ℕ} {x : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwBlk_lt : r1BlockWidth A S.length < w) (hwA_lt : bitWidth A < w)
    (hi : i < S.length)
    (hlayout : R1At addr w A S x.mem)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = i) :
    ∃ y, ExecWithin w r1AccessCode x y 60 ∧
      y.regs R1Reg.out = S[i]'hi ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = i ∧ y.mem = x.mem := by
  set D := buildR1Data A S; set N := S.length; set b := r1BlockSize A N
  set wBlk := r1BlockWidth A N; set wA := bitWidth A
  set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have ⟨_, _, hb_pos, _, _, _, _, _⟩ := r1Params_pos A N
  have hwBlk_pos : 1 ≤ wBlk := one_le_bitWidth _
  have hwA_pos : 1 ≤ wA := one_le_bitWidth A
  have ⟨_, _, hm2, _, _, _, _, _, _, hm9, hm10, _, _, _, _, _, _, hm17, _, _, _, _, _, _, _, _, _,
    _, hbitsAt⟩ := hlayout
  obtain ⟨hread_raw, hread_frA, _, _, _, _, _, _, _, _, _⟩ := r1_read_arrays hA hS
  have hq_lt : i / b < D.rawBlocks.length := by
    rw [(buildR1Data_spec A S).2.2.1]; simp only [List.length_map, List.length_range]
    have : i / b ≤ N / b := Nat.div_le_div_right (le_of_lt hi)
    change i / b < N / b + 1 + 1; omega
  have hraw_r := hread_raw (i / b) hq_lt
  have hblk_lt : D.rawBlocks[i / b]'hq_lt < A ^ b :=
    (r1_rawBlock_unpack (by omega) hS (by
      have : i / b ≤ N / b := Nat.div_le_div_right (le_of_lt hi)
      change i / b < N / b + 1 + 1; omega)).1
  have hoff_lt : i % b < b := Nat.mod_lt i (by omega)
  obtain ⟨hfrA_lt, _⟩ := r1_frAccess_getElem A S hblk_lt hoff_lt
  have hfrA_r := hread_frA (D.rawBlocks[i / b]'hq_lt * b + i % b) hfrA_lt
  have hN_le_bits : N ≤ D.bits.length := r1_length_le_bits hA
  have hraw_b : i / b * wBlk + wBlk ≤ D.bits.length := hraw_r.1
  have hfrA_b : r1OffFrA A S + (D.rawBlocks[i / b]'hq_lt * b + i % b) * wA + wA ≤
      D.bits.length := hfrA_r.1
  have hraw_le : i / r1BlockSize A S.length * r1BlockWidth A S.length ≤ bound := by
    change i / b * wBlk ≤ addr + D.bits.length + 64; omega
  have hfrA_le : r1OffFrA A S + (D.rawBlocks[i / b]'hq_lt * b + i % b) * wA ≤ bound := by
    change _ ≤ addr + D.bits.length + 64; omega
  unfold r1AccessCode
  rcases r1AccessPrep1_exec hbound (by omega) hb_pos (by omega) hraw_le hbase harg1 hm2 hm9 with
    ⟨x1, hx1, h1b, h1a, h1B, _, h1Off, h1sB, h1sL, h1sP, h1m⟩
  rcases r1CallRead_exec hw hbits_fit (h1m ▸ hbitsAt) hwBlk_pos hwBlk_lt hraw_r.1
      h1sB h1sP h1sL with ⟨x2, hx2, h2out, h2sB, _, _, h2k, h2m⟩
  rw [hraw_r.2] at h2out
  rcases r1AccessPrep2_exec hbound (by omega) hwA_pos hfrA_le
      ((h2k _ (by decide)).trans h1b) ((h2k _ (by decide)).trans h1B)
      ((h2k _ (by decide)).trans h1Off) h2out (h2m ▸ h1m ▸ hm10) (h2m ▸ h1m ▸ hm17) with
    ⟨x3, hx3, h3b, h3a, h3sB, h3sL, h3sP, h3m⟩
  rw [(h2k _ (by decide)).trans h1a] at h3a
  rw [h2sB] at h3sB
  rcases r1CallRead_exec hw hbits_fit (h3m ▸ h2m ▸ h1m ▸ hbitsAt) hwA_pos hwA_lt hfrA_r.1
      h3sB h3sP h3sL with ⟨x4, hx4, h4out, _, _, _, h4k, h4m⟩
  rw [hfrA_r.2] at h4out
  rcases r1CopyOut_exec h4out with ⟨y, hy, hyo, hyb, hya, _, hym⟩
  rw [(h4k _ (by decide)).trans h3b] at hyb
  rw [(h4k _ (by decide)).trans h3a] at hya
  refine ⟨y, (hx1.seq (hx2.seq (hx3.seq (hx4.seq hy)))).mono (by decide), ?_, hyb, hya,
    hym.trans (h4m.trans (h3m.trans (h2m.trans h1m)))⟩
  rw [hyo]
  have hlook := r1_access_lookup_eq (by omega) hS hi
  dsimp only at hlook
  have hget_raw : D.rawBlocks.getD (i / b) 0 = D.rawBlocks[i / b]'hq_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt]; rfl
  rw [hget_raw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfrA_lt] at hlook
  exact hlook

/-! ### Regime 1 Word-RAM `rank` Program (`≤ 135` instructions) -/

private def r1RankStep1 : Code .standard 26 :=
  open R1Reg in ram[
    rTmp ← #28; sBase ← base + rTmp;
    rTmp ← #3; rTmp ← base + rTmp; rTmp ← *rTmp;
    rQ ← arg2 / rTmp;
    rTmp ← #5; rTmp ← base + rTmp; rTmp ← *rTmp;
    rTmp ← arg1 * rTmp; rTmp ← rTmp + rQ;
    rTmp2 ← #12; rTmp2 ← base + rTmp2; sLen ← *rTmp2;
    rTmp ← rTmp * sLen;
    rTmp2 ← #20; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]

private def r1RankStep2 : Code .standard 26 :=
  open R1Reg in ram[
    rFlag ← sOut;
    rTmp ← #2; rTmp ← base + rTmp; rB ← *rTmp;
    rQ ← arg2 / rB; rOff ← arg2 % rB;
    rTmp ← #4; rTmp ← base + rTmp; rTmp ← *rTmp;
    rTmp ← arg1 * rTmp; rTmp ← rTmp + rQ;
    rTmp2 ← #13; rTmp2 ← base + rTmp2; sLen ← *rTmp2;
    rTmp ← rTmp * sLen;
    rTmp2 ← #21; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]

private def r1RankStep3 : Code .standard 26 :=
  open R1Reg in ram[
    rFlag ← rFlag + sOut;
    rTmp ← #9; rTmp ← base + rTmp; sLen ← *rTmp;
    sPos ← rQ * sLen]

private def r1RankStep4 : Code .standard 26 :=
  open R1Reg in ram[
    rA ← *base;
    rTmp ← sOut * rA; rTmp ← rTmp + arg1;
    rTmp2 ← #27; rTmp2 ← base + rTmp2; rTmp2 ← *rTmp2;
    rTmp ← rTmp * rTmp2; rTmp ← rTmp + rOff;
    rTmp2 ← #11; rTmp2 ← base + rTmp2; sLen ← *rTmp2;
    rTmp ← rTmp * sLen;
    rTmp2 ← #18; rTmp2 ← base + rTmp2; sPos ← *rTmp2;
    sPos ← sPos + rTmp]

private def r1RankFinish : Code .standard 26 :=
  open R1Reg in ram[out ← rFlag + sOut]

/-- Word-RAM `rank(c, i)` program for Regime 1 (`≤ 135` instructions). -/
def r1RankCode : Code .standard 26 :=
  r1RankStep1.seq <| r1CallRead.seq <|
  r1RankStep2.seq <| r1CallRead.seq <|
  r1RankStep3.seq <| r1CallRead.seq <|
  r1RankStep4.seq <| r1CallRead.seq r1RankFinish

private lemma r1RankStep1_exec {w addr c i s1 nRS wN oSR bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (_hs1 : 0 < s1) (hwN : 1 ≤ wN)
    (hpos : oSR + (c * nRS + i / s1) * wN ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (harg2 : x.regs R1Reg.arg2 = i)
    (hm3 : x.mem (addr + 3) = s1) (hm5 : x.mem (addr + 5) = nRS)
    (hm12 : x.mem (addr + 12) = wN) (hm20 : x.mem (addr + 20) = oSR) :
    ∃ y, ExecWithin w r1RankStep1 x y 19 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = i ∧
      y.regs R1Reg.sBase = addr + 28 ∧ y.regs R1Reg.sLen = wN ∧
      y.regs R1Reg.sPos = oSR + (c * nRS + i / s1) * wN ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : c * nRS + i / s1 ≤ (c * nRS + i / s1) * wN := Nat.le_mul_of_pos_right _ hwN
  have hf3 := hfit 3 (by omega); have hf5 := hfit 5 (by omega)
  have hf12 := hfit 12 (by omega); have hf20 := hfit 20 (by omega); have hf28 := hfit 28 (by omega)
  have hfa3 := hfit (addr + 3) (by omega); have hfa5 := hfit (addr + 5) (by omega)
  have hfa12 := hfit (addr + 12) (by omega); have hfa20 := hfit (addr + 20) (by omega)
  have hfa28 := hfit (addr + 28) haddr
  have hfq := hfit (i / s1) (by omega)
  have hfc := hfit (c * nRS) (le_trans (Nat.le_add_right (c * nRS) (i / s1)) (by omega))
  have hfi := hfit (c * nRS + i / s1) (by omega)
  have hfm := hfit ((c * nRS + i / s1) * wN) (by omega)
  have hfp := hfit (oSR + (c * nRS + i / s1) * wN) hpos
  refine WP.exists_execWithin ?_
  unfold r1RankStep1
  wram_exec [hbase, harg1, harg2, hm3, hm5, hm12, hm20,
    hf3, hf5, hf12, hf20, hf28, hfa3, hfa5, hfa12, hfa20, hfa28, hfq, hfc, hfi, hfm, hfp]
  wram_simp [hbase, harg1, harg2, hm3, hm5, hm12, hm20]

private lemma r1RankStep2_exec {w addr c i sr b nB wS1 oBR bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (_hb : 0 < b) (hwS1 : 1 ≤ wS1)
    (hi : i ≤ bound) (hpos : oBR + (c * nB + i / b) * wS1 ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (harg2 : x.regs R1Reg.arg2 = i) (hout : x.regs R1Reg.sOut = sr)
    (hm2 : x.mem (addr + 2) = b) (hm4 : x.mem (addr + 4) = nB)
    (hm13 : x.mem (addr + 13) = wS1) (hm21 : x.mem (addr + 21) = oBR) :
    ∃ y, ExecWithin w r1RankStep2 x y 19 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = i ∧
      y.regs R1Reg.rFlag = sr ∧ y.regs R1Reg.rQ = i / b ∧ y.regs R1Reg.rOff = i % b ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = wS1 ∧
      y.regs R1Reg.sPos = oBR + (c * nB + i / b) * wS1 ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : c * nB + i / b ≤ (c * nB + i / b) * wS1 := Nat.le_mul_of_pos_right _ hwS1
  have hf2 := hfit 2 (by omega); have hf4 := hfit 4 (by omega)
  have hf13 := hfit 13 (by omega); have hf21 := hfit 21 (by omega)
  have hfa2 := hfit (addr + 2) (by omega); have hfa4 := hfit (addr + 4) (by omega)
  have hfa13 := hfit (addr + 13) (by omega); have hfa21 := hfit (addr + 21) (by omega)
  have hfq := hfit (i / b) (by omega)
  have hfo := hfit (i % b) ((Nat.mod_le i b).trans hi)
  have hfc := hfit (c * nB) (le_trans (Nat.le_add_right (c * nB) (i / b)) (by omega))
  have hfi := hfit (c * nB + i / b) (by omega)
  have hfm := hfit ((c * nB + i / b) * wS1) (by omega)
  have hfp := hfit (oBR + (c * nB + i / b) * wS1) hpos
  refine WP.exists_execWithin ?_
  unfold r1RankStep2
  wram_exec [hbase, harg1, harg2, hout, hm2, hm4, hm13, hm21,
    hf2, hf4, hf13, hf21, hfa2, hfa4, hfa13, hfa21, hfq, hfo, hfc, hfi, hfm, hfp]
  wram_simp [hbase, harg1, harg2, hout, hm2, hm4, hm13, hm21]

private lemma r1RankStep3_exec {w addr sr br q wBlk bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound)
    (hsum : sr + br ≤ bound) (hpos : q * wBlk ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (hflag : x.regs R1Reg.rFlag = sr)
    (hout : x.regs R1Reg.sOut = br) (hQ : x.regs R1Reg.rQ = q)
    (hm9 : x.mem (addr + 9) = wBlk) :
    ∃ y, ExecWithin w r1RankStep3 x y 5 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rFlag = sr + br ∧
      y.regs R1Reg.rOff = x.regs R1Reg.rOff ∧ y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧
      y.regs R1Reg.sLen = wBlk ∧ y.regs R1Reg.sPos = q * wBlk ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have hfs := hfit (sr + br) hsum; have hf9 := hfit 9 (by omega)
  have hfa9 := hfit (addr + 9) (by omega); have hfp := hfit (q * wBlk) hpos
  refine WP.exists_execWithin ?_
  unfold r1RankStep3
  wram_exec [hbase, hflag, hout, hQ, hm9, hfs, hf9, hfa9, hfp]
  wram_simp [hbase, hflag, hout, hQ, hm9]

private lemma r1RankStep4_exec {w addr A blk c b off wB oFrR bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (haddr : addr + 28 ≤ bound) (hwB : 1 ≤ wB)
    (hpos : oFrR + ((blk * A + c) * (b + 1) + off) * wB ≤ bound)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (hOff : x.regs R1Reg.rOff = off) (hout : x.regs R1Reg.sOut = blk)
    (hm0 : x.mem (addr + 0) = A) (hm11 : x.mem (addr + 11) = wB)
    (hm18 : x.mem (addr + 18) = oFrR) (hm27 : x.mem (addr + 27) = b + 1) :
    ∃ y, ExecWithin w r1RankStep4 x y 16 ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧
      y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧ y.regs R1Reg.rFlag = x.regs R1Reg.rFlag ∧
      y.regs R1Reg.sBase = x.regs R1Reg.sBase ∧ y.regs R1Reg.sLen = wB ∧
      y.regs R1Reg.sPos = oFrR + ((blk * A + c) * (b + 1) + off) * wB ∧ y.mem = x.mem := by
  have hfit : ∀ v, v ≤ bound → Fits w v := fun _ hv ↦ lt_of_le_of_lt hv hbound
  have h1 : (blk * A + c) * (b + 1) + off ≤ ((blk * A + c) * (b + 1) + off) * wB :=
    Nat.le_mul_of_pos_right _ hwB
  have h2 : blk * A + c ≤ (blk * A + c) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hm0' : x.mem addr = A := by simpa using hm0
  have hf11 := hfit 11 (by omega); have hf18 := hfit 18 (by omega); have hf27 := hfit 27 (by omega)
  have hfa11 := hfit (addr + 11) (by omega); have hfa18 := hfit (addr + 18) (by omega)
  have hfa27 := hfit (addr + 27) (by omega)
  have hfba := hfit (blk * A) (by omega)
  have hfbac := hfit (blk * A + c) (by omega)
  have hfbacb := hfit ((blk * A + c) * (b + 1)) (by omega)
  have hfi := hfit ((blk * A + c) * (b + 1) + off) (by omega)
  have hfm := hfit (((blk * A + c) * (b + 1) + off) * wB) (by omega)
  have hfp := hfit (oFrR + ((blk * A + c) * (b + 1) + off) * wB) hpos
  refine WP.exists_execWithin ?_
  unfold r1RankStep4
  wram_exec [hbase, harg1, hOff, hout, hm0', hm11, hm18, hm27,
    hf11, hf18, hf27, hfa11, hfa18, hfa27, hfba, hfbac, hfbacb, hfi, hfm, hfp]
  wram_simp [hbase, harg1, hOff, hout, hm0', hm11, hm18, hm27]

private lemma r1RankFinish_exec {w v1 v2 bound : ℕ} {x : Data 26}
    (hbound : bound < 2 ^ w) (hsum : v1 + v2 ≤ bound)
    (hfl : x.regs R1Reg.rFlag = v1) (hout : x.regs R1Reg.sOut = v2) :
    ∃ y, ExecWithin w r1RankFinish x y 1 ∧
      y.regs R1Reg.out = v1 + v2 ∧ y.regs R1Reg.base = x.regs R1Reg.base ∧
      y.regs R1Reg.arg1 = x.regs R1Reg.arg1 ∧ y.regs R1Reg.arg2 = x.regs R1Reg.arg2 ∧
      y.mem = x.mem := by
  have hfs : Fits w (v1 + v2) := lt_of_le_of_lt hsum hbound
  refine WP.exists_execWithin ?_
  unfold r1RankFinish
  wram_exec [hfl, hout, hfs]
  wram_simp [hfl, hout]

/-- **`r1RankCode` correctness**: returns `strRank S c i` in at most `135` Word-RAM
instructions. -/
theorem r1RankCode_exec {w addr A c i : ℕ} {S : List ℕ} {x : Data 26}
    (hA : 2 ≤ A) (hS : ∀ v ∈ S, v < A) (hw : 5 ≤ w)
    (hbits_fit : Fits w (addr + (buildR1Data A S).bits.length + 64))
    (hwBlk_lt : r1BlockWidth A S.length < w) (hwB_lt : bitWidth (r1BlockSize A S.length) < w)
    (hwN_lt : bitWidth S.length < w) (hwS1_lt : bitWidth (r1RankSuperSize A S.length) < w)
    (hc : c < A) (hi : i ≤ S.length)
    (hlayout : R1At addr w A S x.mem)
    (hbase : x.regs R1Reg.base = addr) (harg1 : x.regs R1Reg.arg1 = c)
    (harg2 : x.regs R1Reg.arg2 = i) :
    ∃ y, ExecWithin w r1RankCode x y 135 ∧
      y.regs R1Reg.out = strRank S c i ∧
      y.regs R1Reg.base = addr ∧ y.regs R1Reg.arg1 = c ∧ y.regs R1Reg.arg2 = i ∧
      y.mem = x.mem := by
  set D := buildR1Data A S; set N := S.length; set b := r1BlockSize A N
  set s1 := r1RankSuperSize A N; set nB := r1NumBlocks A N; set nRS := r1NumRankSupers A N
  set bound := addr + D.bits.length + 64
  have hbound : bound < 2 ^ w := hbits_fit
  have ⟨_, _, hb_pos, _, hs1_pos, _, _, _⟩ := r1Params_pos A N
  have ⟨hm0, _, hm2, hm3, hm4, hm5, _, _, _, hm9, _, hm11, hm12, hm13, _, _, _, _, hm18, _, hm20,
    hm21, _, _, _, _, _, hm27, hbitsAt⟩ := hlayout
  obtain ⟨hread_raw, _, hread_frR, _, hread_sr, hread_br, _, _, _, _, _⟩ := r1_read_arrays hA hS
  have hqS_lt : i / s1 < nRS := by
    have : i / s1 ≤ N / s1 := Nat.div_le_div_right hi; change i / s1 < N / s1 + 1; omega
  have hqB_lt : i / b < nB := by
    have : i / b ≤ N / b := Nat.div_le_div_right hi; change i / b < N / b + 1; omega
  have hsr_lt : c * nRS + i / s1 < D.superRank.length := by
    rw [(buildR1Data_spec A S).2.2.2.2.2.2.1]; simp only [List.length_flatMap, List.length_map,
      List.length_range, List.map_const', sum_replicate_nat]
    have h1 : (c + 1) * nRS ≤ A * nRS := Nat.mul_le_mul_right nRS hc
    have h2 : (c + 1) * nRS = c * nRS + nRS := by ring
    change c * nRS + i / s1 < A * nRS; omega
  have hbr_lt : c * nB + i / b < D.blockRank.length := by
    rw [(buildR1Data_spec A S).2.2.2.2.2.2.2.1]; simp only [List.length_flatMap, List.length_map,
      List.length_range, List.map_const', sum_replicate_nat]
    have h1 : (c + 1) * nB ≤ A * nB := Nat.mul_le_mul_right nB hc
    have h2 : (c + 1) * nB = c * nB + nB := by ring
    change c * nB + i / b < A * nB; omega
  have hq_raw : i / b < D.rawBlocks.length := by
    rw [(buildR1Data_spec A S).2.2.1]; simp only [List.length_map, List.length_range]
    change i / b < nB + 1; omega
  have hblk_lt : D.rawBlocks[i / b]'hq_raw < A ^ b :=
    (r1_rawBlock_unpack (by omega) hS (by change i / b < nB + 1; omega)).1
  have hoff_le : i % b ≤ b := le_of_lt (Nat.mod_lt i (by omega))
  obtain ⟨hfrR_lt, _⟩ := r1_frRank_getElem A S hblk_lt hc hoff_le
  have hsr_r := hread_sr (c * nRS + i / s1) hsr_lt
  have hbr_r := hread_br (c * nB + i / b) hbr_lt
  have hraw_r := hread_raw (i / b) hq_raw
  have hfrR_r := hread_frR ((D.rawBlocks[i / b]'hq_raw * A + c) * (b + 1) + i % b) hfrR_lt
  have hlook := r1_rank_lookup_eq (by omega) hS hc hi
  dsimp only at hlook
  have hget_raw : D.rawBlocks.getD (i / b) 0 = D.rawBlocks[i / b]'hq_raw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_raw]; rfl
  have hget_sr : D.superRank.getD (c * nRS + i / s1) 0 = D.superRank[c * nRS + i / s1]'hsr_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsr_lt]; rfl
  have hget_br : D.blockRank.getD (c * nB + i / b) 0 = D.blockRank[c * nB + i / b]'hbr_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbr_lt]; rfl
  have hget_fr : D.frRank.getD ((D.rawBlocks[i / b]'hq_raw * A + c) * (b + 1) + i % b) 0 =
      D.frRank[(D.rawBlocks[i / b]'hq_raw * A + c) * (b + 1) + i % b]'hfrR_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfrR_lt]; rfl
  rw [hget_raw, hget_sr, hget_br, hget_fr] at hlook
  have hN_le_bits : N ≤ D.bits.length := r1_length_le_bits hA
  have hrk_le_N : strRank S c i ≤ N := (strRank_le_length S c i).trans hi
  have hsr_le : r1OffSR A S + (c * nRS + i / s1) * bitWidth N ≤ bound := by
    have h : r1OffSR A S + (c * nRS + i / s1) * bitWidth N + bitWidth N ≤ D.bits.length := hsr_r.1
    omega
  have hbr_le : r1OffBR A S + (c * nB + i / b) * bitWidth s1 ≤ bound := by
    have h : r1OffBR A S + (c * nB + i / b) * bitWidth s1 + bitWidth s1 ≤ D.bits.length := hbr_r.1
    omega
  have hraw_le : i / b * r1BlockWidth A N ≤ bound := by
    have h : i / b * r1BlockWidth A N + r1BlockWidth A N ≤ D.bits.length := hraw_r.1
    omega
  have hfrR_le : r1OffFrR A S +
      ((D.rawBlocks[i / b]'hq_raw * A + c) * (b + 1) + i % b) * bitWidth b ≤ bound := by
    have h : r1OffFrR A S +
        ((D.rawBlocks[i / b]'hq_raw * A + c) * (b + 1) + i % b) * bitWidth b + bitWidth b ≤
        D.bits.length := hfrR_r.1
    omega
  have hsum2_le : D.superRank[c * nRS + i / s1]'hsr_lt +
      D.blockRank[c * nB + i / b]'hbr_lt ≤ bound := by
    change _ ≤ addr + D.bits.length + 64; omega
  have hsum3_le : D.superRank[c * nRS + i / s1]'hsr_lt +
      D.blockRank[c * nB + i / b]'hbr_lt +
      D.frRank[(D.rawBlocks[i / b]'hq_raw * A + c) * (b + 1) + i % b]'hfrR_lt ≤ bound := by
    rw [hlook]; change _ ≤ addr + D.bits.length + 64; omega
  have hwBlk_pos : 1 ≤ r1BlockWidth A S.length := one_le_bitWidth _
  unfold r1RankCode
  rcases r1RankStep1_exec hbound (by omega) hs1_pos (one_le_bitWidth N) hsr_le
      hbase harg1 harg2 hm3 hm5 hm12 hm20 with ⟨x1, hx1, h1b, h1a1, h1a2, h1sB, h1sL, h1sP, h1m⟩
  rcases r1CallRead_exec hw hbits_fit (h1m ▸ hbitsAt) (one_le_bitWidth N) hwN_lt hsr_r.1
      h1sB h1sP h1sL with ⟨x2, hx2, h2out, h2sB, _, _, h2k, h2m⟩
  rw [hsr_r.2] at h2out
  rcases r1RankStep2_exec hbound (by omega) hb_pos (one_le_bitWidth s1) (by omega) hbr_le
      ((h2k _ (by decide)).trans h1b) ((h2k _ (by decide)).trans h1a1)
      ((h2k _ (by decide)).trans h1a2) h2out (h2m ▸ h1m ▸ hm2) (h2m ▸ h1m ▸ hm4)
      (h2m ▸ h1m ▸ hm13) (h2m ▸ h1m ▸ hm21) with
    ⟨x3, hx3, h3b, h3a1, h3a2, h3fl, h3Q, h3Off, h3sB, h3sL, h3sP, h3m⟩
  rw [h2sB] at h3sB
  rcases r1CallRead_exec hw hbits_fit (h3m ▸ h2m ▸ h1m ▸ hbitsAt) (one_le_bitWidth s1) hwS1_lt
      hbr_r.1 h3sB h3sP h3sL with ⟨x4, hx4, h4out, h4sB, _, _, h4k, h4m⟩
  rw [hbr_r.2] at h4out
  rcases r1RankStep3_exec hbound (by omega) hsum2_le hraw_le
      ((h4k _ (by decide)).trans h3b) ((h4k _ (by decide)).trans h3fl) h4out
      ((h4k _ (by decide)).trans h3Q) (h4m ▸ h3m ▸ h2m ▸ h1m ▸ hm9) with
    ⟨x5, hx5, h5b, h5a1, h5a2, h5fl, h5Off, h5sB, h5sL, h5sP, h5m⟩
  rw [(h4k _ (by decide)).trans h3a1] at h5a1
  rw [(h4k _ (by decide)).trans h3a2] at h5a2
  rw [(h4k _ (by decide)).trans h3Off] at h5Off
  rw [h4sB] at h5sB
  rcases r1CallRead_exec hw hbits_fit (h5m ▸ h4m ▸ h3m ▸ h2m ▸ h1m ▸ hbitsAt)
      hwBlk_pos hwBlk_lt hraw_r.1 h5sB h5sP h5sL with
    ⟨x6, hx6, h6out, h6sB, _, _, h6k, h6m⟩
  rw [hraw_r.2] at h6out
  rcases r1RankStep4_exec hbound (by omega) (one_le_bitWidth b) hfrR_le
      ((h6k _ (by decide)).trans h5b) ((h6k _ (by decide)).trans h5a1)
      ((h6k _ (by decide)).trans h5Off) h6out
      (h6m ▸ h5m ▸ h4m ▸ h3m ▸ h2m ▸ h1m ▸ hm0)
      (h6m ▸ h5m ▸ h4m ▸ h3m ▸ h2m ▸ h1m ▸ hm11)
      (h6m ▸ h5m ▸ h4m ▸ h3m ▸ h2m ▸ h1m ▸ hm18)
      (h6m ▸ h5m ▸ h4m ▸ h3m ▸ h2m ▸ h1m ▸ hm27) with
    ⟨x7, hx7, h7b, h7a1, h7a2, h7fl, h7sB, h7sL, h7sP, h7m⟩
  rw [(h6k _ (by decide)).trans h5a2] at h7a2
  rw [(h6k _ (by decide)).trans h5fl] at h7fl
  rw [h6sB] at h7sB
  rcases r1CallRead_exec hw hbits_fit (h7m ▸ h6m ▸ h5m ▸ h4m ▸ h3m ▸ h2m ▸ h1m ▸ hbitsAt)
      (one_le_bitWidth b) hwB_lt hfrR_r.1 h7sB h7sP h7sL with
    ⟨x8, hx8, h8out, _, _, _, h8k, h8m⟩
  rw [hfrR_r.2] at h8out
  rcases r1RankFinish_exec hbound hsum3_le ((h8k _ (by decide)).trans h7fl) h8out with
    ⟨y, hy, hyo, hyb, hya1, hya2, hym⟩
  rw [(h8k _ (by decide)).trans h7b] at hyb
  rw [(h8k _ (by decide)).trans h7a1] at hya1
  rw [(h8k _ (by decide)).trans h7a2] at hya2
  have hrun := hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq (hx6.seq (hx7.seq (hx8.seq hy)))))))
  have hm_all : y.mem = x.mem :=
    hym.trans (h8m.trans (h7m.trans (h6m.trans (h5m.trans (h4m.trans
      (h3m.trans (h2m.trans h1m)))))))
  exact ⟨y, hrun.mono (by decide), hyo.trans hlook, hyb, hya1, hya2, hm_all⟩

end

end Papers.arxiv_2311_02427
