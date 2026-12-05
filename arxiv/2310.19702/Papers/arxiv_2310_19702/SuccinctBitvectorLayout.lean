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

public import Papers.arxiv_2310_19702.SuccinctBitvectorSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contiguous Word-RAM Memory Layout for the Succinct Bitvector `𝒱`

This module defines the contiguous `w`-bit Word-RAM layout (`bvHeaderWords`, `bvTotalWords`,
`bvTotalBits`, `bvAuxBits`, `BVOffsets`, `mkBVOffsets`, `bvHeaderWord`, `bvMem`), word-size
sufficiency condition (`BVWordFits`, `bvWordFits_of_log_word`), and header/word-boundedness
certificates (`bvMem_bounded`, `bvMem_header`) for `𝒱` (`main.tex:109`).
-/

public section

namespace Papers.arxiv_2310_19702

open Cslib.WordRAM

/-! ## Contiguous Word-RAM Memory Layout (`bvTotalWords`, `bvMem`) -/

/-- Number of header words at `[base, base + 42)` storing scalar parameters and sub-array bases. -/
@[expose] def bvHeaderWords : ℕ := 42

/-- Total number of `w`-bit words occupied by all `9` arrays for one polarity of Clark `select`. -/
@[expose] def bvSelPolWords (ℓ w : ℕ) : ℕ :=
  packedWords (bvM1Max ℓ) (bvL ℓ) w +
  packedWords (bvM1Max ℓ) 1 w +
  packedWords (bvM1Max ℓ) (bvL ℓ) w +
  packedWords (bvM1Max ℓ) (bvL ℓ) w +
  packedWords (bvSp1Max ℓ) (bvL ℓ) w +
  packedWords (bvM2Max ℓ) (bvKRel ℓ) w +
  packedWords (bvM2Max ℓ) 1 w +
  packedWords (bvM2Max ℓ) (bvKPtr2 ℓ) w +
  packedWords (bvSp2Max ℓ) (bvKRel ℓ) w

/-- Total number of `w`-bit words occupied by the full Jacobson–Clark succinct bitvector `𝒱`. -/
@[expose] def bvTotalWords (ℓ w : ℕ) : ℕ :=
  bvHeaderWords +
  packedWords (bvRawLen ℓ) 1 w +
  packedWords (bvSupLen ℓ) (bvL ℓ) w +
  packedWords (bvBlkLen ℓ) (bvKBlk ℓ) w +
  packedWords (bvPopLen ℓ) (bvKPop ℓ) w +
  packedWords (bvSelTabLen ℓ) (bvKPop ℓ) w +
  bvSelPolWords ℓ w +
  bvSelPolWords ℓ w

/-- Total physical bit space `bvTotalWords ℓ w * w` of the succinct bitvector `𝒱`. -/
@[expose] def bvTotalBits (ℓ w : ℕ) : ℕ :=
  bvTotalWords ℓ w * w

/-- Explicit closed-form upper bound on the auxiliary bit overhead `bvTotalBits ℓ w - ℓ`. -/
@[expose] def bvAuxBits (ℓ w : ℕ) : ℕ :=
  bvB ℓ +
  bvSupLen ℓ * bvL ℓ +
  bvBlkLen ℓ * bvKBlk ℓ +
  bvPopLen ℓ * bvKPop ℓ +
  bvSelTabLen ℓ * bvKPop ℓ +
  2 * (bvM1Max ℓ * (3 * bvL ℓ + 1) +
       bvSp1Max ℓ * bvL ℓ +
       bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ) +
       bvSp2Max ℓ * bvKRel ℓ) +
  111 * w

/-- **Exact physical bit bound**: `bvTotalBits ℓ w ≤ ℓ + bvAuxBits ℓ w` for all `ℓ, w`. -/
theorem bvTotalBits_le (ℓ w : ℕ) : bvTotalBits ℓ w ≤ ℓ + bvAuxBits ℓ w := by
  unfold bvTotalBits bvTotalWords bvSelPolWords bvHeaderWords bvAuxBits
  rw [bvRawLen_eq_add]
  have h1 := packedWords_mul_le (ℓ + bvB ℓ) 1 w
  have h2 := packedWords_mul_le (bvSupLen ℓ) (bvL ℓ) w
  have h3 := packedWords_mul_le (bvBlkLen ℓ) (bvKBlk ℓ) w
  have h4 := packedWords_mul_le (bvPopLen ℓ) (bvKPop ℓ) w
  have h5 := packedWords_mul_le (bvSelTabLen ℓ) (bvKPop ℓ) w
  have h6 := packedWords_mul_le (bvM1Max ℓ) (bvL ℓ) w
  have h7 := packedWords_mul_le (bvM1Max ℓ) 1 w
  have h8 := packedWords_mul_le (bvSp1Max ℓ) (bvL ℓ) w
  have h9 := packedWords_mul_le (bvM2Max ℓ) (bvKRel ℓ) w
  have h10 := packedWords_mul_le (bvM2Max ℓ) 1 w
  have h11 := packedWords_mul_le (bvM2Max ℓ) (bvKPtr2 ℓ) w
  have h12 := packedWords_mul_le (bvSp2Max ℓ) (bvKRel ℓ) w
  simp only [Nat.add_mul, Nat.mul_one] at *
  linarith

/-- Contiguous sub-array offset helper for the `23` packed arrays after the `42`-word header. -/
structure BVOffsets (ℓ w base : ℕ) where
  /-- Base of raw bitvector `B_raw`. -/
  raw : ℕ
  /-- Base of superblock rank table `R_sup`. -/
  sup : ℕ
  /-- Base of block rank table `R_blk`. -/
  blk : ℕ
  /-- Base of Four-Russians popcount table `T_pop`. -/
  pop : ℕ
  /-- Base of Four-Russians select table `T_sel`. -/
  selTab : ℕ
  /-- Base of `select1` polarity block (9 contiguous arrays). -/
  sel1P1 : ℕ
  /-- `select1` `IsSp1` base. -/
  sel1IsSp1 : ℕ
  /-- `select1` `Ptr1M` base. -/
  sel1Ptr1M : ℕ
  /-- `select1` `Ptr1S` base. -/
  sel1Ptr1S : ℕ
  /-- `select1` `Sparse1` base. -/
  sel1Sp1 : ℕ
  /-- `select1` `P2Rel` base. -/
  sel1P2Rel : ℕ
  /-- `select1` `IsSp2` base. -/
  sel1IsSp2 : ℕ
  /-- `select1` `Ptr2S` base. -/
  sel1Ptr2S : ℕ
  /-- `select1` `Sparse2` base. -/
  sel1Sp2 : ℕ
  /-- Base of `select0` polarity block (9 contiguous arrays). -/
  sel0P1 : ℕ
  /-- `select0` `IsSp1` base. -/
  sel0IsSp1 : ℕ
  /-- `select0` `Ptr1M` base. -/
  sel0Ptr1M : ℕ
  /-- `select0` `Ptr1S` base. -/
  sel0Ptr1S : ℕ
  /-- `select0` `Sparse1` base. -/
  sel0Sp1 : ℕ
  /-- `select0` `P2Rel` base. -/
  sel0P2Rel : ℕ
  /-- `select0` `IsSp2` base. -/
  sel0IsSp2 : ℕ
  /-- `select0` `Ptr2S` base. -/
  sel0Ptr2S : ℕ
  /-- `select0` `Sparse2` base. -/
  sel0Sp2 : ℕ

/-- Contiguous placement of the `23` packed arrays immediately after `[base, base + 42)`. -/
@[expose] def mkBVOffsets (ℓ w base : ℕ) : BVOffsets ℓ w base :=
  let a0 := base + bvHeaderWords
  let a1 := a0 + packedWords (bvRawLen ℓ) 1 w
  let a2 := a1 + packedWords (bvSupLen ℓ) (bvL ℓ) w
  let a3 := a2 + packedWords (bvBlkLen ℓ) (bvKBlk ℓ) w
  let a4 := a3 + packedWords (bvPopLen ℓ) (bvKPop ℓ) w
  let b0 := a4 + packedWords (bvSelTabLen ℓ) (bvKPop ℓ) w
  let b1 := b0 + packedWords (bvM1Max ℓ) (bvL ℓ) w
  let b2 := b1 + packedWords (bvM1Max ℓ) 1 w
  let b3 := b2 + packedWords (bvM1Max ℓ) (bvL ℓ) w
  let b4 := b3 + packedWords (bvM1Max ℓ) (bvL ℓ) w
  let b5 := b4 + packedWords (bvSp1Max ℓ) (bvL ℓ) w
  let b6 := b5 + packedWords (bvM2Max ℓ) (bvKRel ℓ) w
  let b7 := b6 + packedWords (bvM2Max ℓ) 1 w
  let b8 := b7 + packedWords (bvM2Max ℓ) (bvKPtr2 ℓ) w
  let c0 := b8 + packedWords (bvSp2Max ℓ) (bvKRel ℓ) w
  let c1 := c0 + packedWords (bvM1Max ℓ) (bvL ℓ) w
  let c2 := c1 + packedWords (bvM1Max ℓ) 1 w
  let c3 := c2 + packedWords (bvM1Max ℓ) (bvL ℓ) w
  let c4 := c3 + packedWords (bvM1Max ℓ) (bvL ℓ) w
  let c5 := c4 + packedWords (bvSp1Max ℓ) (bvL ℓ) w
  let c6 := c5 + packedWords (bvM2Max ℓ) (bvKRel ℓ) w
  let c7 := c6 + packedWords (bvM2Max ℓ) 1 w
  let c8 := c7 + packedWords (bvM2Max ℓ) (bvKPtr2 ℓ) w
  { raw := a0, sup := a1, blk := a2, pop := a3, selTab := a4
    sel1P1 := b0, sel1IsSp1 := b1, sel1Ptr1M := b2, sel1Ptr1S := b3, sel1Sp1 := b4
    sel1P2Rel := b5, sel1IsSp2 := b6, sel1Ptr2S := b7, sel1Sp2 := b8
    sel0P1 := c0, sel0IsSp1 := c1, sel0Ptr1M := c2, sel0Ptr1S := c3, sel0Sp1 := c4
    sel0P2Rel := c5, sel0IsSp2 := c6, sel0Ptr2S := c7, sel0Sp2 := c8 }

/-- The final end address of `mkBVOffsets ℓ w base` equals `base + bvTotalWords ℓ w`. -/
theorem mkBVOffsets_end (ℓ w base : ℕ) :
    (mkBVOffsets ℓ w base).sel0Sp2 + packedWords (bvSp2Max ℓ) (bvKRel ℓ) w =
      base + bvTotalWords ℓ w := by
  unfold mkBVOffsets bvTotalWords bvSelPolWords
  dsimp only
  omega

/-- Header contents at `[base, base + 42)` (indices `0..41`).
* `0..15`: `w, b, L, s, kBlk, kPop, S1, S2, kRel, kPtr2, raw, sup, blk, pop, selTab, 0`
* `16..24`: `select1` 9 array bases (`P1, IsSp1, Ptr1M, Ptr1S, Sp1, P2Rel, IsSp2, Ptr2S, Sp2`)
* `25..33`: `select0` 9 array bases (`P1, IsSp1, Ptr1M, Ptr1S, Sp1, P2Rel, IsSp2, Ptr2S, Sp2`)
* `34..41`: `0` (reserved). -/
@[expose] def bvHeaderWord (ℓ w base : ℕ) (idx : ℕ) : ℕ :=
  let O := mkBVOffsets ℓ w base
  match idx with
  | 0 => w
  | 1 => bvB ℓ
  | 2 => bvL ℓ
  | 3 => bvS ℓ
  | 4 => bvKBlk ℓ
  | 5 => bvKPop ℓ
  | 6 => bvS1 ℓ
  | 7 => bvS2 ℓ
  | 8 => bvKRel ℓ
  | 9 => bvKPtr2 ℓ
  | 10 => O.raw
  | 11 => O.sup
  | 12 => O.blk
  | 13 => O.pop
  | 14 => O.selTab
  | 16 => O.sel1P1
  | 17 => O.sel1IsSp1
  | 18 => O.sel1Ptr1M
  | 19 => O.sel1Ptr1S
  | 20 => O.sel1Sp1
  | 21 => O.sel1P2Rel
  | 22 => O.sel1IsSp2
  | 23 => O.sel1Ptr2S
  | 24 => O.sel1Sp2
  | 25 => O.sel0P1
  | 26 => O.sel0IsSp1
  | 27 => O.sel0Ptr1M
  | 28 => O.sel0Ptr1S
  | 29 => O.sel0Sp1
  | 30 => O.sel0P2Rel
  | 31 => O.sel0IsSp2
  | 32 => O.sel0Ptr2S
  | 33 => O.sel0Sp2
  | _ => 0

/-- Complete preprocessed Word-RAM memory image for `B : Cslib.BitString ℓ` at
`[base, base + bvTotalWords ℓ w)`. -/
def bvMem {ℓ : ℕ} (B : Cslib.BitString ℓ) (w base : ℕ) : ℕ → ℕ :=
  let O := mkBVOffsets ℓ w base
  let T1 := buildSelTables B true
  let T0 := buildSelTables B false
  let fRaw : ℕ → ℕ := fun a ↦ if h : a < ℓ then (B ⟨a, h⟩).toNat else 0
  fun a ↦
    if a < base then 0
    else if a < O.raw then bvHeaderWord ℓ w base (a - base)
    else if a < O.sup then packArrayWord (bvRawLen ℓ) 1 w fRaw (a - O.raw)
    else if a < O.blk then packArrayWord (bvSupLen ℓ) (bvL ℓ) w (bvSupEntry B) (a - O.sup)
    else if a < O.pop then packArrayWord (bvBlkLen ℓ) (bvKBlk ℓ) w (bvBlkEntry B) (a - O.blk)
    else if a < O.selTab then
      packArrayWord (bvPopLen ℓ) (bvKPop ℓ) w (chunkPopcount (bvB ℓ)) (a - O.pop)
    else if a < O.sel1P1 then
      packArrayWord (bvSelTabLen ℓ) (bvKPop ℓ) w (bvSelTabEntry ℓ) (a - O.selTab)
    else if a < O.sel1IsSp1 then packArrayWord (bvM1Max ℓ) (bvL ℓ) w T1.p1 (a - O.sel1P1)
    else if a < O.sel1Ptr1M then packArrayWord (bvM1Max ℓ) 1 w T1.isSp1 (a - O.sel1IsSp1)
    else if a < O.sel1Ptr1S then packArrayWord (bvM1Max ℓ) (bvL ℓ) w T1.ptr1M (a - O.sel1Ptr1M)
    else if a < O.sel1Sp1 then packArrayWord (bvM1Max ℓ) (bvL ℓ) w T1.ptr1S (a - O.sel1Ptr1S)
    else if a < O.sel1P2Rel then packArrayWord (bvSp1Max ℓ) (bvL ℓ) w T1.sparse1 (a - O.sel1Sp1)
    else if a < O.sel1IsSp2 then packArrayWord (bvM2Max ℓ) (bvKRel ℓ) w T1.p2Rel (a - O.sel1P2Rel)
    else if a < O.sel1Ptr2S then packArrayWord (bvM2Max ℓ) 1 w T1.isSp2 (a - O.sel1IsSp2)
    else if a < O.sel1Sp2 then packArrayWord (bvM2Max ℓ) (bvKPtr2 ℓ) w T1.ptr2S (a - O.sel1Ptr2S)
    else if a < O.sel0P1 then packArrayWord (bvSp2Max ℓ) (bvKRel ℓ) w T1.sparse2 (a - O.sel1Sp2)
    else if a < O.sel0IsSp1 then packArrayWord (bvM1Max ℓ) (bvL ℓ) w T0.p1 (a - O.sel0P1)
    else if a < O.sel0Ptr1M then packArrayWord (bvM1Max ℓ) 1 w T0.isSp1 (a - O.sel0IsSp1)
    else if a < O.sel0Ptr1S then packArrayWord (bvM1Max ℓ) (bvL ℓ) w T0.ptr1M (a - O.sel0Ptr1M)
    else if a < O.sel0Sp1 then packArrayWord (bvM1Max ℓ) (bvL ℓ) w T0.ptr1S (a - O.sel0Ptr1S)
    else if a < O.sel0P2Rel then packArrayWord (bvSp1Max ℓ) (bvL ℓ) w T0.sparse1 (a - O.sel0Sp1)
    else if a < O.sel0IsSp2 then packArrayWord (bvM2Max ℓ) (bvKRel ℓ) w T0.p2Rel (a - O.sel0P2Rel)
    else if a < O.sel0Ptr2S then packArrayWord (bvM2Max ℓ) 1 w T0.isSp2 (a - O.sel0IsSp2)
    else if a < O.sel0Sp2 then packArrayWord (bvM2Max ℓ) (bvKPtr2 ℓ) w T0.ptr2S (a - O.sel0Ptr2S)
    else if a < base + bvTotalWords ℓ w then
      packArrayWord (bvSp2Max ℓ) (bvKRel ℓ) w T0.sparse2 (a - O.sel0Sp2)
    else 0

/-- Sufficient word-size hypothesis for the succinct bitvector `𝒱`:
`bvL ℓ + 2 ≤ w`, `bvS ℓ < 2 ^ w`, `bvS1 ℓ < 2 ^ w`, `bvSelTabLen ℓ < 2 ^ w`, and
`Fits w (base + bvTotalWords ℓ w)`. Note that all parameter fits follow automatically from
`w ≥ 2 * bvL ℓ + 2` or `w ≥ Nat.log 2 (max ℓ 16) + 10` (logarithmic word size). -/
structure BVWordFits (ℓ w base : ℕ) : Prop where
  /-- Word size holds `bvL ℓ + 1` bits (and hence `b, L, d, kBlk, kPop, kRel, kPtr2 ≤ w`). -/
  L_lt_w : bvL ℓ + 1 ≤ w
  /-- Superblock size `s = 2 L b` fits in a `w`-bit word. -/
  S_fits : Cslib.WordRAM.Fits w (bvS ℓ)
  /-- Level-1 sampling rate `S₁ = L²` fits in a `w`-bit word. -/
  S1_fits : Cslib.WordRAM.Fits w (bvS1 ℓ)
  /-- Level-2 sampling rate `S₂ = d²` fits in a `w`-bit word. -/
  S2_fits : Cslib.WordRAM.Fits w (bvS2 ℓ)
  /-- Four-Russians select table length `2^b * b` fits in a `w`-bit word. -/
  selTab_fits : Cslib.WordRAM.Fits w (bvSelTabLen ℓ)
  /-- Entire allocated arena `[base, base + bvTotalWords ℓ w)` fits in `w`-bit addresses. -/
  arena_fits : Cslib.WordRAM.Fits w (base + bvTotalWords ℓ w)

/-- Every word-size `w ≥ max 6 (bvL ℓ + 3)` with `Fits w (base + bvTotalWords ℓ w)` satisfies
`BVWordFits ℓ w base`. -/
theorem bvWordFits_of_log_word {ℓ w base : ℕ}
    (hw : max 6 (bvL ℓ + 3) ≤ w)
    (harena : Cslib.WordRAM.Fits w (base + bvTotalWords ℓ w)) :
    BVWordFits ℓ w base := by
  have hP := bvParams_bounds ℓ
  have hL_le : bvL ℓ + 3 ≤ w := le_trans (le_max_right _ _) hw
  have h6_le : 6 ≤ w := le_trans (le_max_left _ _) hw
  -- Helper: `L^2 < 2 ^ (L + 3)` for all `L ≥ 1`!
  have hsq : ∀ m : ℕ, m * m < 2 ^ (m + 3) := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
      rcases k with _ | _ | _ | k
      · decide
      · decide
      · decide
      · have ih' : (k + 3) * (k + 3) < 2 ^ (k + 6) := ih
        have h1 : 2 * (k + 3) + 1 ≤ (k + 3) * (k + 3) := by nlinarith
        have h2 : (k + 4) * (k + 4) = (k + 3) * (k + 3) + (2 * (k + 3) + 1) := by ring
        change (k + 4) * (k + 4) < 2 ^ (k + 7)
        rw [h2, show k + 7 = (k + 6) + 1 by omega, Nat.pow_succ]
        omega
  have hS1_fit : Cslib.WordRAM.Fits w (bvS1 ℓ) := by
    rw [bvS1_eq_mul]
    exact lt_of_lt_of_le (hsq (bvL ℓ)) (Nat.pow_le_pow_right Nat.two_pos hL_le)
  have hS_fit : Cslib.WordRAM.Fits w (bvS ℓ) := by
    rcases Nat.lt_or_ge (bvL ℓ) 4 with hlt | hge
    · have h1 := bvS_le_two_mul_sq ℓ
      have h2 : bvS ℓ < 2 ^ 6 := by nlinarith
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right Nat.two_pos h6_le)
    · exact hS1_fit.of_le (bvS_le_bvS1 hge)
  have hS2_fit : Cslib.WordRAM.Fits w (bvS2 ℓ) := hS1_fit.of_le (bvS2_le_bvS1 ℓ)
  have hSel_fit : Cslib.WordRAM.Fits w (bvSelTabLen ℓ) := by
    rw [bvSelTabLen_eq_pow_mul]
    have h1 : bvB ℓ < 2 ^ bvKPop ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : 2 ^ bvB ℓ * bvB ℓ < 2 ^ (bvB ℓ + bvKPop ℓ) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)
    have hexp : bvB ℓ + bvKPop ℓ ≤ w := by
      have h3 : bvKPop ℓ ≤ bvD ℓ := hP.2.2.2.2.2.2.2.2.2.2.2.1
      rcases Nat.lt_or_ge (bvL ℓ) 4 with hlt | hge
      · have hB_le : bvB ℓ ≤ 3 := by have := hP.2.2.2.1; omega
        have hD_le : bvD ℓ ≤ 3 := by have := hP.2.2.2.2.2.2.1; omega
        omega
      · have hB_le : bvB ℓ ≤ bvL ℓ / 2 := bvB_le_half_bvL hge
        have hD_le : bvD ℓ ≤ bvL ℓ / 2 + 2 := bvD_le_half_bvL_add_two hge
        omega
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right Nat.two_pos hexp)
  exact
    { L_lt_w := by omega
      S_fits := hS_fit
      S1_fits := hS1_fit
      S2_fits := hS2_fit
      selTab_fits := hSel_fit
      arena_fits := harena }

/-- Every cell of `bvMem B w base` holds a valid `w`-bit word under `BVWordFits ℓ w base`. -/
theorem bvMem_bounded {ℓ w base : ℕ} (B : Cslib.BitString ℓ) (hF : BVWordFits ℓ w base)
    (a : ℕ) : Cslib.WordRAM.Fits w (bvMem B w base a) := by
  have hP := bvParams_bounds ℓ
  have hL : Cslib.WordRAM.Fits w (bvL ℓ) :=
    Cslib.WordRAM.Fits.of_le (Cslib.WordRAM.fits_self w) (by have := hF.L_lt_w; omega)
  have hO_le : ∀ x, x ≤ base + bvTotalWords ℓ w → Cslib.WordRAM.Fits w x :=
    fun x hx ↦ hF.arena_fits.of_le hx
  have hEnd := mkBVOffsets_end ℓ w base
  have hhdr : ∀ i, Cslib.WordRAM.Fits w (bvHeaderWord ℓ w base i) := by
    intro i
    unfold bvHeaderWord
    dsimp only
    split
    · exact Cslib.WordRAM.fits_self w
    · exact hL.of_le hP.2.2.2.1
    · exact hL
    · exact hF.S_fits
    · exact hL.of_le hP.2.2.2.2.2.2.2.2.2.1
    · exact hL.of_le (hP.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.2.1)
    · exact hF.S1_fits
    · exact hF.S2_fits
    · exact hL.of_le hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hL.of_le hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    all_goals first
      | exact Cslib.WordRAM.fits_zero w
      | (apply hO_le; unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
  have hite : ∀ {P : Prop} [Decidable P] {x y : ℕ},
      Cslib.WordRAM.Fits w x → Cslib.WordRAM.Fits w y →
      Cslib.WordRAM.Fits w (if P then x else y) := fun {P} _ _ _ hx hy ↦ by
    by_cases h : P <;> simp [h, hx, hy]
  unfold bvMem
  repeat
    refine hite ?_ ?_
    · first | exact Cslib.WordRAM.fits_zero w | exact hhdr _ | exact packArrayWord_fits _ _ _ _ _
  exact Cslib.WordRAM.fits_zero w

/-- Reading header word `i < 42` from `bvMem B w base` returns `bvHeaderWord ℓ w base i`. -/
theorem bvMem_header {ℓ w base : ℕ} (B : Cslib.BitString ℓ) {i : ℕ} (hi : i < bvHeaderWords) :
    bvMem B w base (base + i) = bvHeaderWord ℓ w base i := by
  unfold bvMem mkBVOffsets bvHeaderWords at *
  dsimp only
  have h1 : ¬ base + i < base := by omega
  have h2 : base + i < base + 42 := by omega
  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ## Packed-Array Readback Helpers for `bvMem` -/

/-- Helper: every `bvMem` sub-array block reads back its exact `packArrayWord` cells whenever
ambient memory `M` agrees with `bvMem B w base` on `[base, base + bvTotalWords ℓ w)`. -/
theorem bvMem_agree_sub {ℓ w base lo len : ℕ} {B : Cslib.BitString ℓ} {M : ℕ → ℕ}
    (hM : ∀ a, base ≤ a → a < base + bvTotalWords ℓ w → M a = bvMem B w base a)
    (hlo : base ≤ lo) (hhi : lo + len ≤ base + bvTotalWords ℓ w) :
    ∀ j < len, M (lo + j) = bvMem B w base (lo + j) :=
  fun j hj ↦ hM (lo + j) (by omega) (by omega)

private theorem bvIte_left {P : Prop} [Decidable P] {a b c : ℕ} (h : P) (heq : a = c) :
    (if P then a else b) = c := by
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]; exact heq

private theorem bvIte_right {P : Prop} [Decidable P] {a b c : ℕ} (h : ¬ P) (heq : b = c) :
    (if P then a else b) = c := by
  rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]; exact heq

/-- `bvMem` on the raw-bitvector block returns its packed words. -/
theorem bvMem_raw {ℓ w base j : ℕ} (B : Cslib.BitString ℓ)
    (hj : j < packedWords (bvRawLen ℓ) 1 w) :
    bvMem B w base ((mkBVOffsets ℓ w base).raw + j) =
      packArrayWord (bvRawLen ℓ) 1 w (fun a ↦ if h : a < ℓ then (B ⟨a, h⟩).toNat else 0) j := by
  unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
  repeat first
    | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
    | refine bvIte_right (by omega) ?_

/-- `bvMem` on the superblock rank table returns its packed words. -/
theorem bvMem_sup {ℓ w base j : ℕ} (B : Cslib.BitString ℓ)
    (hj : j < packedWords (bvSupLen ℓ) (bvL ℓ) w) :
    bvMem B w base ((mkBVOffsets ℓ w base).sup + j) =
      packArrayWord (bvSupLen ℓ) (bvL ℓ) w (bvSupEntry B) j := by
  unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
  repeat first
    | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
    | refine bvIte_right (by omega) ?_

/-- `bvMem` on the block rank table returns its packed words. -/
theorem bvMem_blk {ℓ w base j : ℕ} (B : Cslib.BitString ℓ)
    (hj : j < packedWords (bvBlkLen ℓ) (bvKBlk ℓ) w) :
    bvMem B w base ((mkBVOffsets ℓ w base).blk + j) =
      packArrayWord (bvBlkLen ℓ) (bvKBlk ℓ) w (bvBlkEntry B) j := by
  unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
  repeat first
    | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
    | refine bvIte_right (by omega) ?_

/-- `bvMem` on the Four-Russians popcount table returns its packed words. -/
theorem bvMem_pop {ℓ w base j : ℕ} (B : Cslib.BitString ℓ)
    (hj : j < packedWords (bvPopLen ℓ) (bvKPop ℓ) w) :
    bvMem B w base ((mkBVOffsets ℓ w base).pop + j) =
      packArrayWord (bvPopLen ℓ) (bvKPop ℓ) w (chunkPopcount (bvB ℓ)) j := by
  unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
  repeat first
    | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
    | refine bvIte_right (by omega) ?_

/-- `bvMem` on the Four-Russians select table returns its packed words. -/
theorem bvMem_selTab {ℓ w base j : ℕ} (B : Cslib.BitString ℓ)
    (hj : j < packedWords (bvSelTabLen ℓ) (bvKPop ℓ) w) :
    bvMem B w base ((mkBVOffsets ℓ w base).selTab + j) =
      packArrayWord (bvSelTabLen ℓ) (bvKPop ℓ) w (bvSelTabEntry ℓ) j := by
  unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
  repeat first
    | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
    | refine bvIte_right (by omega) ?_

/-- Uniform polarity-indexed access to the 9 Clark `select` sub-array bases and readback laws. -/
theorem bvMem_pol_readPacked {ℓ w base : ℕ} (B : Cslib.BitString ℓ) (pol : Bool)
    {M : ℕ → ℕ}
    (hw : 0 < w) (hF : BVWordFits ℓ w base)
    (hM : ∀ a, base ≤ a → a < base + bvTotalWords ℓ w → M a = bvMem B w base a) :
    let po := if pol then 16 else 25
    let T := buildSelTables B pol
    (∀ idx < bvM1Max ℓ,
      readPacked (M (base + po)) (bvL ℓ) w M idx = T.p1 idx ∧
      Fits w (M (base + po) + packedWords (bvM1Max ℓ) (bvL ℓ) w)) ∧
    (∀ idx < bvM1Max ℓ,
      readPacked (M (base + (po + 1))) 1 w M idx = T.isSp1 idx ∧
      Fits w (M (base + (po + 1)) + packedWords (bvM1Max ℓ) 1 w)) ∧
    (∀ idx < bvM1Max ℓ,
      readPacked (M (base + (po + 2))) (bvL ℓ) w M idx = T.ptr1M idx ∧
      Fits w (M (base + (po + 2)) + packedWords (bvM1Max ℓ) (bvL ℓ) w)) ∧
    (∀ idx < bvM1Max ℓ,
      readPacked (M (base + (po + 3))) (bvL ℓ) w M idx = T.ptr1S idx ∧
      Fits w (M (base + (po + 3)) + packedWords (bvM1Max ℓ) (bvL ℓ) w)) ∧
    (∀ idx < bvSp1Max ℓ,
      readPacked (M (base + (po + 4))) (bvL ℓ) w M idx = T.sparse1 idx ∧
      Fits w (M (base + (po + 4)) + packedWords (bvSp1Max ℓ) (bvL ℓ) w)) ∧
    (∀ idx < bvM2Max ℓ,
      readPacked (M (base + (po + 5))) (bvKRel ℓ) w M idx = T.p2Rel idx ∧
      Fits w (M (base + (po + 5)) + packedWords (bvM2Max ℓ) (bvKRel ℓ) w)) ∧
    (∀ idx < bvM2Max ℓ,
      readPacked (M (base + (po + 6))) 1 w M idx = T.isSp2 idx ∧
      Fits w (M (base + (po + 6)) + packedWords (bvM2Max ℓ) 1 w)) ∧
    (∀ idx < bvM2Max ℓ,
      readPacked (M (base + (po + 7))) (bvKPtr2 ℓ) w M idx = T.ptr2S idx ∧
      Fits w (M (base + (po + 7)) + packedWords (bvM2Max ℓ) (bvKPtr2 ℓ) w)) ∧
    (∀ idx < bvSp2Max ℓ,
      readPacked (M (base + (po + 8))) (bvKRel ℓ) w M idx = T.sparse2 idx ∧
      Fits w (M (base + (po + 8)) + packedWords (bvSp2Max ℓ) (bvKRel ℓ) w)) := by
  have hP := bvParams_bounds ℓ
  have hLw : bvL ℓ ≤ w := by have := hF.L_lt_w; omega
  have hKRw : bvKRel ℓ ≤ w := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hLw
  have hKP2w : bvKPtr2 ℓ ≤ w := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hLw
  have hhdr : ∀ k < 42, M (base + k) = bvHeaderWord ℓ w base k := fun k hk ↦ by
    rw [hM (base + k) (by omega) (by unfold bvTotalWords bvHeaderWords; omega),
      bvMem_header B (by unfold bvHeaderWords; exact hk)]
  have solveSlot : ∀ {N k : ℕ} {f : ℕ → ℕ} (slot arrBase : ℕ), slot < 42 → k ≤ w →
      bvHeaderWord ℓ w base slot = arrBase →
      (∀ i < N, f i < 2 ^ k) →
      (arrBase + packedWords N k w ≤ base + bvTotalWords ℓ w) →
      (base ≤ arrBase) →
      (∀ j < packedWords N k w,
        bvMem B w base (arrBase + j) = packArrayWord N k w f j) →
      ∀ idx < N,
        readPacked (M (base + slot)) k w M idx = f idx ∧
        Fits w (M (base + slot) + packedWords N k w) := by
    intro N k f slot arrBase hslot hkw hbase_eq hf hhi hlo hmem idx hidx
    rw [hhdr slot hslot, hbase_eq]
    exact ⟨readPacked_of_packArray hw hkw hidx hf fun j hj ↦ by
        rw [hM _ (by omega) (by omega), hmem j hj],
      hF.arena_fits.of_le hhi⟩
  cases pol with
  | true =>
    dsimp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact solveSlot 16 (mkBVOffsets ℓ w base).sel1P1 (by omega) hLw rfl
        (buildSelTables B true).p1_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 17 (mkBVOffsets ℓ w base).sel1IsSp1 (by omega) hw rfl
        (buildSelTables B true).isSp1_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 18 (mkBVOffsets ℓ w base).sel1Ptr1M (by omega) hLw rfl
        (buildSelTables B true).ptr1M_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 19 (mkBVOffsets ℓ w base).sel1Ptr1S (by omega) hLw rfl
        (buildSelTables B true).ptr1S_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 20 (mkBVOffsets ℓ w base).sel1Sp1 (by omega) hLw rfl
        (buildSelTables B true).sparse1_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 21 (mkBVOffsets ℓ w base).sel1P2Rel (by omega) hKRw rfl
        (buildSelTables B true).p2Rel_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 22 (mkBVOffsets ℓ w base).sel1IsSp2 (by omega) hw rfl
        (buildSelTables B true).isSp2_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 23 (mkBVOffsets ℓ w base).sel1Ptr2S (by omega) hKP2w rfl
        (buildSelTables B true).ptr2S_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 24 (mkBVOffsets ℓ w base).sel1Sp2 (by omega) hKRw rfl
        (buildSelTables B true).sparse2_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
  | false =>
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact solveSlot 25 (mkBVOffsets ℓ w base).sel0P1 (by omega) hLw rfl
        (buildSelTables B false).p1_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 26 (mkBVOffsets ℓ w base).sel0IsSp1 (by omega) hw rfl
        (buildSelTables B false).isSp1_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 27 (mkBVOffsets ℓ w base).sel0Ptr1M (by omega) hLw rfl
        (buildSelTables B false).ptr1M_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 28 (mkBVOffsets ℓ w base).sel0Ptr1S (by omega) hLw rfl
        (buildSelTables B false).ptr1S_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 29 (mkBVOffsets ℓ w base).sel0Sp1 (by omega) hLw rfl
        (buildSelTables B false).sparse1_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 30 (mkBVOffsets ℓ w base).sel0P2Rel (by omega) hKRw rfl
        (buildSelTables B false).p2Rel_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 31 (mkBVOffsets ℓ w base).sel0IsSp2 (by omega) hw rfl
        (buildSelTables B false).isSp2_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 32 (mkBVOffsets ℓ w base).sel0Ptr2S (by omega) hKP2w rfl
        (buildSelTables B false).ptr2S_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)
    · exact solveSlot 33 (mkBVOffsets ℓ w base).sel0Sp2 (by omega) hKRw rfl
        (buildSelTables B false).sparse2_lt
        (by unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega)
        (by unfold mkBVOffsets; dsimp only; omega)
        (fun j hj ↦ by
          unfold bvMem mkBVOffsets bvTotalWords bvSelPolWords bvHeaderWords; dsimp only
          repeat first
            | exact bvIte_left (by omega) (by rw [Nat.add_sub_cancel_left])
            | refine bvIte_right (by omega) ?_)

/-- Header slots `0..41` lie strictly inside `[base, base + bvTotalWords ℓ w)`. -/
theorem bvHeader_lt_totalWords {ℓ w k : ℕ} (hk : k < 42) :
    k < bvTotalWords ℓ w := by
  unfold bvTotalWords bvHeaderWords; omega

/-- Header readback lemma keyed directly on `k < 42`. -/
theorem bvMem_header_of_lt42 {ℓ w base k : ℕ} (B : Cslib.BitString ℓ) (hk : k < 42) :
    bvMem B w base (base + k) = bvHeaderWord ℓ w base k :=
  bvMem_header B (by unfold bvHeaderWords; exact hk)

/-- Contiguous arena bounds for the raw bitvector region `(mkBVOffsets ℓ w base).raw`. -/
theorem mkBVOffsets_raw_bounds (ℓ w base : ℕ) :
    base ≤ (mkBVOffsets ℓ w base).raw ∧
    (mkBVOffsets ℓ w base).raw + packedWords (ℓ + bvB ℓ) 1 w ≤ base + bvTotalWords ℓ w := by
  unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; rw [bvRawLen_eq_add]; omega

/-- Contiguous arena bounds for the superblock rank table `(mkBVOffsets ℓ w base).sup`. -/
theorem mkBVOffsets_sup_bounds (ℓ w base : ℕ) :
    base ≤ (mkBVOffsets ℓ w base).sup ∧
    (mkBVOffsets ℓ w base).sup + packedWords (bvSupLen ℓ) (bvL ℓ) w ≤ base + bvTotalWords ℓ w := by
  unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega

/-- Contiguous arena bounds for the small-block rank table `(mkBVOffsets ℓ w base).blk`. -/
theorem mkBVOffsets_blk_bounds (ℓ w base : ℕ) :
    base ≤ (mkBVOffsets ℓ w base).blk ∧
    (mkBVOffsets ℓ w base).blk + packedWords (bvBlkLen ℓ) (bvKBlk ℓ) w ≤
      base + bvTotalWords ℓ w := by
  unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega

/-- Contiguous arena bounds for the popcount table `(mkBVOffsets ℓ w base).pop`. -/
theorem mkBVOffsets_pop_bounds (ℓ w base : ℕ) :
    base ≤ (mkBVOffsets ℓ w base).pop ∧
    (mkBVOffsets ℓ w base).pop + packedWords (bvPopLen ℓ) (bvKPop ℓ) w ≤
      base + bvTotalWords ℓ w := by
  unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega

/-- Contiguous arena bounds for the Four-Russians select table `(mkBVOffsets ℓ w base).selTab`. -/
theorem mkBVOffsets_selTab_bounds (ℓ w base : ℕ) :
    base ≤ (mkBVOffsets ℓ w base).selTab ∧
    (mkBVOffsets ℓ w base).selTab + packedWords (bvSelTabLen ℓ) (bvKPop ℓ) w ≤
      base + bvTotalWords ℓ w := by
  unfold mkBVOffsets bvTotalWords bvSelPolWords; dsimp only; omega

/-- `bvTotalBits ℓ w` equals `bvTotalWords ℓ w * w`. -/
theorem bvTotalBits_eq_mul (ℓ w : ℕ) : bvTotalBits ℓ w = bvTotalWords ℓ w * w := rfl

/-- Decomposition of `bvAuxBits ℓ w` into its rank, Four-Russians, select, and header terms. -/
theorem bvAuxBits_eq_sum (ℓ w : ℕ) :
    bvAuxBits ℓ w =
      bvB ℓ + bvSupLen ℓ * bvL ℓ + bvBlkLen ℓ * bvKBlk ℓ + bvPopLen ℓ * bvKPop ℓ +
      bvSelTabLen ℓ * bvKPop ℓ +
      2 * (bvM1Max ℓ * (3 * bvL ℓ + 1) + bvSp1Max ℓ * bvL ℓ +
           bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ) + bvSp2Max ℓ * bvKRel ℓ) +
      111 * w := rfl

end Papers.arxiv_2310_19702
