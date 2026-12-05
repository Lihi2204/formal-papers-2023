module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import Papers.arxiv_2304_05270.LCSBRKernels
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 4 Word-RAM Monotone-Minima Engine (`O(B log B)` per Row)

Implements the contiguous block-workspace layout, shifted delta scan (`brDeltaScanCode`), and
doubling-stride level-order monotone minima engine (`brMonotoneMinCode`) used by `LCSBRBlock` and
`LCSBR` for Theorem 5 (`thm:lcs_b`, `main.tex:516-529`) of Adamson, Kosche, Koß, Manea, and Siemer
(`arXiv:2304.05270`).

## Main definitions

* `brVRevBase` .. `brTop1Base`, `brBlockWorkSize`: disjoint scratch layout for a `2B × 2B` block
  pair (`2 * B^2 + 16 * B + 24` words).
* `BrBlockHdr`, `BrBlockPosInv`: header and inverse-seaweed memory invariants at `brWork`.
* `brDeltaScanCode`: `O(hi - lo + 1)` branch-free shifted-delta minimizer scan.
* `brMonotoneMinCode`: `O(B * (log B + 1))` doubling-stride level-order monotone minima engine.

## Main results

* `exec_brDeltaScan`: exact `leftmostMin (blockF ...) lo hi` certificate.
* `exec_brMonotoneMin`: exact `O(B * (log B + 1))` certificate computing all optimal splits
  `optK[0..Q]` in a single row `p`.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Disjoint Block-Workspace Layout (`2 * B^2 + 16 * B + 24` Words) -/

/-- Base address of `vTop.reverse` (size `B`). -/
@[expose] public def brVRevBase (hdrBase : ℕ) : ℕ := hdrBase + 20
/-- Base address of `wBlk.reverse` (size `≤ 2 * B`). -/
@[expose] public def brWRevBase (hdrBase B : ℕ) : ℕ := hdrBase + 20 + B
/-- Base address of current `vBot` seaweed row `top2` (size `≤ 2 * B`). -/
@[expose] public def brTop2Base (hdrBase B : ℕ) : ℕ := hdrBase + 20 + 3 * B
/-- Base address of inverse table `pos1` (size `B + K ≤ 3 * B`). -/
@[expose] public def brPos1Base (hdrBase B : ℕ) : ℕ := hdrBase + 20 + 5 * B
/-- Base address of inverse table `pos2` (size `P + K ≤ 3 * B`). -/
@[expose] public def brPos2Base (hdrBase B : ℕ) : ℕ := hdrBase + 20 + 8 * B
/-- Base address of optimal split table `optK[0..Q]` (size `Q + 1 ≤ B + 1`). -/
@[expose] public def brOptBase (hdrBase B : ℕ) : ℕ := hdrBase + 20 + 11 * B
/-- Base address of `pow2[0..Nat.log 2 B]` (size `≤ B + 1`). -/
@[expose] public def brPowBase (hdrBase B : ℕ) : ℕ := hdrBase + 21 + 12 * B
/-- Base address of full `(B + 1) × K` table `top1` (size `≤ (B + 1) * (2 * B)`). -/
@[expose] public def brTop1Base (hdrBase B : ℕ) : ℕ := hdrBase + 22 + 13 * B
/-- Total scratch workspace size covering header and all block arrays. -/
@[expose] public def brBlockWorkSize (B : ℕ) : ℕ := 2 * B * B + 16 * B + 24
/-- Formula for `brVRevBase`. -/
public theorem brVRevBase_eq (h : ℕ) : brVRevBase h = h + 20 := rfl
/-- Formula for `brWRevBase`. -/
public theorem brWRevBase_eq (h B : ℕ) : brWRevBase h B = h + 20 + B := rfl
/-- Formula for `brTop2Base`. -/
public theorem brTop2Base_eq (h B : ℕ) : brTop2Base h B = h + 20 + 3 * B := rfl
/-- Formula for `brPos1Base`. -/
public theorem brPos1Base_eq (h B : ℕ) : brPos1Base h B = h + 20 + 5 * B := rfl
/-- Formula for `brPos2Base`. -/
public theorem brPos2Base_eq (h B : ℕ) : brPos2Base h B = h + 20 + 8 * B := rfl
/-- Formula for `brOptBase`. -/
public theorem brOptBase_eq (h B : ℕ) : brOptBase h B = h + 20 + 11 * B := rfl
/-- Formula for `brPowBase`. -/
public theorem brPowBase_eq (h B : ℕ) : brPowBase h B = h + 21 + 12 * B := rfl
/-- Formula for `brTop1Base`. -/
public theorem brTop1Base_eq (h B : ℕ) : brTop1Base h B = h + 22 + 13 * B := rfl
/-- Formula for `brBlockWorkSize`. -/
public theorem brBlockWorkSize_eq (B : ℕ) : brBlockWorkSize B = 2 * B * B + 16 * B + 24 := rfl

/-- Read-only block header invariant at `hdrBase` (slots `0..13` and `19`). -/
public structure BrBlockHdr (hdrBase vBotBase wBlkBase : ℕ)
    (vTop vBot wBlk : List ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Slot `0`: `B = vTop.length`. -/
  h0 : mem hdrBase = vTop.length
  /-- Slot `1`: `P = vBot.length`. -/
  h1 : mem (hdrBase + 1) = vBot.length
  /-- Slot `2`: `K = wBlk.length`. -/
  h2 : mem (hdrBase + 2) = wBlk.length
  /-- Slot `3`: `Q = wBlk.length - vTop.length`. -/
  h3 : mem (hdrBase + 3) = wBlk.length - vTop.length
  /-- Slot `4`: `brVRevBase`. -/
  h4 : mem (hdrBase + 4) = brVRevBase hdrBase
  /-- Slot `5`: `brWRevBase`. -/
  h5 : mem (hdrBase + 5) = brWRevBase hdrBase vTop.length
  /-- Slot `6`: `brTop1Base`. -/
  h6 : mem (hdrBase + 6) = brTop1Base hdrBase vTop.length
  /-- Slot `7`: `brTop2Base`. -/
  h7 : mem (hdrBase + 7) = brTop2Base hdrBase vTop.length
  /-- Slot `8`: `brPos1Base`. -/
  h8 : mem (hdrBase + 8) = brPos1Base hdrBase vTop.length
  /-- Slot `9`: `brPos2Base`. -/
  h9 : mem (hdrBase + 9) = brPos2Base hdrBase vTop.length
  /-- Slot `10`: `brOptBase`. -/
  h10 : mem (hdrBase + 10) = brOptBase hdrBase vTop.length
  /-- Slot `11`: `brPowBase`. -/
  h11 : mem (hdrBase + 11) = brPowBase hdrBase vTop.length
  /-- Slot `12`: `vBotBase`. -/
  h12 : mem (hdrBase + 12) = vBotBase
  /-- Slot `13`: `wBlkBase`. -/
  h13 : mem (hdrBase + 13) = wBlkBase
  /-- Slot `19`: `Nat.log 2 (wBlk.length - vTop.length)`. -/
  h19 : mem (hdrBase + 19) = Nat.log 2 (wBlk.length - vTop.length)

/-- Preservation of `BrBlockHdr` when slots `0..13` and `19` are untouched. -/
public theorem BrBlockHdr.of_keep {hdrBase vBotBase wBlkBase : ℕ}
    {vTop vBot wBlk : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk m₁)
    (hkeep : ∀ a, (hdrBase ≤ a ∧ a < hdrBase + 14) ∨ a = hdrBase + 19 → m₂ a = m₁ a) :
    BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk m₂ where
  h0 := (hkeep _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.h0
  h1 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h1
  h2 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h2
  h3 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h3
  h4 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h4
  h5 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h5
  h6 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h6
  h7 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h7
  h8 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h8
  h9 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h9
  h10 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h10
  h11 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h11
  h12 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h12
  h13 := (hkeep _ (Or.inl ⟨by omega, by omega⟩)).trans h.h13
  h19 := (hkeep _ (Or.inr rfl)).trans h.h19

/-- Inverse-position table invariant at row `p` for `pos1` and `pos2`. -/
public structure BrBlockPosInv (hdrBase : ℕ) (vTop vBot wBlk : List ℕ) (p : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- `pos1[x] = invPosOf (seaweedTop vTop.reverse wBlk.reverse (B - p)) K x`. -/
  hpos1 : ∀ x < vTop.length + wBlk.length,
    mem (brPos1Base hdrBase vTop.length + x) =
      invPosOf (seaweedTop vTop.reverse wBlk.reverse (vTop.length - p)) wBlk.length x
  /-- `pos2[x] = invPosOf (seaweedTop vBot wBlk p) K x`. -/
  hpos2 : ∀ x < vBot.length + wBlk.length,
    mem (brPos2Base hdrBase vTop.length + x) = invPosOf (seaweedTop vBot wBlk p) wBlk.length x

/-! ## Elementary Bounds on Shifted `blockF` -/

/-- Updating a scratch register (`a < 18`) preserves every caller register (`r ≥ 18`). -/
private theorem set_regs_hi {d : Data 30} {a r : Fin 30} {v : ℕ}
    (hr : 18 ≤ r.1) (ha : a.1 < 18) : (d.set a v).regs r = d.regs r :=
  Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _

/-- Memory writes preserve all register values. -/
private theorem write_regs_eq (d : Data 30) (a v : ℕ) : (d.write a v).regs = d.regs := rfl

/-- `blockF vTop vBot wBlk p q k ≤ B` on the valid split domain. -/
public theorem blockF_le_B {vTop vBot wBlk : List ℕ} {p q k : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hqk : q ≤ k) (hkB : k ≤ q + vTop.length) (hqK : q + vTop.length ≤ wBlk.length) :
    blockF vTop vBot wBlk p q k ≤ vTop.length := by
  have := lcsLength_split_add_blockF hpB hpBot hqk hkB hqK
  omega

/-- Shifted objective `B + blockF k - blockF lo` never underflows and stays `≥ B - (k - lo)`. -/
private theorem blockF_shift_ge {vTop vBot wBlk : List ℕ} {p q lo k : ℕ}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hlo : q ≤ lo) (hlok : lo ≤ k) (hkB : k ≤ q + vTop.length)
    (hqK : q + vTop.length ≤ wBlk.length) :
    vTop.length + blockF vTop vBot wBlk p q k ≥
      blockF vTop vBot wBlk p q lo + (vTop.length - (k - lo)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlok
  induction d with
  | zero => simp; omega
  | succ d ih =>
    have hih := ih (Nat.le_add_right lo d) (by omega)
    have hstep := blockF_step_k (vTop := vTop) (vBot := vBot) (wBlk := wBlk)
      (p := p) (q := q) (k := lo + d) hpB hpBot (by omega) hqK
    have hb2 : (if invPosOf (seaweedTop vBot wBlk p) wBlk.length (vBot.length + (lo + d)) <
        q + vTop.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
    change vTop.length + blockF vTop vBot wBlk p q (lo + d + 1) ≥
      blockF vTop vBot wBlk p q lo + (vTop.length - (lo + d + 1 - lo))
    omega

/-- Local recursive step equation for `leftmostMin` when `lo ≤ hi`. -/
private theorem leftmostMin_succ_local (f : ℕ → ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    leftmostMin f lo (hi + 1) =
      if f (hi + 1) < f (leftmostMin f lo hi) then hi + 1 else leftmostMin f lo hi :=
  leftmostMin_succ f h

/-! ## Subroutine 1: `brDeltaScanCode` (`O(hi - lo + 1)`) -/

/-- One step `k → k + 1` of the shifted-delta minimizer scan inside `brDeltaScanCode`. -/
private def brDeltaScanStepCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← brT1 + brOne;
      brT5 ← brWork + brTwo; brT5 ← *brT5; brT5 ← brT5 - brT4;
      brT6 ← *brWork; brT5 ← brT6 + brT5; brT5 ← brA + brT5; brT5 ← *brT5 ])
    (.seq (.branch (.lt brT5 brT2) (ram[ brF ← brF + brOne ]) (ram[ brT6 ← brZero ]))
      (.seq (ram[
          brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brT1;
          brT5 ← brB + brT5; brT5 ← *brT5 ])
        (.seq (.branch (.lt brT5 brT3) (ram[ brF ← brF - brOne ]) (ram[ brT6 ← brZero ]))
          (.seq (ram[ brT1 ← brT4 ])
            (.branch (.lt brF brT0)
              (ram[ brT0 ← brF; brG ← brT1 ])
              (ram[ brT6 ← brZero ]))))))

/-- Scans `k ∈ [lo, hi]` (`brC = q`, `brD = lo`, `brE = hi`, `brWork = hdrBase`) using only
`pos1`, `pos2`, and header slots `0..2, 8, 9`, placing `leftmostMin (blockF ... p q) lo hi` in
`brG`. Preserves ALL memory, `BrConstEnv`, and all caller registers `18..29`. -/
public def brDeltaScanCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← #8; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #9; brT4 ← brWork + brT4; brB ← *brT4;
      brF ← *brWork; brG ← brD; brT0 ← brF; brT1 ← brD;
      brT4 ← brWork + brTwo; brT2 ← *brT4; brT2 ← brT2 - brC;
      brT3 ← brC + brF ])
    (.loop (.lt brT1 brE) brDeltaScanStepCode)

/-- Exact `O(hi - lo + 1)` execution certificate for `brDeltaScanCode`. -/
public theorem exec_brDeltaScan {hdrBase vBotBase wBlkBase p q lo hi width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hKB : wBlk.length ≤ 2 * vTop.length)
    (hqK : q + vTop.length ≤ wBlk.length)
    (hqlo : q ≤ lo) (hlohi : lo ≤ hi) (hhiB : hi ≤ q + vTop.length)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase)
    (hQ : x.regs brC = q) (hLo : x.regs brD = lo) (hHi : x.regs brE = hi)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hPos : BrBlockPosInv hdrBase vTop vBot wBlk p x.mem)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    ∃ y, ExecWithin width brDeltaScanCode x y (32 * (hi - lo) + 18) ∧
      y.regs brG = leftmostMin (blockF vTop vBot wBlk p q) lo hi ∧
      y.mem = x.mem ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set B := vTop.length
  set P := vBot.length
  set K := wBlk.length
  set f := blockF vTop vBot wBlk p q
  set g : ℕ → ℕ := fun k ↦ B + f k - f lo
  have hF8 : Fits width 8 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF9 : Fits width 9 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh8 : Fits width (hdrBase + 8) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh9 : Fits width (hdrBase + 9) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFp1 : Fits width (brPos1Base hdrBase B) :=
    hFit.of_le (by unfold brPos1Base brBlockWorkSize; omega)
  have hFp2 : Fits width (brPos2Base hdrBase B) :=
    hFit.of_le (by unfold brPos2Base brBlockWorkSize; omega)
  have hFB : Fits width B := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh2 : Fits width (hdrBase + 2) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFK : Fits width K := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFKq : Fits width (K - q) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFqB : Fits width (q + B) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hpre_ex : ∃ s0, ExecWithin (B := .standard) width (ram[
      brT4 ← #8; brT4 ← brWork + brT4; brA ← *brT4;
      brT4 ← #9; brT4 ← brWork + brT4; brB ← *brT4;
      brF ← *brWork; brG ← brD; brT0 ← brF; brT1 ← brD;
      brT4 ← brWork + brTwo; brT2 ← *brT4; brT2 ← brT2 - brC;
      brT3 ← brC + brF ]) x s0 14 ∧
      s0.mem = x.mem ∧ BrConstEnv s0 ∧
      s0.regs brA = brPos1Base hdrBase B ∧ s0.regs brB = brPos2Base hdrBase B ∧
      s0.regs brE = hi ∧ s0.regs brF = B ∧ s0.regs brG = lo ∧
      s0.regs brT0 = B ∧ s0.regs brT1 = lo ∧ s0.regs brT2 = K - q ∧ s0.regs brT3 = q + B ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s0.regs r = x.regs r) := by
    let s0 : Data 30 := ((((((((((((((x.set brT4 8).set brT4 (hdrBase + 8)).set brA
      (brPos1Base hdrBase B)).set brT4 9).set brT4 (hdrBase + 9)).set brB
      (brPos2Base hdrBase B)).set brF B).set brG lo).set brT0 B).set brT1 lo).set brT4
      (hdrBase + 2)).set brT2 K).set brT2 (K - q)).set brT3 (q + B))
    have hst : ExecWithin (B := .standard) width (ram[
        brT4 ← #8; brT4 ← brWork + brT4; brA ← *brT4;
        brT4 ← #9; brT4 ← brWork + brT4; brB ← *brT4;
        brF ← *brWork; brG ← brD; brT0 ← brF; brT1 ← brD;
        brT4 ← brWork + brTwo; brT2 ← *brT4; brT2 ← brT2 - brC;
        brT3 ← brC + brF ]) x s0 14 := by
      wram_exec [hW, hHdr.h8, hHdr.h9, hHdr.h0, hLo, hC.htwo, hHdr.h2, hQ]
    refine ⟨s0, hst, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, rfl, rfl, hHi, rfl, rfl, rfl, rfl, rfl, rfl,
      fun r hr ↦ ?_⟩
    have hA : r ≠ brA := Fin.ne_of_val_ne (by change r.1 ≠ 3; omega)
    have hB : r ≠ brB := Fin.ne_of_val_ne (by change r.1 ≠ 4; omega)
    have hF : r ≠ brF := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
    have hG : r ≠ brG := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
    have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
    have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
    have h2 : r ≠ brT2 := Fin.ne_of_val_ne (by change r.1 ≠ 12; omega)
    have h3 : r ≠ brT3 := Fin.ne_of_val_ne (by change r.1 ≠ 13; omega)
    have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
    simp [s0, Data.set, hA, hB, hF, hG, h0, h1, h2, h3, h4]
  obtain ⟨s0, hs0, hs0mem, hs0C, hs0A, hs0B, hs0E, hs0F, hs0G, hs0T0, hs0T1, hs0T2, hs0T3,
    hs0Keep⟩ := hpre_ex
  let Inv (s : Data 30) : Prop :=
    ∃ k, lo ≤ k ∧ k ≤ hi ∧
      s.regs brT1 = k ∧ s.regs brF = g k ∧
      s.regs brG = leftmostMin g lo k ∧ s.regs brT0 = g (leftmostMin g lo k) ∧
      s.mem = x.mem ∧ BrConstEnv s ∧
      s.regs brA = brPos1Base hdrBase B ∧ s.regs brB = brPos2Base hdrBase B ∧
      s.regs brE = hi ∧ s.regs brT2 = K - q ∧ s.regs brT3 = q + B ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s.regs r = x.regs r)
  let Φ (s : Data 30) : ℕ := (hi - s.regs brT1) * 32
  have hglo : g lo = B := by dsimp only [g]; omega
  have hI0 : Inv s0 := ⟨lo, le_rfl, hlohi, hs0T1, by rw [hs0F, hglo],
    by rw [hs0G, leftmostMin_self],
    by rw [hs0T0, leftmostMin_self, hglo],
    hs0mem, hs0C, hs0A, hs0B, hs0E, hs0T2, hs0T3, hs0Keep⟩
  obtain ⟨y, hy, ⟨kEnd, _, hkEndLe, hy1, _, hyG, _, hymem, hyC, _, _, hyE, _, _, hyKeep⟩, hstop⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT1 brE) (body := brDeltaScanStepCode)
      Inv Φ
      (fun s ⟨k, hlok, hkhi, hs1, hsF, hsG, hsT0, hsmem, hsC, hsA, hsB, hsE, hsT2, hsT3,
          hsKeep⟩ hc ↦ by
        have hk : k < hi := by rw [Cond.holds_lt, hs1, hsE] at hc; exact hc
        have hgk_ge := blockF_shift_ge hpB hpBot hqlo hlok (by omega : k ≤ q + B) hqK
        have hgk1_ge := blockF_shift_ge hpB hpBot hqlo (by omega : lo ≤ k + 1) (by omega) hqK
        have hfk_le : f k ≤ B := blockF_le_B hpB hpBot (by omega) (by omega) hqK
        have hfk1_le : f (k + 1) ≤ B := blockF_le_B hpB hpBot (by omega) (by omega) hqK
        have hgk_le : g k ≤ 2 * B := by dsimp only [g]; omega
        have hstep_f := blockF_step_k (vTop := vTop) (vBot := vBot) (wBlk := wBlk)
          (p := p) (q := q) (k := k) hpB hpBot (by omega) hqK
        set p1 := invPosOf (seaweedTop vTop.reverse wBlk.reverse (B - p)) K (B + (K - (k + 1)))
        set p2 := invPosOf (seaweedTop vBot wBlk p) K (P + k)
        have hp1_le : p1 ≤ K := invPosOf_le _ _ _
        have hp2_le : p2 ≤ K := invPosOf_le _ _ _
        have hidx1_lt : B + (K - (k + 1)) < B + K := by omega
        have hidx2_lt : P + k < P + K := by omega
        have hp1_mem : s.mem (brPos1Base hdrBase B + (B + (K - (k + 1)))) = p1 := by
          rw [hsmem]; exact hPos.hpos1 _ hidx1_lt
        have hp2_mem : s.mem (brPos2Base hdrBase B + (P + k)) = p2 := by
          rw [hsmem]; exact hPos.hpos2 _ hidx2_lt
        have hF_k1 : Fits width (k + 1) := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hF_Kk1 : Fits width (K - (k + 1)) := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hF_idx1 : Fits width (B + (K - (k + 1))) :=
          hFit.of_le (by unfold brBlockWorkSize; omega)
        have hF_a1 : Fits width (brPos1Base hdrBase B + (B + (K - (k + 1)))) :=
          hFit.of_le (by unfold brPos1Base brBlockWorkSize; omega)
        have hF_p1 : Fits width p1 := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hsa_ex : ∃ sa, ExecWithin (B := .standard) width (ram[
            brT4 ← brT1 + brOne;
            brT5 ← brWork + brTwo; brT5 ← *brT5; brT5 ← brT5 - brT4;
            brT6 ← *brWork; brT5 ← brT6 + brT5; brT5 ← brA + brT5; brT5 ← *brT5 ]) s sa 8 ∧
            sa.mem = x.mem ∧ BrConstEnv sa ∧
            sa.regs brA = brPos1Base hdrBase B ∧ sa.regs brB = brPos2Base hdrBase B ∧
            sa.regs brE = hi ∧ sa.regs brF = g k ∧ sa.regs brG = leftmostMin g lo k ∧
            sa.regs brT0 = g (leftmostMin g lo k) ∧ sa.regs brT1 = k ∧
            sa.regs brT2 = K - q ∧ sa.regs brT3 = q + B ∧ sa.regs brT4 = k + 1 ∧
            sa.regs brT5 = p1 ∧
            (∀ r : Fin 30, 18 ≤ r.1 → sa.regs r = x.regs r) := by
          let sa : Data 30 := ((((((((s.set brT4 (k + 1)).set brT5 (hdrBase + 2)).set brT5 K).set
            brT5 (K - (k + 1))).set brT6 B).set brT5 (B + (K - (k + 1)))).set brT5
            (brPos1Base hdrBase B + (B + (K - (k + 1))))).set brT5 p1)
          have hst : ExecWithin (B := .standard) width (ram[
              brT4 ← brT1 + brOne;
              brT5 ← brWork + brTwo; brT5 ← *brT5; brT5 ← brT5 - brT4;
              brT6 ← *brWork; brT5 ← brT6 + brT5; brT5 ← brA + brT5; brT5 ← *brT5 ]) s sa 8 := by
            have hp1m : x.mem (brPos1Base hdrBase B +
                (vTop.length + (wBlk.length - (k + 1)))) = p1 := hPos.hpos1 _ hidx1_lt
            wram_exec [hs1, hsC.hone, hsKeep brWork (by decide), hW, hsC.htwo, hsmem, hHdr.h2,
              hHdr.h0, hsA, hp1m]
          refine ⟨sa, hst, hsmem, ⟨hsC.hzero, hsC.hone, hsC.htwo⟩, hsA, hsB, hsE, hsF, hsG, hsT0,
            hs1, hsT2, hsT3, rfl, rfl, fun r hr ↦ ?_⟩
          have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
          have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
          have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
          simp only [sa, Data.set, Function.update_of_ne h5, Function.update_of_ne h6,
            Function.update_of_ne h4]
          exact hsKeep r hr
        obtain ⟨sa, hsa, hsamem, hsaC, hsaA, hsaB, hsaE, hsaF, hsaG, hsaT0, hsa1, hsaT2, hsaT3,
          hsa4, hsa5, hsaKeep⟩ := hsa_ex
        set b1 := if p1 < K - q then 1 else 0
        have hF_gb1 : Fits width (g k + 1) := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hsb_ex : ∃ sb, ExecWithin (B := .standard) width
            (.branch (.lt brT5 brT2) (ram[ brF ← brF + brOne ]) (ram[ brT6 ← brZero ])) sa sb 3 ∧
            sb.mem = x.mem ∧ BrConstEnv sb ∧
            sb.regs brA = brPos1Base hdrBase B ∧ sb.regs brB = brPos2Base hdrBase B ∧
            sb.regs brE = hi ∧ sb.regs brF = g k + b1 ∧ sb.regs brG = leftmostMin g lo k ∧
            sb.regs brT0 = g (leftmostMin g lo k) ∧ sb.regs brT1 = k ∧
            sb.regs brT2 = K - q ∧ sb.regs brT3 = q + B ∧ sb.regs brT4 = k + 1 ∧
            (∀ r : Fin 30, 18 ≤ r.1 → sb.regs r = x.regs r) := by
          by_cases h1 : p1 < K - q
          · have hc1 : (Cond.lt brT5 brT2).Holds sa := by rw [Cond.holds_lt, hsa5, hsaT2]; exact h1
            let sb : Data 30 := sa.set brF (g k + 1)
            have hst : ExecWithin (B := .standard) width (ram[ brF ← brF + brOne ]) sa sb 1 := by
              wram_exec [hsaF, hsaC.hone]
            refine ⟨sb, (ExecWithin.branch_pos hc1 hst).mono (by omega), hsamem,
              ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, hsaA, hsaB, hsaE,
              by simp [sb, b1, ite_eq_left h1], hsaG, hsaT0, hsa1, hsaT2, hsaT3, hsa4,
              fun r hr ↦ by
                have hFne : r ≠ brF := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
                simp only [sb, Data.set, Function.update_of_ne hFne]; exact hsaKeep r hr⟩
          · have hc1 : ¬(Cond.lt brT5 brT2).Holds sa := by rw [Cond.holds_lt, hsa5, hsaT2]; exact h1
            let sb : Data 30 := sa.set brT6 0
            have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) sa sb 1 := by
              wram_exec [hsaC.hzero]
            refine ⟨sb, (ExecWithin.branch_neg hc1 hst).mono (by omega), hsamem,
              ⟨hsaC.hzero, hsaC.hone, hsaC.htwo⟩, hsaA, hsaB, hsaE,
              by simp [sb, hsaF, b1, ite_eq_right h1], hsaG, hsaT0, hsa1, hsaT2, hsaT3, hsa4,
              fun r hr ↦ by
                have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
                simp only [sb, Data.set, Function.update_of_ne h6]; exact hsaKeep r hr⟩
        obtain ⟨sb, hsb, hsbmem, hsbC, hsbA, hsbB, hsbE, hsbF, hsbG, hsbT0, hsb1, hsbT2, hsbT3,
          hsb4, hsbKeep⟩ := hsb_ex
        have hFh1 : Fits width (hdrBase + 1) := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hFP : Fits width P := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hFPk : Fits width (P + k) := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hF_a2 : Fits width (brPos2Base hdrBase B + (P + k)) :=
          hFit.of_le (by unfold brPos2Base brBlockWorkSize; omega)
        have hF_p2 : Fits width p2 := hFit.of_le (by unfold brBlockWorkSize; omega)
        have hsc_ex : ∃ sc, ExecWithin (B := .standard) width (ram[
            brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brT1;
            brT5 ← brB + brT5; brT5 ← *brT5 ]) sb sc 5 ∧
            sc.mem = x.mem ∧ BrConstEnv sc ∧
            sc.regs brA = brPos1Base hdrBase B ∧ sc.regs brB = brPos2Base hdrBase B ∧
            sc.regs brE = hi ∧ sc.regs brF = g k + b1 ∧ sc.regs brG = leftmostMin g lo k ∧
            sc.regs brT0 = g (leftmostMin g lo k) ∧ sc.regs brT1 = k ∧
            sc.regs brT2 = K - q ∧ sc.regs brT3 = q + B ∧ sc.regs brT4 = k + 1 ∧
            sc.regs brT5 = p2 ∧
            (∀ r : Fin 30, 18 ≤ r.1 → sc.regs r = x.regs r) := by
          let sc : Data 30 := (((((sb.set brT5 (hdrBase + 1)).set brT5 P).set brT5 (P + k)).set
            brT5 (brPos2Base hdrBase B + (P + k))).set brT5 p2)
          have hst : ExecWithin (B := .standard) width (ram[
              brT5 ← brWork + brOne; brT5 ← *brT5; brT5 ← brT5 + brT1;
              brT5 ← brB + brT5; brT5 ← *brT5 ]) sb sc 5 := by
            have hp2m : x.mem (brPos2Base hdrBase B + (vBot.length + k)) = p2 :=
              hPos.hpos2 _ hidx2_lt
            wram_exec [hsbKeep brWork (by decide), hW, hsbC.hone, hsbmem, hHdr.h1, hsb1, hsbB,
              hp2m]
          refine ⟨sc, hst, hsbmem, ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, hsbA, hsbB, hsbE, hsbF,
            hsbG, hsbT0, hsb1, hsbT2, hsbT3, hsb4, rfl, fun r hr ↦ by
              have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
              simp only [sc, Data.set, Function.update_of_ne h5]; exact hsbKeep r hr⟩
        obtain ⟨sc, hsc, hscmem, hscC, hscA, hscB, hscE, hscF, hscG, hscT0, hsc1, hscT2, hscT3,
          hsc4, hsc5, hscKeep⟩ := hsc_ex
        set b2 := if p2 < q + B then 1 else 0
        have hgk1_eq : g k + b1 - b2 = g (k + 1) := by
          dsimp only [g, f, b1, b2, B] at hgk_ge hgk1_ge hstep_f ⊢
          clear * - hgk_ge hgk1_ge hstep_f hlok hk hhiB hqlo; omega
        have hF_sub : Fits width (g k + b1 - 1) := hFit.of_le (by
          have hb1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
          unfold brBlockWorkSize; clear * - hgk_le hb1; omega)
        have hsd_ex : ∃ sd, ExecWithin (B := .standard) width
            (.branch (.lt brT5 brT3) (ram[ brF ← brF - brOne ]) (ram[ brT6 ← brZero ])) sc sd 3 ∧
            sd.mem = x.mem ∧ BrConstEnv sd ∧
            sd.regs brA = brPos1Base hdrBase B ∧ sd.regs brB = brPos2Base hdrBase B ∧
            sd.regs brE = hi ∧ sd.regs brF = g (k + 1) ∧ sd.regs brG = leftmostMin g lo k ∧
            sd.regs brT0 = g (leftmostMin g lo k) ∧ sd.regs brT2 = K - q ∧ sd.regs brT3 = q + B ∧
            sd.regs brT4 = k + 1 ∧
            (∀ r : Fin 30, 18 ≤ r.1 → sd.regs r = x.regs r) := by
          by_cases h2 : p2 < q + B
          · have hc2 : (Cond.lt brT5 brT3).Holds sc := by rw [Cond.holds_lt, hsc5, hscT3]; exact h2
            let sd : Data 30 := sc.set brF (g k + b1 - 1)
            have hst : ExecWithin (B := .standard) width (ram[ brF ← brF - brOne ]) sc sd 1 := by
              wram_exec [hscF, hscC.hone]
            refine ⟨sd, (ExecWithin.branch_pos hc2 hst).mono (by omega), hscmem,
              ⟨hscC.hzero, hscC.hone, hscC.htwo⟩, hscA, hscB, hscE,
              by simpa [sd, b2, ite_eq_left h2] using hgk1_eq, hscG, hscT0, hscT2, hscT3, hsc4,
              fun r hr ↦ by
                have hFne : r ≠ brF := Fin.ne_of_val_ne (by change r.1 ≠ 8; omega)
                simp only [sd, Data.set, Function.update_of_ne hFne]; exact hscKeep r hr⟩
          · have hc2 : ¬(Cond.lt brT5 brT3).Holds sc := by rw [Cond.holds_lt, hsc5, hscT3]; exact h2
            let sd : Data 30 := sc.set brT6 0
            have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) sc sd 1 := by
              wram_exec [hscC.hzero]
            refine ⟨sd, (ExecWithin.branch_neg hc2 hst).mono (by omega), hscmem,
              ⟨hscC.hzero, hscC.hone, hscC.htwo⟩, hscA, hscB, hscE,
              by simpa [sd, hscF, b2, ite_eq_right h2] using hgk1_eq, hscG, hscT0, hscT2, hscT3,
              hsc4, fun r hr ↦ by
                have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
                simp only [sd, Data.set, Function.update_of_ne h6]; exact hscKeep r hr⟩
        obtain ⟨sd, hsd, hsdmem, hsdC, hsdA, hsdB, hsdE, hsdF, hsdG, hsdT0, hsdT2, hsdT3, hsd4,
          hsdKeep⟩ := hsd_ex
        let se : Data 30 := sd.set brT1 (k + 1)
        have hse : ExecWithin (B := .standard) width (ram[ brT1 ← brT4 ]) sd se 1 := by
          wram_exec [hsd4]
        have hlm_step := leftmostMin_succ_local g hlok
        have hsf_ex : ∃ sf, ExecWithin (B := .standard) width
            (.branch (.lt brF brT0) (ram[ brT0 ← brF; brG ← brT1 ]) (ram[ brT6 ← brZero ]))
            se sf 3 ∧ sf.regs brT1 = k + 1 ∧ Inv sf := by
          by_cases hlt : g (k + 1) < g (leftmostMin g lo k)
          · have hc3 : (Cond.lt brF brT0).Holds se := by
              rw [Cond.holds_lt, show se.regs brF = g (k + 1) from hsdF,
                show se.regs brT0 = g (leftmostMin g lo k) from hsdT0]; exact hlt
            let sf : Data 30 := (se.set brT0 (g (k + 1))).set brG (k + 1)
            have hst : ExecWithin (B := .standard) width (ram[ brT0 ← brF; brG ← brT1 ]) se sf 2 :=
              by wram_exec [show se.regs brF = g (k + 1) from hsdF,
                show se.regs brT1 = k + 1 from rfl]
            refine ⟨sf, (ExecWithin.branch_pos hc3 hst).mono (by omega), rfl,
              k + 1, by omega, hk, rfl, hsdF, by rw [hlm_step, ite_eq_left hlt]; rfl,
              by rw [hlm_step, ite_eq_left hlt]; rfl, hsdmem,
              ⟨hsdC.hzero, hsdC.hone, hsdC.htwo⟩, hsdA, hsdB, hsdE, hsdT2, hsdT3,
              fun r hr ↦ by
                have hGne : r ≠ brG := Fin.ne_of_val_ne (by change r.1 ≠ 9; omega)
                have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
                have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
                simp only [sf, se, Data.set, Function.update_of_ne hGne, Function.update_of_ne h0,
                  Function.update_of_ne h1]; exact hsdKeep r hr⟩
          · have hc3 : ¬(Cond.lt brF brT0).Holds se := by
              rw [Cond.holds_lt, show se.regs brF = g (k + 1) from hsdF,
                show se.regs brT0 = g (leftmostMin g lo k) from hsdT0]; exact hlt
            let sf : Data 30 := se.set brT6 0
            have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) se sf 1 := by
              wram_exec [show se.regs brZero = 0 from hsdC.hzero]
            refine ⟨sf, (ExecWithin.branch_neg hc3 hst).mono (by omega), rfl,
              k + 1, by omega, hk, rfl, hsdF, by rw [hlm_step, ite_eq_right hlt]; exact hsdG,
              by rw [hlm_step, ite_eq_right hlt]; exact hsdT0, hsdmem,
              ⟨hsdC.hzero, hsdC.hone, hsdC.htwo⟩, hsdA, hsdB, hsdE, hsdT2, hsdT3,
              fun r hr ↦ by
                have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
                have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
                simp only [sf, se, Data.set, Function.update_of_ne h6,
                  Function.update_of_ne h1]; exact hsdKeep r hr⟩
        obtain ⟨sf, hsf, hsf1, hInv_sf⟩ := hsf_ex
        exact ⟨sf, 23, (hsa.seq (hsb.seq (hsc.seq (hsd.seq (hse.seq hsf))))).mono (by omega),
          hInv_sf, by
            dsimp only [Φ]; rw [hs1, hsf1]
            have hsub : hi - k = (hi - (k + 1)) + 1 := by omega
            omega⟩) hI0
  have hkEnd : kEnd = hi := by rw [Cond.holds_lt, hy1, hyE] at hstop; omega
  rw [hkEnd] at hyG
  have hshift_eq : leftmostMin g lo hi = leftmostMin f lo hi :=
    leftmostMin_of_shift (C := f lo) (D := B) hlohi fun k hk1 hk2 ↦ by
      have hge := blockF_shift_ge hpB hpBot hqlo hk1 (by omega) hqK
      dsimp only [g, f, B] at hge ⊢; clear * - hge hk1 hk2 hhiB hqlo; omega
  exact ⟨y, (hs0.seq hy).mono (by dsimp only [Φ]; rw [hs0T1]; omega), hyG.trans hshift_eq,
    hymem, hyC, hyKeep⟩

/-! ## Subroutine 2: `brMonotoneMinCode` (`O(B * (Nat.log 2 B + 1))`) -/

/-- Exact predicate asserting `optK[Q]` and all `optK[q]` (`q ≤ Q`, `d ∣ q`) hold the true leftmost
minimizer `leftmostMin (blockF vTop vBot wBlk p q) q (q + B)`. -/
private def MonDone (vTop vBot wBlk : List ℕ) (p Q d optBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (optBase + Q) = leftmostMin (blockF vTop vBot wBlk p Q) Q (Q + vTop.length) ∧
    ∀ q ≤ Q, d ∣ q →
      mem (optBase + q) = leftmostMin (blockF vTop vBot wBlk p q) q (q + vTop.length)

/-- Computes scan bounds `brC = q`, `brD = lo`, `brE = hi` for one monotone-minima query. -/
private def brMonotoneMinBoundsCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← #17; brT4 ← brWork + brT4; brT5 ← *brT4;
      brT6 ← brT0 - brT5;
      brT4 ← #10; brT4 ← brWork + brT4; brT7 ← *brT4;
      brT6 ← brT7 + brT6; brD ← *brT6 ])
    (.seq (.branch (.lt brD brT0) (ram[ brD ← brT0 ]) (ram[ brT6 ← brZero ]))
      (.seq (ram[ brT6 ← brT0 + brT5 ])
        (.seq (.branch (.lt brT1 brT6) (ram[ brT6 ← brT1 ]) (ram[ brT4 ← brZero ]))
          (.seq (ram[
              brT6 ← brT7 + brT6; brE ← *brT6;
              brT4 ← *brWork; brT6 ← brT0 + brT4 ])
            (.seq (.branch (.lt brT6 brE) (ram[ brE ← brT6 ]) (ram[ brT4 ← brZero ]))
              (ram[ brC ← brT0 ]))))))

/-- Stores `opt q` from `brG` and advances `q ← q + 2 * h`, reloading `Q` into `brT1`. -/
private def brMonotoneMinStoreCode : Code .standard 30 :=
  .seq (ram[
      brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4;
      brT4 ← #18; brT4 ← brWork + brT4; brT0 ← *brT4;
      brT6 ← brT5 + brT0; *brT6 ← brG ])
    (.seq (ram[
        brT6 ← #17; brT6 ← brWork + brT6; brT6 ← *brT6;
        brT0 ← brT0 + brT6; brT0 ← brT0 + brT6; *brT4 ← brT0 ])
      (ram[ brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4 ]))

/-- One inner-loop iteration `q → q + 2 * h` of `brMonotoneMinCode`. -/
private def brMonotoneMinStepCode : Code .standard 30 :=
  .seq brMonotoneMinBoundsCode (.seq brDeltaScanCode brMonotoneMinStoreCode)

/-- Bounds setup certificate for `brMonotoneMinBoundsCode`. -/
private theorem exec_brMonotoneMinBounds {hdrBase vBotBase wBlkBase p h q width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hKB : wBlk.length ≤ 2 * vTop.length) (hBK : vTop.length ≤ wBlk.length)
    (hqh : h ≤ q) (hqlt : q < wBlk.length - vTop.length) (h2h : 2 * h ∣ q - h)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase)
    (hT0 : x.regs brT0 = q) (hT1 : x.regs brT1 = wBlk.length - vTop.length)
    (hmH : x.mem (hdrBase + 17) = h)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hDone : MonDone vTop vBot wBlk p (wBlk.length - vTop.length) (2 * h)
      (brOptBase hdrBase vTop.length) x.mem)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let Q := wBlk.length - B
    let opt := fun u ↦ leftmostMin (blockF vTop vBot wBlk p u) u (u + B)
    let lo := max q (opt (q - h))
    let hi := min (q + B) (opt (min (q + h) Q))
    ∃ y, ExecWithin width brMonotoneMinBoundsCode x y 24 ∧
      y.mem = x.mem ∧ BrConstEnv y ∧
      y.regs brC = q ∧ y.regs brD = lo ∧ y.regs brE = hi ∧
      (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set B := vTop.length
  set K := wBlk.length
  set Q := K - B
  set opt : ℕ → ℕ := fun u ↦ leftmostMin (blockF vTop vBot wBlk p u) u (u + B)
  set qL := q - h
  set qR := min (q + h) Q
  have hopt_spec : ∀ u ≤ Q, u ≤ opt u ∧ opt u ≤ u + B := fun u _ ↦
    let h := leftmostMin_spec (blockF vTop vBot wBlk p u) (Nat.le_add_right u B)
    ⟨h.1, h.2.1⟩
  have hqL_val : x.mem (brOptBase hdrBase B + qL) = opt qL :=
    hDone.2 qL (by omega) h2h
  have hqR_val : x.mem (brOptBase hdrBase B + qR) = opt qR := by
    by_cases hlt : q + h < Q
    · rw [show qR = q + h from Nat.min_eq_left (by omega)]
      refine hDone.2 (q + h) (by omega) ?_
      obtain ⟨r, hr⟩ := h2h
      have hq' : q = 2 * h * r + h := by clear * - hr hqh; omega
      exact ⟨r + 1, by rw [hq']; ring⟩
    · rw [show qR = Q from Nat.min_eq_right (by omega)]
      exact hDone.1
  have hqL_spec := hopt_spec qL (by omega)
  have hqR_spec := hopt_spec qR (Nat.min_le_right _ _)
  set lo := max q (opt qL)
  set hi := min (q + B) (opt qR)
  have hF17 : Fits width 17 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh17 : Fits width (hdrBase + 17) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh : Fits width h := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFqL : Fits width qL := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF10 : Fits width 10 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh10 : Fits width (hdrBase + 10) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFoptB : Fits width (brOptBase hdrBase B) :=
    hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
  have hFoptL : Fits width (brOptBase hdrBase B + qL) :=
    hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
  have hFoL : Fits width (opt qL) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hs1_ex : ∃ s1, ExecWithin (B := .standard) width (ram[
      brT4 ← #17; brT4 ← brWork + brT4; brT5 ← *brT4;
      brT6 ← brT0 - brT5;
      brT4 ← #10; brT4 ← brWork + brT4; brT7 ← *brT4;
      brT6 ← brT7 + brT6; brD ← *brT6 ]) x s1 9 ∧
      s1.mem = x.mem ∧ BrConstEnv s1 ∧
      s1.regs brT0 = q ∧ s1.regs brT1 = Q ∧ s1.regs brT5 = h ∧
      s1.regs brT7 = brOptBase hdrBase B ∧ s1.regs brD = opt qL ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s1.regs r = x.regs r) := by
    let s1 : Data 30 := (((((((((x.set brT4 17).set brT4 (hdrBase + 17)).set brT5 h).set brT6
      qL).set brT4 10).set brT4 (hdrBase + 10)).set brT7 (brOptBase hdrBase B)).set brT6
      (brOptBase hdrBase B + qL)).set brD (opt qL))
    have hst : ExecWithin (B := .standard) width (ram[
        brT4 ← #17; brT4 ← brWork + brT4; brT5 ← *brT4;
        brT6 ← brT0 - brT5;
        brT4 ← #10; brT4 ← brWork + brT4; brT7 ← *brT4;
        brT6 ← brT7 + brT6; brD ← *brT6 ]) x s1 9 := by
      have hqLm : x.mem (brOptBase hdrBase vTop.length + (q - h)) = opt qL := hqL_val
      wram_exec [hW, hmH, hT0, hHdr.h10, hqLm]
    refine ⟨s1, hst, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, hT0, hT1, rfl, rfl, rfl, fun r hr ↦ ?_⟩
    have hD : r ≠ brD := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
    have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
    have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
    have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    have h7 : r ≠ brT7 := Fin.ne_of_val_ne (by change r.1 ≠ 17; omega)
    simp [s1, Data.set, hD, h4, h5, h6, h7]
  obtain ⟨s1, hs1, hs1mem, hs1C, hs10, hs11, hs15, hs17, hs1D, hs1Keep⟩ := hs1_ex
  have hs2_ex : ∃ s2, ExecWithin (B := .standard) width
      (.branch (.lt brD brT0) (ram[ brD ← brT0 ]) (ram[ brT6 ← brZero ])) s1 s2 3 ∧
      s2.mem = x.mem ∧ BrConstEnv s2 ∧
      s2.regs brT0 = q ∧ s2.regs brT1 = Q ∧ s2.regs brT5 = h ∧
      s2.regs brT7 = brOptBase hdrBase B ∧ s2.regs brD = lo ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r) := by
    by_cases hcmp : opt qL < q
    · have hc : (Cond.lt brD brT0).Holds s1 := by rw [Cond.holds_lt, hs1D, hs10]; exact hcmp
      let s2 : Data 30 := s1.set brD q
      have hst : ExecWithin (B := .standard) width (ram[ brD ← brT0 ]) s1 s2 1 := by
        wram_exec [hs10]
      refine ⟨s2, (ExecWithin.branch_pos hc hst).mono (by omega), hs1mem,
        ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs10, hs11, hs15, hs17,
        by simp [s2, lo, max_eq_left (Nat.le_of_lt hcmp)], fun r hr ↦ by
          have hD : r ≠ brD := Fin.ne_of_val_ne (by change r.1 ≠ 6; omega)
          simp only [s2, Data.set, Function.update_of_ne hD]; exact hs1Keep r hr⟩
    · have hc : ¬(Cond.lt brD brT0).Holds s1 := by rw [Cond.holds_lt, hs1D, hs10]; exact hcmp
      let s2 : Data 30 := s1.set brT6 0
      have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brZero ]) s1 s2 1 := by
        wram_exec [hs1C.hzero]
      refine ⟨s2, (ExecWithin.branch_neg hc hst).mono (by omega), hs1mem,
        ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩, hs10, hs11, hs15, hs17,
        by simp [s2, hs1D, lo, max_eq_right (Nat.le_of_not_lt hcmp)], fun r hr ↦ by
          have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
          simp only [s2, Data.set, Function.update_of_ne h6]; exact hs1Keep r hr⟩
  obtain ⟨s2, hs2, hs2mem, hs2C, hs20, hs21, hs25, hs27, hs2D, hs2Keep⟩ := hs2_ex
  have hFqh : Fits width (q + h) := hFit.of_le (by unfold brBlockWorkSize; omega)
  let s3 : Data 30 := s2.set brT6 (q + h)
  have hs3 : ExecWithin (B := .standard) width (ram[ brT6 ← brT0 + brT5 ]) s2 s3 1 := by
    wram_exec [hs20, hs25]
  have hs4_ex : ∃ s4, ExecWithin (B := .standard) width
      (.branch (.lt brT1 brT6) (ram[ brT6 ← brT1 ]) (ram[ brT4 ← brZero ])) s3 s4 3 ∧
      s4.mem = x.mem ∧ BrConstEnv s4 ∧
      s4.regs brT0 = q ∧ s4.regs brT1 = Q ∧ s4.regs brT6 = qR ∧
      s4.regs brT7 = brOptBase hdrBase B ∧ s4.regs brD = lo ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s4.regs r = x.regs r) := by
    have hs3Keep : ∀ r : Fin 30, 18 ≤ r.1 → s3.regs r = x.regs r := fun r hr ↦ by
      have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
      simp only [s3, Data.set, Function.update_of_ne h6]; exact hs2Keep r hr
    by_cases hcmp : Q < q + h
    · have hc : (Cond.lt brT1 brT6).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT1 = Q from hs21, show s3.regs brT6 = q + h from rfl]
        exact hcmp
      let s4 : Data 30 := s3.set brT6 Q
      have hst : ExecWithin (B := .standard) width (ram[ brT6 ← brT1 ]) s3 s4 1 := by
        wram_exec [show s3.regs brT1 = Q from hs21]
      refine ⟨s4, (ExecWithin.branch_pos hc hst).mono (by omega), hs2mem,
        ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, hs20, hs21,
        by simp [s4, qR, min_eq_right (Nat.le_of_lt hcmp)], hs27, hs2D, fun r hr ↦ by
          have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
          simp only [s4, Data.set, Function.update_of_ne h6]; exact hs3Keep r hr⟩
    · have hc : ¬(Cond.lt brT1 brT6).Holds s3 := by
        rw [Cond.holds_lt, show s3.regs brT1 = Q from hs21, show s3.regs brT6 = q + h from rfl]
        exact hcmp
      let s4 : Data 30 := s3.set brT4 0
      have hst : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s3 s4 1 := by
        wram_exec [show s3.regs brZero = 0 from hs2C.hzero]
      refine ⟨s4, (ExecWithin.branch_neg hc hst).mono (by omega), hs2mem,
        ⟨hs2C.hzero, hs2C.hone, hs2C.htwo⟩, hs20, hs21,
        by simp [s4, s3, qR, min_eq_left (Nat.le_of_not_lt hcmp)], hs27, hs2D, fun r hr ↦ by
          have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
          simp only [s4, Data.set, Function.update_of_ne h4]; exact hs3Keep r hr⟩
  obtain ⟨s4, hs4, hs4mem, hs4C, hs40, hs41, hs46, hs47, hs4D, hs4Keep⟩ := hs4_ex
  have hFoptR : Fits width (brOptBase hdrBase B + qR) :=
    hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
  have hFoR : Fits width (opt qR) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFB : Fits width B := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFqB : Fits width (q + B) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hs5_ex : ∃ s5, ExecWithin (B := .standard) width (ram[
      brT6 ← brT7 + brT6; brE ← *brT6;
      brT4 ← *brWork; brT6 ← brT0 + brT4 ]) s4 s5 4 ∧
      s5.mem = x.mem ∧ BrConstEnv s5 ∧
      s5.regs brT0 = q ∧ s5.regs brD = lo ∧ s5.regs brE = opt qR ∧ s5.regs brT6 = q + B ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s5.regs r = x.regs r) := by
    let s5 : Data 30 := ((((s4.set brT6 (brOptBase hdrBase B + qR)).set brE (opt qR)).set brT4
      B).set brT6 (q + B))
    have hst : ExecWithin (B := .standard) width (ram[
        brT6 ← brT7 + brT6; brE ← *brT6;
        brT4 ← *brWork; brT6 ← brT0 + brT4 ]) s4 s5 4 := by
      wram_exec [hs47, hs46, hs4mem, hqR_val, hs4Keep brWork (by decide), hW, hHdr.h0, hs40]
    refine ⟨s5, hst, hs4mem, ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩, hs40, hs4D, rfl, rfl,
      fun r hr ↦ ?_⟩
    have hE : r ≠ brE := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
    have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
    have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    simp only [s5, Data.set, Function.update_of_ne h6, Function.update_of_ne h4,
      Function.update_of_ne hE]
    exact hs4Keep r hr
  obtain ⟨s5, hs5, hs5mem, hs5C, hs50, hs5D, hs5E, hs56, hs5Keep⟩ := hs5_ex
  have hs6_ex : ∃ s6, ExecWithin (B := .standard) width
      (.branch (.lt brT6 brE) (ram[ brE ← brT6 ]) (ram[ brT4 ← brZero ])) s5 s6 3 ∧
      s6.mem = x.mem ∧ BrConstEnv s6 ∧
      s6.regs brT0 = q ∧ s6.regs brD = lo ∧ s6.regs brE = hi ∧
      (∀ r : Fin 30, 18 ≤ r.1 → s6.regs r = x.regs r) := by
    by_cases hcmp : q + B < opt qR
    · have hc : (Cond.lt brT6 brE).Holds s5 := by rw [Cond.holds_lt, hs56, hs5E]; exact hcmp
      let s6 : Data 30 := s5.set brE (q + B)
      have hst : ExecWithin (B := .standard) width (ram[ brE ← brT6 ]) s5 s6 1 := by
        wram_exec [hs56]
      refine ⟨s6, (ExecWithin.branch_pos hc hst).mono (by omega), hs5mem,
        ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩, hs50, hs5D,
        by simp [s6, hi, min_eq_left (Nat.le_of_lt hcmp)], fun r hr ↦ by
          have hE : r ≠ brE := Fin.ne_of_val_ne (by change r.1 ≠ 7; omega)
          simp only [s6, Data.set, Function.update_of_ne hE]; exact hs5Keep r hr⟩
    · have hc : ¬(Cond.lt brT6 brE).Holds s5 := by rw [Cond.holds_lt, hs56, hs5E]; exact hcmp
      let s6 : Data 30 := s5.set brT4 0
      have hst : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s5 s6 1 := by
        wram_exec [hs5C.hzero]
      refine ⟨s6, (ExecWithin.branch_neg hc hst).mono (by omega), hs5mem,
        ⟨hs5C.hzero, hs5C.hone, hs5C.htwo⟩, hs50, hs5D,
        by simp [s6, hs5E, hi, min_eq_right (Nat.le_of_not_lt hcmp)], fun r hr ↦ by
          have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
          simp only [s6, Data.set, Function.update_of_ne h4]; exact hs5Keep r hr⟩
  obtain ⟨s6, hs6, hs6mem, hs6C, hs60, hs6D, hs6E, hs6Keep⟩ := hs6_ex
  let s7 : Data 30 := s6.set brC q
  have hs7 : ExecWithin (B := .standard) width (ram[ brC ← brT0 ]) s6 s7 1 := by wram_exec [hs60]
  have hs7Keep : ∀ r : Fin 30, 18 ≤ r.1 → s7.regs r = x.regs r := fun r hr ↦ by
    have hCne : r ≠ brC := Fin.ne_of_val_ne (by change r.1 ≠ 5; omega)
    simp only [s7, Data.set, Function.update_of_ne hCne]; exact hs6Keep r hr
  have hExec : ExecWithin width brMonotoneMinBoundsCode x s7 (9 + (3 + (1 + (3 + (4 + (3 +
    1)))))) :=
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hs7)))))
  exact ⟨s7, hExec.mono (by omega), hs6mem, ⟨hs6C.hzero, hs6C.hone, hs6C.htwo⟩, rfl, hs6D, hs6E,
    hs7Keep⟩

/-- Store-and-advance certificate for `brMonotoneMinStoreCode`. -/
private theorem exec_brMonotoneMinStore {hdrBase vBotBase wBlkBase h q val width : ℕ}
    {vTop vBot wBlk : List ℕ} {s8 : Data 30}
    (hKB : wBlk.length ≤ 2 * vTop.length) (hBK : vTop.length ≤ wBlk.length)
    (hqh : h ≤ q) (hqlt : q < wBlk.length - vTop.length) (hval : val ≤ 2 * vTop.length)
    (hC : BrConstEnv s8) (hW : s8.regs brWork = hdrBase) (hG : s8.regs brG = val)
    (hmH : s8.mem (hdrBase + 17) = h) (hmQ : s8.mem (hdrBase + 18) = q)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk s8.mem)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let Q := wBlk.length - B
    ∃ y, ExecWithin width brMonotoneMinStoreCode s8 y 17 ∧
      y.regs brT0 = q + 2 * h ∧ y.regs brT1 = Q ∧
      y.mem (hdrBase + 17) = h ∧ y.mem (hdrBase + 18) = q + 2 * h ∧
      y.mem (brOptBase hdrBase B + q) = val ∧
      (∀ a, a ≠ brOptBase hdrBase B + q → a ≠ hdrBase + 18 → y.mem a = s8.mem a) ∧
      BrConstEnv y ∧ (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = s8.regs r) := by
  set B := vTop.length
  set K := wBlk.length
  set Q := K - B
  have hF10 : Fits width 10 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh10 : Fits width (hdrBase + 10) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFoptB : Fits width (brOptBase hdrBase B) :=
    hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
  have hF18 : Fits width 18 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh18 : Fits width (hdrBase + 18) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFq : Fits width q := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFoptq : Fits width (brOptBase hdrBase B + q) :=
    hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
  have hFval : Fits width val := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF17 : Fits width 17 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh17 : Fits width (hdrBase + 17) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh : Fits width h := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFqh : Fits width (q + h) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFq2h : Fits width (q + h + h) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF3 : Fits width 3 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh3 : Fits width (hdrBase + 3) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFQ : Fits width Q := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hs9a_ex : ∃ s9a, ExecWithin (B := .standard) width (ram[
      brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4;
      brT4 ← #18; brT4 ← brWork + brT4; brT0 ← *brT4;
      brT6 ← brT5 + brT0; *brT6 ← brG ]) s8 s9a 8 ∧
      s9a.regs brT0 = q ∧ s9a.regs brT4 = hdrBase + 18 ∧
      s9a.mem = Function.update s8.mem (brOptBase hdrBase B + q) val ∧
      BrConstEnv s9a ∧ (∀ r : Fin 30, 18 ≤ r.1 → s9a.regs r = s8.regs r) := by
    let s9a : Data 30 := ((((((((s8.set brT4 10).set brT4 (hdrBase + 10)).set brT5
      (brOptBase hdrBase B)).set brT4 18).set brT4 (hdrBase + 18)).set brT0 q).set brT6
      (brOptBase hdrBase B + q)).write (brOptBase hdrBase B + q) val)
    have hst : ExecWithin (B := .standard) width (ram[
        brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4;
        brT4 ← #18; brT4 ← brWork + brT4; brT0 ← *brT4;
        brT6 ← brT5 + brT0; *brT6 ← brG ]) s8 s9a 8 := by
      wram_exec [hW, hHdr.h10, hmQ, hG]
    refine ⟨s9a, hst, rfl, rfl, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr ↦ ?_⟩
    have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
    have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
    have h5 : r ≠ brT5 := Fin.ne_of_val_ne (by change r.1 ≠ 15; omega)
    have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    simp only [s9a, Data.set, Data.write, Function.update_of_ne h6, Function.update_of_ne h0,
      Function.update_of_ne h4, Function.update_of_ne h5]
  obtain ⟨s9a, hs9a, hs9a0, hs9a4, hs9amem, hs9aC, hs9aKeep⟩ := hs9a_ex
  have hs9b_ex : ∃ s9b, ExecWithin (B := .standard) width (ram[
      brT6 ← #17; brT6 ← brWork + brT6; brT6 ← *brT6;
      brT0 ← brT0 + brT6; brT0 ← brT0 + brT6; *brT4 ← brT0 ]) s9a s9b 6 ∧
      s9b.regs brT0 = q + 2 * h ∧
      s9b.mem = Function.update (Function.update s8.mem (brOptBase hdrBase B + q) val)
        (hdrBase + 18) (q + 2 * h) ∧
      BrConstEnv s9b ∧ (∀ r : Fin 30, 18 ≤ r.1 → s9b.regs r = s8.regs r) := by
    let s9b : Data 30 := ((((((s9a.set brT6 17).set brT6 (hdrBase + 17)).set brT6 h).set brT0
      (q + h)).set brT0 (q + h + h)).write (hdrBase + 18) (q + h + h))
    have hm17' : s9a.mem (hdrBase + 17) = h := by
      rw [hs9amem, Function.update_of_ne (by unfold brOptBase; omega)]; exact hmH
    have hst : ExecWithin (B := .standard) width (ram[
        brT6 ← #17; brT6 ← brWork + brT6; brT6 ← *brT6;
        brT0 ← brT0 + brT6; brT0 ← brT0 + brT6; *brT4 ← brT0 ]) s9a s9b 6 := by
      wram_exec [hs9aKeep brWork (by decide), hW, hm17', hs9a0, hs9a4]
    refine ⟨s9b, hst, by change q + h + h = q + 2 * h; omega,
      by simp only [s9b, Data.write, Data.set, hs9amem, show q + h + h = q + 2 * h by omega],
      ⟨hs9aC.hzero, hs9aC.hone, hs9aC.htwo⟩, fun r hr ↦ ?_⟩
    have h0 : r ≠ brT0 := Fin.ne_of_val_ne (by change r.1 ≠ 10; omega)
    have h6 : r ≠ brT6 := Fin.ne_of_val_ne (by change r.1 ≠ 16; omega)
    simp only [s9b, Data.set, Data.write, Function.update_of_ne h0, Function.update_of_ne h6]
    exact hs9aKeep r hr
  obtain ⟨s9b, hs9b, hs9b0, hs9bmem, hs9bC, hs9bKeep⟩ := hs9b_ex
  let s9 : Data 30 := (((s9b.set brT4 3).set brT4 (hdrBase + 3)).set brT1 Q)
  have hm3' : s9b.mem (hdrBase + 3) = Q := by
    rw [hs9bmem, Function.update_of_ne (by omega),
      Function.update_of_ne (by unfold brOptBase; omega)]
    exact hHdr.h3
  have hs9c : ExecWithin (B := .standard) width
      (ram[ brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4 ]) s9b s9 3 := by
    wram_exec [hs9bKeep brWork (by decide), hW, hm3']
  refine ⟨s9, (hs9a.seq (hs9b.seq hs9c)).mono (by omega), hs9b0, rfl,
    by change s9b.mem (hdrBase + 17) = h
       rw [hs9bmem, Function.update_of_ne (by omega),
         Function.update_of_ne (by unfold brOptBase; omega)]; exact hmH,
    by change s9b.mem (hdrBase + 18) = q + 2 * h; rw [hs9bmem, Function.update_self],
    by change s9b.mem (brOptBase hdrBase B + q) = val
       rw [hs9bmem, Function.update_of_ne (by unfold brOptBase; omega), Function.update_self],
    fun a h1 h2 ↦ by
      change s9b.mem a = s8.mem a
      rw [hs9bmem, Function.update_of_ne h2, Function.update_of_ne h1],
    ⟨hs9bC.hzero, hs9bC.hone, hs9bC.htwo⟩, fun r hr ↦ ?_⟩
  have h1 : r ≠ brT1 := Fin.ne_of_val_ne (by change r.1 ≠ 11; omega)
  have h4 : r ≠ brT4 := Fin.ne_of_val_ne (by change r.1 ≠ 14; omega)
  simp only [s9, Data.set, Function.update_of_ne h1, Function.update_of_ne h4]
  exact hs9bKeep r hr

/-- Execution certificate for one inner-loop iteration `q → q + 2 * h` of `brMonotoneMinCode`. -/
private theorem exec_brMonotoneMinStep {hdrBase vBotBase wBlkBase p h q width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hKB : wBlk.length ≤ 2 * vTop.length)
    (hBK : vTop.length ≤ wBlk.length)
    (hqh : h ≤ q) (hqlt : q < wBlk.length - vTop.length) (h2h : 2 * h ∣ q - h)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase)
    (hT0 : x.regs brT0 = q) (hT1 : x.regs brT1 = wBlk.length - vTop.length)
    (hmH : x.mem (hdrBase + 17) = h) (hmQ : x.mem (hdrBase + 18) = q)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hPos : BrBlockPosInv hdrBase vTop vBot wBlk p x.mem)
    (hDone : MonDone vTop vBot wBlk p (wBlk.length - vTop.length) (2 * h)
      (brOptBase hdrBase vTop.length) x.mem)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let Q := wBlk.length - B
    let opt := fun u ↦ leftmostMin (blockF vTop vBot wBlk p u) u (u + B)
    let qR := min (q + h) Q
    ∃ y, ExecWithin width brMonotoneMinStepCode x y (32 * (opt qR - opt (q - h)) + 64) ∧
      y.regs brT0 = q + 2 * h ∧ y.regs brT1 = Q ∧
      y.mem (hdrBase + 17) = h ∧ y.mem (hdrBase + 18) = q + 2 * h ∧
      y.mem (brOptBase hdrBase B + q) = opt q ∧
      (∀ a, a ≠ brOptBase hdrBase B + q → a ≠ hdrBase + 18 → y.mem a = x.mem a) ∧
      BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set B := vTop.length
  set Q := wBlk.length - B
  set opt : ℕ → ℕ := fun u ↦ leftmostMin (blockF vTop vBot wBlk p u) u (u + B)
  set qL := q - h
  set qR := min (q + h) Q
  have hq_spec := leftmostMin_spec (blockF vTop vBot wBlk p q) (Nat.le_add_right q B)
  have hoL_le_q : opt qL ≤ opt q := leftmostMin_blockF_mono hpB hpBot (by omega) (by omega)
  have hq_le_oR : opt q ≤ opt qR :=
    leftmostMin_blockF_mono hpB hpBot (le_min (by omega) (by omega)) (by omega)
  set lo := max q (opt qL)
  set hi := min (q + B) (opt qR)
  have hlo_le : lo ≤ opt q := max_le hq_spec.1 hoL_le_q
  have hhi_ge : opt q ≤ hi := le_min hq_spec.2.1 hq_le_oR
  have hlohi : lo ≤ hi := hlo_le.trans hhi_ge
  have hspan : hi - lo ≤ opt qR - opt qL := by
    have h1 : opt qL ≤ lo := le_max_right _ _
    have h2 : hi ≤ opt qR := min_le_right _ _
    omega
  obtain ⟨s7, hs7, hs7mem, hs7C, hs7Creg, hs7D, hs7E, hs7Keep⟩ :=
    exec_brMonotoneMinBounds hKB hBK hqh hqlt h2h hC hW hT0 hT1 hmH hHdr hDone hFit
  obtain ⟨s8, hs8, hs8G, hs8mem, hs8C, hs8Keep⟩ := exec_brDeltaScan (x := s7) hpB hpBot hBotB hKB
    (by omega) (le_max_left _ _) hlohi (min_le_left _ _) hs7C
    ((hs7Keep brWork (by decide)).trans hW) hs7Creg hs7D hs7E
    (hs7mem.symm ▸ hHdr) (hs7mem.symm ▸ hPos) hFit
  have hscan_eq : leftmostMin (blockF vTop vBot wBlk p q) lo hi = opt q :=
    leftmostMin_restrict (Nat.le_add_right q B) (le_max_left _ _) (min_le_left _ _) hlo_le hhi_ge
  rw [hscan_eq] at hs8G
  have hs8mem' : s8.mem = x.mem := hs8mem.trans hs7mem
  obtain ⟨y, hy, hy0, hy1, hy17, hy18, hyopt, hykeep, hyC, hyKeep⟩ :=
    exec_brMonotoneMinStore hKB hBK hqh hqlt (by have := hq_spec.2.1; omega) hs8C
      (((hs8Keep brWork (by decide)).trans (hs7Keep brWork (by decide))).trans hW) hs8G
      (hs8mem' ▸ hmH) (hs8mem' ▸ hmQ) (hs8mem' ▸ hHdr) hFit
  have hExec : ExecWithin width brMonotoneMinStepCode x y (24 + (32 * (hi - lo) + 18 + 17)) :=
    hs7.seq (hs8.seq hy)
  have hTstep : 24 + (32 * (hi - lo) + 18 + 17) ≤ 32 * (opt qR - opt qL) + 64 := by
    clear * - hspan; omega
  exact ⟨y, hExec.mono hTstep, hy0, hy1, hy17, hy18, hyopt,
    fun a h1 h2 ↦ (hykeep a h1 h2).trans (hs8mem' ▸ rfl), hyC,
    fun r hr ↦ ((hyKeep r hr).trans (hs8Keep r hr)).trans (hs7Keep r hr)⟩

/-- One outer level `rem → rem - 1` (`h = 2^(rem - 1)`) of `brMonotoneMinCode`. -/
private def brMonotoneMinLevelCode : Code .standard 30 :=
  .seq (ram[ brT0 ← brT0 - brOne; brT4 ← #16; brT4 ← brWork + brT4; *brT4 ← brT0 ])
    (.seq (ram[
        brT4 ← #11; brT4 ← brWork + brT4; brT5 ← *brT4; brT5 ← brT5 + brT0; brT5 ← *brT5 ])
      (.seq (ram[
          brT4 ← #17; brT4 ← brWork + brT4; *brT4 ← brT5;
          brT4 ← #18; brT4 ← brWork + brT4; *brT4 ← brT5; brT0 ← brT5 ])
        (.seq (ram[ brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4 ])
          (.seq (.loop (.lt brT0 brT1) brMonotoneMinStepCode)
            (ram[ brT4 ← #16; brT4 ← brWork + brT4; brT0 ← *brT4 ])))))

/-- Doubling-stride level-order monotone minima engine (`O(B * (log B + 1))` per row `p`): fills
`optK[0..Q]` at `brOptBase hdrBase B` with `leftmostMin (blockF vTop vBot wBlk p q) q (q + B)`.
Modifies only header slots `16..18` and `optK[0..Q]`, preserving `BrConstEnv` and all `18..29`. -/
public def brMonotoneMinCode : Code .standard 30 :=
  .seq (ram[ brC ← #0; brD ← #0; brE ← *brWork ])
    (.seq brDeltaScanCode
      (.seq (ram[ brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4; *brT5 ← brG ])
        (.seq (ram[ brT4 ← #3; brT4 ← brWork + brT4; brT0 ← *brT4 ])
          (.branch (.lt brZero brT0)
            (.seq (ram[ brC ← brT0; brD ← brT0; brT4 ← *brWork; brE ← brT0 + brT4 ])
              (.seq brDeltaScanCode
                (.seq (ram[
                    brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4;
                    brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4;
                    brT5 ← brT5 + brT1; *brT5 ← brG ])
                  (.seq (ram[
                      brT4 ← #19; brT4 ← brWork + brT4; brT0 ← *brT4; brT0 ← brT0 + brOne;
                      brT4 ← #16; brT4 ← brWork + brT4; *brT4 ← brT0 ])
                    (.loop (.lt brZero brT0) brMonotoneMinLevelCode)))))
            (ram[ brT4 ← brZero ])))))

/-- Execution certificate for one outer level `rem → rem - 1` of `brMonotoneMinCode`. -/
private theorem exec_brMonotoneMinLevel {hdrBase vBotBase wBlkBase p rem width : ℕ}
    {vTop vBot wBlk : List ℕ} {s : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hBK : vTop.length ≤ wBlk.length)
    (hKB : wBlk.length ≤ 2 * vTop.length) (hQpos : 0 < wBlk.length - vTop.length)
    (hremPos : 0 < rem) (hremLe : rem ≤ Nat.log 2 (wBlk.length - vTop.length) + 1)
    (hC : BrConstEnv s) (hW : s.regs brWork = hdrBase) (hs0' : s.regs brT0 = rem)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk s.mem)
    (hPos : BrBlockPosInv hdrBase vTop vBot wBlk p s.mem)
    (hPow : ∀ t ≤ Nat.log 2 (wBlk.length - vTop.length),
      s.mem (brPowBase hdrBase vTop.length + t) = 2 ^ t)
    (hDone : MonDone vTop vBot wBlk p (wBlk.length - vTop.length) (2 ^ rem)
      (brOptBase hdrBase vTop.length) s.mem)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let Q := wBlk.length - B
    let S_mod := (Block.mk (hdrBase + 16) 3).footprint ∪
      (Block.mk (brOptBase hdrBase B) (Q + 1)).footprint
    ∃ y, ExecWithin width brMonotoneMinLevelCode s y (198 * B + 26) ∧
      y.regs brT0 = rem - 1 ∧ y.mem (hdrBase + 16) = rem - 1 ∧
      MonDone vTop vBot wBlk p Q (2 ^ (rem - 1)) (brOptBase hdrBase B) y.mem ∧
      Modifies S_mod s.mem y.mem ∧ BrConstEnv y ∧
      (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = s.regs r) := by
  set B := vTop.length; set K := wBlk.length; set Q := K - B
  set opt : ℕ → ℕ := fun u ↦ leftmostMin (blockF vTop vBot wBlk p u) u (u + B)
  set S_mod := (Block.mk (hdrBase + 16) 3).footprint ∪
    (Block.mk (brOptBase hdrBase B) (Q + 1)).footprint
  have hQleB : Q ≤ B := by omega
  have hopt_spec : ∀ u ≤ Q, u ≤ opt u ∧ opt u ≤ u + B := fun u _ ↦
    let h := leftmostMin_spec (blockF vTop vBot wBlk p u) (Nat.le_add_right u B)
    ⟨h.1, h.2.1⟩
  have hopt_mono : ∀ u₁ u₂, u₁ ≤ u₂ → u₂ ≤ Q → opt u₁ ≤ opt u₂ := fun u₁ u₂ h12 h2Q ↦
    leftmostMin_blockF_mono hpB hpBot h12 (by omega)
  set t := rem - 1; have htLe : t ≤ Nat.log 2 Q := by omega
  set h := 2 ^ t; have hh1 : 1 ≤ h := Nat.one_le_two_pow
  have hhLeQ : h ≤ Q := Nat.pow_le_of_le_log (by omega) htLe
  rw [show 2 ^ rem = 2 * h by rw [show rem = t + 1 by omega, Nat.pow_succ, Nat.mul_comm]] at hDone
  have hpow_t : s.mem (brPowBase hdrBase B + t) = h := hPow t htLe
  have hlogQ : Nat.log 2 Q ≤ Q := Nat.log_le_self 2 Q
  have hFt : Fits width t := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF16 : Fits width 16 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh16 : Fits width (hdrBase + 16) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF11 : Fits width 11 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh11 : Fits width (hdrBase + 11) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFpowB : Fits width (brPowBase hdrBase B) :=
    hFit.of_le (by unfold brPowBase brBlockWorkSize; omega)
  have hFpowt : Fits width (brPowBase hdrBase B + t) :=
    hFit.of_le (by unfold brPowBase brBlockWorkSize; omega)
  have hFh : Fits width h := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF17 : Fits width 17 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh17 : Fits width (hdrBase + 17) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF18 : Fits width 18 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh18 : Fits width (hdrBase + 18) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hF3 : Fits width 3 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh3 : Fits width (hdrBase + 3) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFQ : Fits width Q := hFit.of_le (by unfold brBlockWorkSize; omega)
  let sa0 : Data 30 := ((((s.set brT0 t).set brT4 16).set brT4 (hdrBase + 16)).write
    (hdrBase + 16) t)
  have hsa0 : ExecWithin (B := .standard) width
      (ram[ brT0 ← brT0 - brOne; brT4 ← #16; brT4 ← brWork + brT4; *brT4 ← brT0 ]) s sa0 4 := by
    wram_exec [hs0', hC.hone, hW]
  have hsa0Keep : ∀ r : Fin 30, 18 ≤ r.1 → sa0.regs r = s.regs r := fun r hr ↦ by
    dsimp only [sa0]; repeat (first | rw [write_regs_eq] | rw [set_regs_hi hr (by decide)])
  have hsa1_ex : ∃ sa1, ExecWithin (B := .standard) width (ram[
      brT4 ← #11; brT4 ← brWork + brT4; brT5 ← *brT4; brT5 ← brT5 + brT0; brT5 ← *brT5 ])
      sa0 sa1 5 ∧ sa1.regs brT5 = h ∧ sa1.mem = Function.update s.mem (hdrBase + 16) t ∧
      BrConstEnv sa1 ∧ (∀ r : Fin 30, 18 ≤ r.1 → sa1.regs r = s.regs r) := by
    let sa1 : Data 30 := (((((sa0.set brT4 11).set brT4 (hdrBase + 11)).set brT5
      (brPowBase hdrBase B)).set brT5 (brPowBase hdrBase B + t)).set brT5 h)
    have hm11 : sa0.mem (hdrBase + 11) = brPowBase hdrBase B := by
      change Function.update s.mem (hdrBase + 16) t (hdrBase + 11) = _
      rw [Function.update_of_ne (by omega)]; exact hHdr.h11
    have hmpow : sa0.mem (brPowBase hdrBase B + t) = h := by
      change Function.update s.mem (hdrBase + 16) t (brPowBase hdrBase B + t) = _
      rw [Function.update_of_ne (by unfold brPowBase; omega)]; exact hpow_t
    have hst : ExecWithin (B := .standard) width (ram[
        brT4 ← #11; brT4 ← brWork + brT4; brT5 ← *brT4; brT5 ← brT5 + brT0; brT5 ← *brT5 ])
        sa0 sa1 5 := by
      wram_exec [hsa0Keep brWork (by decide), hW, hm11, show sa0.regs brT0 = t from rfl, hmpow]
    refine ⟨sa1, hst, rfl, rfl, ⟨hC.hzero, hC.hone, hC.htwo⟩, fun r hr ↦ ?_⟩
    dsimp only [sa1]; repeat rw [set_regs_hi hr (by decide)]
    exact hsa0Keep r hr
  obtain ⟨sa1, hsa1, hsa15, hsa1mem, hsa1C, hsa1Keep⟩ := hsa1_ex
  have hsa2_ex : ∃ sa2, ExecWithin (B := .standard) width (ram[
      brT4 ← #17; brT4 ← brWork + brT4; *brT4 ← brT5;
      brT4 ← #18; brT4 ← brWork + brT4; *brT4 ← brT5; brT0 ← brT5 ]) sa1 sa2 7 ∧
      sa2.regs brT0 = h ∧
      sa2.mem = Function.update (Function.update (Function.update s.mem (hdrBase + 16) t)
        (hdrBase + 17) h) (hdrBase + 18) h ∧
      BrConstEnv sa2 ∧ (∀ r : Fin 30, 18 ≤ r.1 → sa2.regs r = s.regs r) := by
    let sa2 : Data 30 := (((((((sa1.set brT4 17).set brT4 (hdrBase + 17)).write (hdrBase + 17)
      h).set brT4 18).set brT4 (hdrBase + 18)).write (hdrBase + 18) h).set brT0 h)
    have hst : ExecWithin (B := .standard) width (ram[
        brT4 ← #17; brT4 ← brWork + brT4; *brT4 ← brT5;
        brT4 ← #18; brT4 ← brWork + brT4; *brT4 ← brT5; brT0 ← brT5 ]) sa1 sa2 7 := by
      wram_exec [hsa1Keep brWork (by decide), hW, hsa15]
    refine ⟨sa2, hst, rfl, by simp only [sa2, Data.set, Data.write, hsa1mem],
      ⟨hsa1C.hzero, hsa1C.hone, hsa1C.htwo⟩, fun r hr ↦ ?_⟩
    dsimp only [sa2]; repeat (first | rw [write_regs_eq] | rw [set_regs_hi hr (by decide)])
    exact hsa1Keep r hr
  obtain ⟨sa2, hsa2, hsa20, hsa2mem, hsa2C, hsa2Keep⟩ := hsa2_ex
  let sa : Data 30 := (((sa2.set brT4 3).set brT4 (hdrBase + 3)).set brT1 Q)
  have hm3 : sa2.mem (hdrBase + 3) = Q := by
    rw [hsa2mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact hHdr.h3
  have hsa3 : ExecWithin (B := .standard) width
      (ram[ brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4 ]) sa2 sa 3 := by
    wram_exec [hsa2Keep brWork (by decide), hW, hm3]
  have hsaKeep : ∀ r : Fin 30, 18 ≤ r.1 → sa.regs r = s.regs r := fun r hr ↦ by
    dsimp only [sa]; repeat rw [set_regs_hi hr (by decide)]
    exact hsa2Keep r hr
  have hsaMod : Modifies S_mod s.mem sa.mem := fun a ha ↦ by
    change sa2.mem a = s.mem a
    rw [hsa2mem,
      Function.update_of_ne (fun h' ↦ ha (Finset.mem_union_left _
        (by rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega))),
      Function.update_of_ne (fun h' ↦ ha (Finset.mem_union_left _
        (by rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega))),
      Function.update_of_ne (fun h' ↦ ha (Finset.mem_union_left _
        (by rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega)))]
  have hsa_opt : ∀ u, sa.mem (brOptBase hdrBase B + u) = s.mem (brOptBase hdrBase B + u) :=
    fun u ↦ by
      change sa2.mem (brOptBase hdrBase B + u) = _
      rw [hsa2mem, Function.update_of_ne (by unfold brOptBase; omega),
        Function.update_of_ne (by unfold brOptBase; omega),
        Function.update_of_ne (by unfold brOptBase; omega)]
  have hsa16 : sa.mem (hdrBase + 16) = t := by
    change sa2.mem (hdrBase + 16) = t
    rw [hsa2mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  have hsa17 : sa.mem (hdrBase + 17) = h := by
    change sa2.mem (hdrBase + 17) = h
    rw [hsa2mem, Function.update_of_ne (by omega), Function.update_self]
  have hsa18 : sa.mem (hdrBase + 18) = h := by
    change sa2.mem (hdrBase + 18) = h; rw [hsa2mem, Function.update_self]
  have hsaDone : MonDone vTop vBot wBlk p Q (2 * h) (brOptBase hdrBase B) sa.mem :=
    ⟨(hsa_opt Q).trans hDone.1, fun u hu hd ↦ (hsa_opt u).trans (hDone.2 u hu hd)⟩
  let InInv (u : Data 30) : Prop :=
    ∃ q, h ≤ q ∧ 2 * h ∣ q - h ∧ u.regs brT0 = q ∧ u.regs brT1 = Q ∧
      u.mem (hdrBase + 16) = t ∧ u.mem (hdrBase + 17) = h ∧ u.mem (hdrBase + 18) = q ∧
      MonDone vTop vBot wBlk p Q (2 * h) (brOptBase hdrBase B) u.mem ∧
      (∀ j < q, j ≤ Q → h ∣ j → u.mem (brOptBase hdrBase B + j) = opt j) ∧
      Modifies S_mod s.mem u.mem ∧ BrConstEnv u ∧ (∀ r : Fin 30, 18 ≤ r.1 → u.regs r = s.regs r)
  let InPhi (u : Data 30) : ℕ :=
    66 * (opt Q - opt (min (u.regs brT0 - h) Q) + (Q - min (u.regs brT0) Q))
  have hIn0 : InInv sa := ⟨h, le_rfl, by simp, hsa20, rfl, hsa16, hsa17, hsa18, hsaDone,
    fun j hj _ hd ↦ by
      have hj0 : j = 0 := by
        obtain ⟨c, rfl⟩ := hd; cases c with | zero => simp | succ c' => nlinarith
      subst hj0; exact hsaDone.2 0 (Nat.zero_le Q) (dvd_zero _),
    hsaMod, ⟨hsa2C.hzero, hsa2C.hone, hsa2C.htwo⟩, hsaKeep⟩
  obtain ⟨sb, hsb, ⟨qEnd, _, _, hsb0, hsb1, hsb16, _, _, hsbDone2h, hsbDoneLt, hsbMod, hsbC,
      hsbKeep⟩, hstopIn⟩ :=
    ExecWithin.loop_potential (w := width) (cond := .lt brT0 brT1)
      (body := brMonotoneMinStepCode) InInv InPhi
      (fun u ⟨q, hqh, h2h, hu0, hu1, hu16, hu17, hu18, huDone, huLt, huMod, huC, huKeep⟩ hcin ↦ by
        have hqlt : q < Q := by rw [Cond.holds_lt, hu0, hu1] at hcin; exact hcin
        have huHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk u.mem :=
          hHdr.of_keep fun a ha ↦ huMod a (by
            simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brOptBase]; omega)
        have huPos : BrBlockPosInv hdrBase vTop vBot wBlk p u.mem :=
          ⟨fun z hz ↦ (huMod _ (by
              simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPos1Base,
                brOptBase]; omega)).trans (hPos.hpos1 z hz),
           fun z hz ↦ (huMod _ (by
              simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPos2Base,
                brOptBase]; omega)).trans (hPos.hpos2 z hz)⟩
        obtain ⟨u', hu', hu'0, hu'1, hu'17, hu'18, hu'opt, hu'keep, hu'C, hu'Keep⟩ :=
          exec_brMonotoneMinStep hpB hpBot hBotB hKB hBK hqh hqlt h2h huC
            ((huKeep brWork (by decide)).trans hW) hu0 hu1 hu17 hu18 huHdr huPos huDone hFit
        change ExecWithin width brMonotoneMinStepCode u u'
          (32 * (opt (min (q + h) Q) - opt (q - h)) + 64) at hu'
        change u'.mem (brOptBase hdrBase B + q) = opt q at hu'opt
        change ∀ a, a ≠ brOptBase hdrBase B + q → a ≠ hdrBase + 18 → u'.mem a = u.mem a at hu'keep
        have hu'Done : MonDone vTop vBot wBlk p Q (2 * h) (brOptBase hdrBase B) u'.mem := by
          refine ⟨(hu'keep _ (by omega) (by unfold brOptBase; omega)).trans huDone.1,
            fun j hj hd ↦ ?_⟩
          have hjneq : j ≠ q := by
            intro heq; subst heq; obtain ⟨c1, hc1⟩ := h2h; obtain ⟨c2, hc2⟩ := hd
            have hj' : j = 2 * h * c1 + h := by clear * - hc1 hqh; omega
            have hm : h * (2 * c2) = h * (2 * c1 + 1) := by clear * - hc2 hj'; linarith
            have := Nat.eq_of_mul_eq_mul_left (by clear * - hh1; omega) hm
            clear * - this; omega
          exact (hu'keep _ (by omega) (by unfold brOptBase; omega)).trans (huDone.2 j hj hd)
        have hu'Lt : ∀ j < q + 2 * h, j ≤ Q → h ∣ j →
            u'.mem (brOptBase hdrBase B + j) = opt j := fun j hj1 hj2 hd ↦ by
          by_cases hjq : j = q
          · subst hjq; exact hu'opt
          · rw [hu'keep _ (by omega) (by unfold brOptBase; omega)]
            by_cases hjlt : j < q
            · exact huLt j hjlt hj2 hd
            · have hjeq : j = q + h := by
                obtain ⟨c, rfl⟩ := hd; obtain ⟨r, hr⟩ := h2h
                have hq' : q = 2 * h * r + h := by clear * - hr hqh; omega
                have hqeq : q = (2 * r + 1) * h := by rw [hq']; ring
                have hgt : q < h * c := by clear * - hjq hjlt; omega
                have h1 : 2 * r + 1 < c ∧ c < 2 * r + 3 :=
                  ⟨by clear * - hqeq hgt hh1; nlinarith, by clear * - hqeq hj1 hh1; nlinarith⟩
                have h2 : c = 2 * r + 2 := by clear * - h1; omega
                rw [h2, hqeq]; ring
              subst hjeq; obtain ⟨r, hr⟩ := h2h
              have hq' : q = 2 * h * r + h := by clear * - hr hqh; omega
              exact huDone.2 (q + h) hj2 ⟨r + 1, by rw [hq']; ring⟩
        have hu'Mod : Modifies S_mod s.mem u'.mem := fun a ha ↦ by
          rw [hu'keep a
            (fun h' ↦ ha (Finset.mem_union_right _
              (by rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega)))
            (fun h' ↦ ha (Finset.mem_union_left _
              (by rw [h']; simp only [Block.mem_footprint, Block.Owns]; omega)))]
          exact huMod a ha
        have hu'16 : u'.mem (hdrBase + 16) = t :=
          (hu'keep _ (by unfold brOptBase; clear * -; omega) (by clear * -; omega)).trans hu16
        have h2h' : 2 * h ∣ q + 2 * h - h := by
          obtain ⟨r, hr⟩ := h2h; have hq' : q = 2 * h * r + h := by clear * - hr hqh; omega
          exact ⟨r + 1, by rw [show q + 2 * h - h = q + h by clear * -; omega, hq']; ring⟩
        have hPotDrop : 32 * (opt (min (q + h) Q) - opt (q - h)) + 64 + 2 + InPhi u' ≤
            InPhi u := by
          dsimp only [InPhi]; rw [hu0, hu'0, show q + 2 * h - h = q + h by clear * -; omega]
          have hqm : q - h ≤ Q := (Nat.sub_le q h).trans (Nat.le_of_lt hqlt)
          rw [Nat.min_eq_left hqm, Nat.min_eq_left (Nat.le_of_lt hqlt)]
          have ho1 : opt (q - h) ≤ opt (min (q + h) Q) :=
            hopt_mono _ _ (le_min ((Nat.sub_le q h).trans (Nat.le_add_right q h)) hqm)
              (Nat.min_le_right _ _)
          have ho2 : opt (min (q + h) Q) ≤ opt Q :=
            hopt_mono _ _ (Nat.min_le_right _ _) le_rfl
          have hq_adv : q + 1 ≤ min (q + 2 * h) Q :=
            le_min (by clear * - hh1; omega) (Nat.succ_le_of_lt hqlt)
          clear * - ho1 ho2 hq_adv hqlt; omega
        exact ⟨u', 32 * (opt (min (q + h) Q) - opt (q - h)) + 64, hu',
          ⟨q + 2 * h, by clear * - hqh; omega, h2h', hu'0, hu'1, hu'16, hu'17, hu'18, hu'Done,
            hu'Lt, hu'Mod, hu'C, fun r hr ↦ (hu'Keep r hr).trans (huKeep r hr)⟩, hPotDrop⟩) hIn0
  have hqEndGe : Q ≤ qEnd := by rw [Cond.holds_lt, hsb0, hsb1] at hstopIn; omega
  have hDone_t : MonDone vTop vBot wBlk p Q h (brOptBase hdrBase B) sb.mem :=
    ⟨hsbDone2h.1, fun j hj hd ↦ by
      by_cases hjQ : j = Q
      · subst hjQ; exact hsbDone2h.1
      · exact hsbDoneLt j (by omega) hj hd⟩
  let sc : Data 30 := (((sb.set brT4 16).set brT4 (hdrBase + 16)).set brT0 t)
  have hsc : ExecWithin (B := .standard) width
      (ram[ brT4 ← #16; brT4 ← brWork + brT4; brT0 ← *brT4 ]) sb sc 3 := by
    wram_exec [hsbKeep brWork (by decide), hW, hsb16]
  have hInPhi0 : InPhi sa ≤ 198 * B := by
    dsimp only [InPhi]
    rw [show sa.regs brT0 = h from hsa20, Nat.sub_self, Nat.min_eq_left (Nat.zero_le Q)]
    have h1 : opt Q ≤ 2 * B := by have := (hopt_spec Q le_rfl).2; omega
    have h2 : Q - min h Q ≤ Q := Nat.sub_le _ _
    have h3 : opt Q - opt 0 ≤ opt Q := Nat.sub_le _ _
    clear * - h1 h2 h3 hQleB; omega
  have hExec : ExecWithin width brMonotoneMinLevelCode s sc
      (4 + (5 + (7 + (3 + (InPhi sa + 2 + 3))))) :=
    hsa0.seq (hsa1.seq (hsa2.seq (hsa3.seq (hsb.seq hsc))))
  refine ⟨sc, hExec.mono (by clear * - hInPhi0; omega), rfl, hsb16, hDone_t, hsbMod,
    ⟨hsbC.hzero, hsbC.hone, hsbC.htwo⟩, fun r hr ↦ ?_⟩
  dsimp only [sc]; repeat rw [set_regs_hi hr (by decide)]
  exact hsbKeep r hr

/-- Exact `O(B * (Nat.log 2 B + 1))` execution certificate for `brMonotoneMinCode`. -/
public theorem exec_brMonotoneMin {hdrBase vBotBase wBlkBase p width : ℕ}
    {vTop vBot wBlk : List ℕ} {x : Data 30}
    (hpB : p ≤ vTop.length) (hpBot : p ≤ vBot.length)
    (hBotB : vBot.length ≤ vTop.length) (hBK : vTop.length ≤ wBlk.length)
    (hKB : wBlk.length ≤ 2 * vTop.length)
    (hC : BrConstEnv x) (hW : x.regs brWork = hdrBase)
    (hHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk x.mem)
    (hPos : BrBlockPosInv hdrBase vTop vBot wBlk p x.mem)
    (hPow : ∀ t ≤ Nat.log 2 (wBlk.length - vTop.length),
      x.mem (brPowBase hdrBase vTop.length + t) = 2 ^ t)
    (hFit : Fits width (hdrBase + brBlockWorkSize vTop.length + 8)) :
    let B := vTop.length
    let Q := wBlk.length - B
    ∃ y, ExecWithin width brMonotoneMinCode x y
        ((Nat.log 2 B + 1) * (200 * B + 30) + 64 * B + 80) ∧
      (∀ q ≤ Q, y.mem (brOptBase hdrBase B + q) =
        leftmostMin (blockF vTop vBot wBlk p q) q (q + B)) ∧
      Modifies ((Block.mk (hdrBase + 16) 3).footprint ∪
        (Block.mk (brOptBase hdrBase B) (Q + 1)).footprint) x.mem y.mem ∧
      BrConstEnv y ∧ (∀ r : Fin 30, 18 ≤ r.1 → y.regs r = x.regs r) := by
  set B := vTop.length; set K := wBlk.length; set Q := K - B
  set opt : ℕ → ℕ := fun u ↦ leftmostMin (blockF vTop vBot wBlk p u) u (u + B)
  set S_mod := (Block.mk (hdrBase + 16) 3).footprint ∪
    (Block.mk (brOptBase hdrBase B) (Q + 1)).footprint
  have hQleB : Q ≤ B := by omega
  have hlogQ_le : Nat.log 2 Q ≤ Nat.log 2 B := Nat.log_mono_right hQleB
  have hFB : Fits width B := hFit.of_le (by unfold brBlockWorkSize; omega)
  let s0 : Data 30 := (((x.set brC 0).set brD 0).set brE B)
  have hs0 : ExecWithin (B := .standard) width (ram[ brC ← #0; brD ← #0; brE ← *brWork ]) x s0 3 :=
    by wram_exec [hW, hHdr.h0]
  have hs0Keep : ∀ r : Fin 30, 18 ≤ r.1 → s0.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s0]; repeat rw [set_regs_hi hr (by decide)]
  obtain ⟨s1, hs1, hs1G, hs1mem, hs1C, hs1Keep⟩ := exec_brDeltaScan (x := s0) hpB hpBot hBotB hKB
    (by omega) le_rfl (Nat.zero_le B) (by omega) ⟨hC.hzero, hC.hone, hC.htwo⟩
    ((hs0Keep brWork (by decide)).trans hW) rfl rfl rfl hHdr hPos hFit
  have hs1mem' : s1.mem = x.mem := hs1mem
  have hF10 : Fits width 10 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh10 : Fits width (hdrBase + 10) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFoptB : Fits width (brOptBase hdrBase B) :=
    hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
  have hF3 : Fits width 3 := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFh3 : Fits width (hdrBase + 3) := hFit.of_le (by unfold brBlockWorkSize; omega)
  have hFQ : Fits width Q := hFit.of_le (by unfold brBlockWorkSize; omega)
  let s2a : Data 30 := ((((s1.set brT4 10).set brT4 (hdrBase + 10)).set brT5
    (brOptBase hdrBase B)).write (brOptBase hdrBase B) (opt 0))
  have hs2a : ExecWithin (B := .standard) width
      (ram[ brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4; *brT5 ← brG ]) s1 s2a 4 := by
    wram_exec [hs1Keep brWork (by decide), hs0Keep brWork (by decide), hW, hs1mem', hHdr.h10,
      show s1.regs brG = opt 0 by simpa [opt] using hs1G]
  have hs2aKeep : ∀ r : Fin 30, 18 ≤ r.1 → s2a.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s2a]; repeat (first | rw [write_regs_eq] | rw [set_regs_hi hr (by decide)])
    exact (hs1Keep r hr).trans (hs0Keep r hr)
  let s2 : Data 30 := (((s2a.set brT4 3).set brT4 (hdrBase + 3)).set brT0 Q)
  have hm3_2 : s2a.mem (hdrBase + 3) = Q := by
    change Function.update s1.mem (brOptBase hdrBase B) (opt 0) (hdrBase + 3) = Q
    rw [Function.update_of_ne (by unfold brOptBase; omega), hs1mem']; exact hHdr.h3
  have hs2b : ExecWithin (B := .standard) width
      (ram[ brT4 ← #3; brT4 ← brWork + brT4; brT0 ← *brT4 ]) s2a s2 3 := by
    wram_exec [hs2aKeep brWork (by decide), hW, hm3_2]
  have hs2Keep : ∀ r : Fin 30, 18 ≤ r.1 → s2.regs r = x.regs r := fun r hr ↦ by
    dsimp only [s2]; repeat rw [set_regs_hi hr (by decide)]
    exact hs2aKeep r hr
  have hs2Mod : Modifies S_mod x.mem s2.mem := fun a ha ↦ by
    change Function.update s1.mem (brOptBase hdrBase B) (opt 0) a = x.mem a
    rw [Function.update_of_ne (fun h ↦ ha (Finset.mem_union_right _
      (by rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))), hs1mem']
  by_cases hQpos : 0 < Q
  · have hcQ : (Cond.lt brZero brT0).Holds s2 := by
      rw [Cond.holds_lt, show s2.regs brZero = 0 from hs1C.hzero, show s2.regs brT0 = Q from rfl]
      exact hQpos
    have hFK : Fits width K := hFit.of_le (by unfold brBlockWorkSize; omega)
    let s3 : Data 30 := ((((s2.set brC Q).set brD Q).set brT4 B).set brE (Q + B))
    have hs3 : ExecWithin (B := .standard) width
        (ram[ brC ← brT0; brD ← brT0; brT4 ← *brWork; brE ← brT0 + brT4 ]) s2 s3 4 := by
      have hm0 : s2.mem hdrBase = B :=
        (hs2Mod hdrBase (by
          simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns,
            brOptBase]; omega)).trans hHdr.h0
      wram_exec [show s2.regs brT0 = Q from rfl, hs2Keep brWork (by decide), hW, hm0]
    have hs3Keep : ∀ r : Fin 30, 18 ≤ r.1 → s3.regs r = x.regs r := fun r hr ↦ by
      dsimp only [s3]; repeat rw [set_regs_hi hr (by decide)]
      exact hs2aKeep r hr
    have hs3Hdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk s3.mem :=
      hHdr.of_keep fun a ha ↦ hs2Mod a (by
        simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brOptBase]; omega)
    have hs3Pos : BrBlockPosInv hdrBase vTop vBot wBlk p s3.mem :=
      ⟨fun z hz ↦ (hs2Mod _ (by
          simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPos1Base,
            brOptBase]; omega)).trans (hPos.hpos1 z hz),
       fun z hz ↦ (hs2Mod _ (by
          simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPos2Base,
            brOptBase]; omega)).trans (hPos.hpos2 z hz)⟩
    obtain ⟨s4, hs4, hs4G, hs4mem, hs4C, hs4Keep⟩ := exec_brDeltaScan (x := s3) hpB hpBot hBotB hKB
      (by omega) le_rfl (Nat.le_add_right Q B) le_rfl ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩
      ((hs3Keep brWork (by decide)).trans hW) rfl rfl rfl hs3Hdr hs3Pos hFit
    have hFoptQ : Fits width (brOptBase hdrBase B + Q) :=
      hFit.of_le (by unfold brOptBase brBlockWorkSize; omega)
    have hF19 : Fits width 19 := hFit.of_le (by unfold brBlockWorkSize; omega)
    have hFh19 : Fits width (hdrBase + 19) := hFit.of_le (by unfold brBlockWorkSize; omega)
    have hlogQ_self : Nat.log 2 Q ≤ Q := Nat.log_le_self 2 Q
    have hFlogQ : Fits width (Nat.log 2 Q) := hFit.of_le (by unfold brBlockWorkSize; omega)
    have hFlogQ1 : Fits width (Nat.log 2 Q + 1) := hFit.of_le (by unfold brBlockWorkSize; omega)
    have hF16 : Fits width 16 := hFit.of_le (by unfold brBlockWorkSize; omega)
    have hFh16 : Fits width (hdrBase + 16) := hFit.of_le (by unfold brBlockWorkSize; omega)
    have hs5a_ex : ∃ s5a, ExecWithin (B := .standard) width (ram[
        brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4;
        brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4;
        brT5 ← brT5 + brT1; *brT5 ← brG ]) s4 s5a 8 ∧
        s5a.mem = Function.update s3.mem (brOptBase hdrBase B + Q) (opt Q) ∧
        BrConstEnv s5a ∧ (∀ r : Fin 30, 18 ≤ r.1 → s5a.regs r = x.regs r) := by
      let s5a : Data 30 := ((((((((s4.set brT4 10).set brT4 (hdrBase + 10)).set brT5
        (brOptBase hdrBase B)).set brT4 3).set brT4 (hdrBase + 3)).set brT1 Q).set brT5
        (brOptBase hdrBase B + Q)).write (brOptBase hdrBase B + Q) (opt Q))
      have hst : ExecWithin (B := .standard) width (ram[
          brT4 ← #10; brT4 ← brWork + brT4; brT5 ← *brT4;
          brT4 ← #3; brT4 ← brWork + brT4; brT1 ← *brT4;
          brT5 ← brT5 + brT1; *brT5 ← brG ]) s4 s5a 8 := by
        wram_exec [hs4Keep brWork (by decide), hs3Keep brWork (by decide), hW, hs4mem,
          hs3Hdr.h10, hs3Hdr.h3, show s4.regs brG = opt Q by simpa [opt] using hs4G]
      refine ⟨s5a, hst, by simp only [s5a, Data.set, Data.write, hs4mem],
        ⟨hs4C.hzero, hs4C.hone, hs4C.htwo⟩, fun r hr ↦ ?_⟩
      dsimp only [s5a]; repeat (first | rw [write_regs_eq] | rw [set_regs_hi hr (by decide)])
      exact (hs4Keep r hr).trans (hs3Keep r hr)
    obtain ⟨s5a, hs5a, hs5amem, hs5aC, hs5aKeep⟩ := hs5a_ex
    have hs5b_ex : ∃ s5, ExecWithin (B := .standard) width (ram[
        brT4 ← #19; brT4 ← brWork + brT4; brT0 ← *brT4; brT0 ← brT0 + brOne;
        brT4 ← #16; brT4 ← brWork + brT4; *brT4 ← brT0 ]) s5a s5 7 ∧
        s5.regs brT0 = Nat.log 2 Q + 1 ∧ s5.mem (hdrBase + 16) = Nat.log 2 Q + 1 ∧
        MonDone vTop vBot wBlk p Q (2 ^ (Nat.log 2 Q + 1)) (brOptBase hdrBase B) s5.mem ∧
        Modifies S_mod x.mem s5.mem ∧ BrConstEnv s5 ∧
        (∀ r : Fin 30, 18 ≤ r.1 → s5.regs r = x.regs r) := by
      let s5 : Data 30 := (((((((s5a.set brT4 19).set brT4 (hdrBase + 19)).set brT0
        (Nat.log 2 Q)).set brT0 (Nat.log 2 Q + 1)).set brT4 16).set brT4 (hdrBase + 16)).write
        (hdrBase + 16) (Nat.log 2 Q + 1))
      have hm19 : s5a.mem (hdrBase + 19) = Nat.log 2 Q := by
        rw [hs5amem, Function.update_of_ne (by unfold brOptBase; omega)]; exact hs3Hdr.h19
      have hst : ExecWithin (B := .standard) width (ram[
          brT4 ← #19; brT4 ← brWork + brT4; brT0 ← *brT4; brT0 ← brT0 + brOne;
          brT4 ← #16; brT4 ← brWork + brT4; *brT4 ← brT0 ]) s5a s5 7 := by
        wram_exec [hs5aKeep brWork (by decide), hW, hm19, hs5aC.hone]
      have hs5mem : s5.mem = Function.update (Function.update s3.mem (brOptBase hdrBase B + Q)
          (opt Q)) (hdrBase + 16) (Nat.log 2 Q + 1) := by
        simp only [s5, Data.set, Data.write, hs5amem]
      refine ⟨s5, hst, rfl, by rw [hs5mem, Function.update_self], ⟨?_, ?_⟩, fun a ha ↦ ?_,
        ⟨hs5aC.hzero, hs5aC.hone, hs5aC.htwo⟩, fun r hr ↦ ?_⟩
      · rw [hs5mem, Function.update_of_ne (by unfold brOptBase; omega), Function.update_self]
      · intro q hq hdvd
        have hlt_pow : Q < 2 ^ (Nat.log 2 Q + 1) := Nat.lt_pow_succ_log_self (by decide) Q
        have hq0 : q = 0 := by
          obtain ⟨c, rfl⟩ := hdvd; cases c with | zero => simp | succ c' => nlinarith
        subst hq0
        rw [hs5mem, Function.update_of_ne (by unfold brOptBase; omega),
          Function.update_of_ne (by omega)]
        change Function.update s1.mem (brOptBase hdrBase B) (opt 0) (brOptBase hdrBase B + 0) = _
        simp [opt, B]
      · rw [hs5mem,
          Function.update_of_ne (fun h ↦ ha (Finset.mem_union_left _
            (by rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega))),
          Function.update_of_ne (fun h ↦ ha (Finset.mem_union_right _
            (by rw [h]; simp only [Block.mem_footprint, Block.Owns]; omega)))]
        exact hs2Mod a ha
      · dsimp only [s5]; repeat (first | rw [write_regs_eq] | rw [set_regs_hi hr (by decide)])
        exact hs5aKeep r hr
    obtain ⟨s5, hs5b, hs5_0, hs5_16, hs5Done, hs5Mod, hs5C, hs5Keep⟩ := hs5b_ex
    let OuterInv (s : Data 30) : Prop :=
      ∃ rem ≤ Nat.log 2 Q + 1, s.regs brT0 = rem ∧ s.mem (hdrBase + 16) = rem ∧
        MonDone vTop vBot wBlk p Q (2 ^ rem) (brOptBase hdrBase B) s.mem ∧
        Modifies S_mod x.mem s.mem ∧ BrConstEnv s ∧ (∀ r : Fin 30, 18 ≤ r.1 → s.regs r = x.regs r)
    let OuterPhi (s : Data 30) : ℕ := s.regs brT0 * (200 * B + 30)
    have hO0 : OuterInv s5 := ⟨Nat.log 2 Q + 1, le_rfl, hs5_0, hs5_16, hs5Done, hs5Mod, hs5C,
      hs5Keep⟩
    obtain ⟨y, hy, ⟨remEnd, _, hy0, _, hyDone, hyMod, hyC, hyKeep⟩, hstopO⟩ :=
      ExecWithin.loop_potential (w := width) (cond := .lt brZero brT0)
        (body := brMonotoneMinLevelCode) OuterInv OuterPhi
        (fun s ⟨rem, hremLe, hs0', _, hsDone, hsMod, hsC, hsKeep⟩ hc ↦ by
          have hremPos : 0 < rem := by rw [Cond.holds_lt, hsC.hzero, hs0'] at hc; exact hc
          have hsHdr : BrBlockHdr hdrBase vBotBase wBlkBase vTop vBot wBlk s.mem :=
            hHdr.of_keep fun a ha ↦ hsMod a (by
              simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns,
                brOptBase]; omega)
          have hsPos : BrBlockPosInv hdrBase vTop vBot wBlk p s.mem :=
            ⟨fun z hz ↦ (hsMod _ (by
                simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPos1Base,
                  brOptBase]; omega)).trans (hPos.hpos1 z hz),
             fun z hz ↦ (hsMod _ (by
                simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPos2Base,
                  brOptBase]; omega)).trans (hPos.hpos2 z hz)⟩
          have hsPow : ∀ t ≤ Nat.log 2 Q, s.mem (brPowBase hdrBase B + t) = 2 ^ t := fun t ht ↦
            (hsMod _ (by
              simp only [S_mod, Finset.mem_union, Block.mem_footprint, Block.Owns, brPowBase,
                brOptBase]
              have := Nat.log_le_self 2 Q; omega)).trans (hPow t ht)
          obtain ⟨sc, hsc, hsc0, hsc16, hscDone, hscMod, hscC, hscKeep⟩ :=
            exec_brMonotoneMinLevel hpB hpBot hBotB hBK hKB hQpos hremPos hremLe hsC
              ((hsKeep brWork (by decide)).trans hW) hs0' hsHdr hsPos hsPow hsDone hFit
          refine ⟨sc, 198 * B + 26, hsc, ⟨rem - 1, by omega, hsc0, hsc16, hscDone,
            fun a ha ↦ (hscMod a ha).trans (hsMod a ha), hscC,
            fun r hr ↦ (hscKeep r hr).trans (hsKeep r hr)⟩, by
              dsimp only [OuterPhi]; rw [hs0', hsc0]
              cases rem with
              | zero => omega
              | succ rem' =>
                simp only [Nat.succ_sub_one, Nat.add_mul, Nat.one_mul]; clear * -; omega⟩) hO0
    have hrem0 : remEnd = 0 := by rw [Cond.holds_lt, hyC.hzero, hy0] at hstopO; omega
    subst hrem0
    have hall : ∀ q ≤ Q, y.mem (brOptBase hdrBase B + q) = opt q := fun q hq ↦
      hyDone.2 q hq (one_dvd q)
    have hT : 3 + (32 * (B - 0) + 18 + (4 + (3 + (4 + (32 * (Q + B - Q) + 18 +
        (8 + (7 + ((Nat.log 2 Q + 1) * (200 * B + 30) + 2)))) + 1)))) ≤
        (Nat.log 2 B + 1) * (200 * B + 30) + 64 * B + 80 := by
      have hmul : (Nat.log 2 Q + 1) * (200 * B + 30) ≤ (Nat.log 2 B + 1) * (200 * B + 30) :=
        Nat.mul_le_mul_right _ (by omega)
      clear * - hmul; omega
    have hExec : ExecWithin width brMonotoneMinCode x y
        (3 + (32 * (B - 0) + 18 + (4 + (3 + (4 + (32 * (Q + B - Q) + 18 +
          (8 + (7 + (OuterPhi s5 + 2)))) + 1))))) :=
      hs0.seq (hs1.seq (hs2a.seq (hs2b.seq (ExecWithin.branch_pos hcQ (hs3.seq (hs4.seq
        (hs5a.seq (hs5b.seq hy))))))))
    have hOP5 : OuterPhi s5 = (Nat.log 2 Q + 1) * (200 * B + 30) := by
      dsimp only [OuterPhi]; rw [hs5_0]
    rw [hOP5] at hExec
    exact ⟨y, hExec.mono hT, hall, hyMod, hyC, hyKeep⟩
  · have hcQ : ¬(Cond.lt brZero brT0).Holds s2 := by
      rw [Cond.holds_lt, show s2.regs brZero = 0 from hs1C.hzero, show s2.regs brT0 = Q from rfl]
      exact hQpos
    have hQ0 : Q = 0 := by omega
    let y : Data 30 := s2.set brT4 0
    have hnop : ExecWithin (B := .standard) width (ram[ brT4 ← brZero ]) s2 y 1 := by
      wram_exec [show s2.regs brZero = 0 from hs1C.hzero]
    have hT : 3 + (32 * (B - 0) + 18 + (4 + (3 + (1 + 2)))) ≤
        (Nat.log 2 B + 1) * (200 * B + 30) + 64 * B + 80 := by clear * -; omega
    refine ⟨y, (hs0.seq (hs1.seq (hs2a.seq (hs2b.seq (ExecWithin.branch_neg hcQ hnop))))).mono hT,
      fun q hq ↦ ?_, hs2Mod, ⟨hs1C.hzero, hs1C.hone, hs1C.htwo⟩,
      fun r hr ↦ by dsimp only [y]; rw [set_regs_hi hr (by decide)]; exact hs2Keep r hr⟩
    have hq0 : q = 0 := by omega
    subst hq0
    change Function.update s1.mem (brOptBase hdrBase B) (opt 0) (brOptBase hdrBase B + 0) = opt 0
    simp

end Papers.arxiv_2304_05270
