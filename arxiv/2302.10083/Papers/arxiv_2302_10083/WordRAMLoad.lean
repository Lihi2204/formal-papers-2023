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

public import Papers.arxiv_2302_10083.WordRAMSetup
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM DenseQMC Phase 1: Input Unpacking and Block Expansion

Defines and verifies Phase 1 (`loadCode`) of the uniform Word-RAM DenseQMC program (Theorem 2,
`main.tex:830-832`): streams the `2^(n - h)` contiguous `2^h`-bit truth-table slices from the
densely packed `w`-bit input array (`encodeTruthTable w n f`), expands each slice into its
`3^h`-bit base-3 block in `O(h)` instructions (`expandBlockCode`), converts its binary index to
base-3 in `O(n - h)` instructions (`binToTernCode`), and stores it at
`dataBase + binToTern (n - h) a`.

## Main definitions

* `expandBlockCode`, `binToTernCode`, `extractSliceCrossCode`, `extractSliceSameCode`,
  `extractSliceCode`, `loadInitCode`, `loadCode`.

## Main results

* `loadCode_execBounded`: frontier-bounded correctness and `O(2^(n - h) * n)` step bound for
  Phase 1, initializing the exact two-layer state `boolToTwoLayer hh (supportIndicator fRot)`.
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.WordRAM

/-! ### Phase 1: `loadCode` (slice extraction, `expandBlockCode`, `binToTernCode`) -/

/-- Register-only `O(h)`-step expansion of a `2^h`-bit slice in `rS6` into a `3^h`-bit base-3
block in `rS6` (matching `expandBlock h`). Preserves all persistent registers and `rS0..rS3`. -/
def expandBlockCode : Code .standard 28 :=
  ram[
    rS4 ← rH - rOne;
    rS5 ← rPow2h >>> rOne;
    rS7 ← rPow3h / rThree;
    rS8 ← #1;
    while rZero < rS4 do [
      rS11 ← rOne <<< rS5;
      rS11 ← rS11 - rOne;
      rS11 ← rS11 <<< rS5;
      rS9 ← rS8 * rS11;
      rS10 ← rS6 &&& rS9;
      rS6 ← rS6 ^^^ rS10;
      rS11 ← rS7 - rS5;
      rS10 ← rS10 <<< rS11;
      rS6 ← rS6 ||| rS10;
      rS10 ← rS8 <<< rS7;
      rS8 ← rS8 + rS10;
      rS5 ← rS5 >>> rOne;
      rS7 ← rS7 / rThree;
      rS4 ← rS4 - rOne
    ]
  ]

/-- Register-only `O(m)`-step binary-to-ternary index conversion computing `rS7 := binToTern m a`
from `a = rS0`. Preserves all persistent registers and `rS0..rS3, rS6`. -/
def binToTernCode : Code .standard 28 :=
  ram[
    rS4 ← rS0;
    rS5 ← #1;
    rS7 ← #0;
    rS8 ← #0;
    while rS8 < rM do [
      rS9 ← rS4 &&& rOne;
      rS11 ← rS9 * rS5;
      rS7 ← rS7 + rS11;
      rS4 ← rS4 >>> rOne;
      rS5 ← rS5 * rThree;
      rS8 ← rS8 + rOne
    ]
  ]

/-- Register-only combining step when a `2^h`-bit slice crosses a `w`-bit word boundary. -/
def extractSliceCrossCode : Code .standard 28 :=
  ram[
    rS8 ← rPow2h - rS4;
    rS9 ← rOne <<< rS8;
    rS9 ← rS9 - rOne;
    rS10 ← rS7 &&& rS9;
    rS10 ← rS10 <<< rS4;
    rS6 ← rS5 ||| rS10;
    rS2 ← rS8
  ]

/-- Register-only extraction step when a `2^h`-bit slice lies inside a single `w`-bit word. -/
def extractSliceSameCode : Code .standard 28 :=
  ram[
    rS6 ← rS5 &&& rS3;
    if rPow2h < rS4 then [
      rS2 ← rS2 + rPow2h
    ] else [
      rS1 ← rS1 + rOne;
      rS2 ← #0
    ]
  ]

/-- Extract the next `2^h`-bit truth-table slice from the packed `w`-bit input array into `rS6`
and advance `(rS1, rS2) = (wordIdx, bitOff)` by `2^h` bits. -/
def extractSliceCode : Code .standard 28 :=
  ram[
    rS4 ← rW - rS2;
    rS5 ← *rS1;
    rS5 ← rS5 >>> rS2;
    if rS4 < rPow2h then [
      rS1 ← rS1 + rOne;
      rS7 ← *rS1;
      ⟪extractSliceCrossCode⟫
    ] else [
      ⟪extractSliceSameCode⟫
    ]
  ]

/-- Register-only initialization for Phase 1 (`loadCode`). -/
def loadInitCode : Code .standard 28 :=
  ram[
    rS0 ← #0;
    rS1 ← #2;
    rS2 ← #0;
    rS3 ← rOne <<< rPow2h;
    rS3 ← rS3 - rOne
  ]

/-- **Phase 1 (`loadCode`)**: unpacks the `2^m` truth-table slices, expands each to `3^h` bits,
and writes it to `mem[dataBase + binToTern m a]`. -/
def loadCode : Code .standard 28 :=
  ram[
    ⟪loadInitCode⟫;
    while rS0 < rNumBin do [
      ⟪extractSliceCode⟫;
      ⟪expandBlockCode⟫;
      ⟪binToTernCode⟫;
      rS10 ← rDataBase + rS7;
      *rS10 ← rS6;
      rS0 ← rS0 + rOne
    ]
  ]

private theorem expandBlockCode_execWithin {w n : ℕ} (hw : 3 ≤ w) (x : Data 28)
    (hp : ParamsHold w n x) (hv : x.regs rS6 < 2 ^ (2 ^ min n (Nat.log 3 w))) :
    ∃ y, ExecWithin w expandBlockCode x y (16 * min n (Nat.log 3 w) + 6) ∧
      y.mem = x.mem ∧
      y.regs rS6 = expandBlock (min n (Nat.log 3 w)) (x.regs rS6) ∧
      (∀ i : Fin 28, i.val < 19 → y.regs i = x.regs i) := by
  set h := min n (Nat.log 3 w)
  set v0 := x.regs rS6
  have h3h_le : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have hfit1 : Fits w 1 := fits_one (by omega)
  have hfitW : Fits w w := fits_self w
  have hfit_h1 : Fits w (h - 1) := hfitW.of_le (by
    have : h < 3 ^ h := Nat.lt_pow_self (by decide : 1 < 3); omega)
  have hfit_p2 : Fits w (2 ^ h >>> 1) := hfitW.of_le (by
    rw [Nat.shiftRight_one]
    have h23 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by decide) h
    exact (Nat.div_le_self _ _).trans (h23.trans h3h_le))
  have hfit_p3 : Fits w (3 ^ h / 3) := hfitW.of_le ((Nat.div_le_self _ _).trans h3h_le)
  unfold expandBlockCode
  wram_exec [hp.zero, hp.one, hp.three, hp.hReg, hp.pow2h, hp.pow3h]
  let g : Cslib.BitString h → Bool := fun z ↦ v0.testBit (bitStringToNat z)
  have hv0_bits (j : ℕ) :
      v0.testBit j = decide (∃ z : Cslib.BitString h, mixedPos h z = j ∧ g z = true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mixedPos_full, g]
    constructor
    · intro hj
      have hjlt : j < 2 ^ h := by
        by_contra hge
        have h0 := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (not_lt.mp hge)))
        rw [hj] at h0
        exact Bool.noConfusion h0
      refine ⟨natToBitString h j, bitStringToNat_natToBitString hjlt, ?_⟩
      rwa [bitStringToNat_natToBitString hjlt]
    · rintro ⟨z, rfl, hbit⟩; exact hbit
  let I (y : Data 28) : Prop :=
    y.mem = x.mem ∧
    (∀ i : Fin 28, i.val < 19 → y.regs i = x.regs i) ∧
    (h = 0 → y.regs rS4 = 0 ∧ y.regs rS6 = v0) ∧
    (1 ≤ h → y.regs rS4 ≤ h - 1 ∧
      y.regs rS5 = 2 ^ y.regs rS4 ∧
      y.regs rS7 = 3 ^ y.regs rS4 ∧
      y.regs rS8 = expandPoly h (y.regs rS4 + 1) ∧
      expandBlockAux h (y.regs rS4 + 1) (y.regs rS6) = expandBlock h v0 ∧
      (∀ j, (y.regs rS6).testBit j =
        decide (∃ z : Cslib.BitString h, mixedPos (y.regs rS4 + 1) z = j ∧ g z = true)))
  have hbody (y : Data 28) (hy : I y) (hc : (Cond.lt rZero rS4).Holds y) :
      ∃ z, ExecWithin w
        ram[rS11 ← rOne <<< rS5; rS11 ← rS11 - rOne; rS11 ← rS11 <<< rS5;
            rS9 ← rS8 * rS11; rS10 ← rS6 &&& rS9; rS6 ← rS6 ^^^ rS10;
            rS11 ← rS7 - rS5; rS10 ← rS10 <<< rS11; rS6 ← rS6 ||| rS10;
            rS10 ← rS8 <<< rS7; rS8 ← rS8 + rS10;
            rS5 ← rS5 >>> rOne; rS7 ← rS7 / rThree; rS4 ← rS4 - rOne] y z 14 ∧
        I z ∧ z.regs rS4 < y.regs rS4 := by
    obtain ⟨hym, hyf, hy0, hy1h⟩ := hy
    have hyZ : y.regs rZero = 0 := (hyf rZero (by decide)).trans hp.zero
    have hy1 : y.regs rOne = 1 := (hyf rOne (by decide)).trans hp.one
    have hy3 : y.regs rThree = 3 := (hyf rThree (by decide)).trans hp.three
    have hr_pos : 0 < y.regs rS4 := by simpa only [Cond.holds_lt, hyZ] using hc
    have hh_pos : 1 ≤ h := by
      by_contra hnot
      have hh0 : h = 0 := by omega
      have := (hy0 hh0).1
      omega
    obtain ⟨hr_le, hy5, hy7, hy8, hy_aux, hy_bits⟩ := hy1h hh_pos
    set r := y.regs rS4
    have hr_lt : r < h := by omega
    have hfit_2r_lt : 2 ^ r < 3 ^ h :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hr_lt) (Nat.pow_le_pow_left (by decide) h)
    have hfit_sh1 : Fits w (1 <<< 2 ^ r) := by
      rw [fits_iff, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hfit_sub1 : Fits w ((1 <<< 2 ^ r) - 1) := hfit_sh1.of_le (Nat.sub_le _ _)
    have hfit_m : Fits w (((1 <<< 2 ^ r) - 1) <<< 2 ^ r) := by
      rw [fits_iff, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
      have hle : (2 ^ (2 ^ r) - 1) * 2 ^ (2 ^ r) < 2 ^ (2 ^ (r + 1)) := by
        have hpos : 0 < 2 ^ (2 ^ r) := by positivity
        have heq : 2 ^ (2 ^ r) * 2 ^ (2 ^ r) = 2 ^ (2 ^ (r + 1)) := by
          rw [← pow_add, pow_succ']; congr 1; ring
        have hsub : (2 ^ (2 ^ r) - 1) * 2 ^ (2 ^ r) + 2 ^ (2 ^ r) = 2 ^ (2 ^ (r + 1)) := by
          rw [Nat.sub_mul, one_mul, heq]
          exact Nat.sub_add_cancel (by rw [← heq]; exact Nat.le_mul_of_pos_left _ hpos)
        omega
      have h23 : 2 ^ (r + 1) ≤ 3 ^ h :=
        (Nat.pow_le_pow_right (by decide) (by omega : r + 1 ≤ h)).trans
          (Nat.pow_le_pow_left (by decide) h)
      exact hle.trans_le (Nat.pow_le_pow_right (by decide) (h23.trans h3h_le))
    have hfit_nu : Fits w (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r)) := by
      rw [fits_iff]
      exact (expandMask_lt hr_lt).trans_le (Nat.pow_le_pow_right (by decide) h3h_le)
    have hv_lt : y.regs rS6 < 2 ^ (3 ^ h) := by
      refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
      rw [hy_bits j, decide_eq_false_iff_not]
      rintro ⟨z, rfl, _⟩
      have := mixedPos_lt (by omega : r + 1 ≤ h) z
      omega
    have hfit_v : Fits w (y.regs rS6) := by
      rw [fits_iff]; exact hv_lt.trans_le (Nat.pow_le_pow_right (by decide) h3h_le)
    have hfit_masked : Fits w (y.regs rS6 &&&
        (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r))) :=
      hfit_v.of_le Nat.and_le_left
    have hfit_xor : Fits w (y.regs rS6 ^^^ (y.regs rS6 &&&
        (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r)))) := by
      rw [fits_iff]
      exact (xor_and_lt hv_lt).trans_le (Nat.pow_le_pow_right (by decide) h3h_le)
    have hfit_shdiff : Fits w (3 ^ r - 2 ^ r) := hfitW.of_le (by
      have : 3 ^ r ≤ 3 ^ h := Nat.pow_le_pow_right (by decide) (le_of_lt hr_lt); omega)
    have hstep_lt : expandBlockStep h r (y.regs rS6) < 2 ^ (3 ^ h) :=
      expandBlockStep_lt hr_lt g (y.regs rS6) hy_bits
    have hfit_step : Fits w (expandBlockStep h r (y.regs rS6)) := by
      rw [fits_iff]; exact hstep_lt.trans_le (Nat.pow_le_pow_right (by decide) h3h_le)
    have hfit_shifted : Fits w ((y.regs rS6 &&&
        (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r))) <<< (3 ^ r - 2 ^ r)) := by
      rw [fits_iff]
      exact (expandBlockStep_shifted_lt hr_lt g (y.regs rS6) hy_bits).trans_le
        (Nat.pow_le_pow_right (by decide) h3h_le)
    have hpoly_eq : expandPoly h (r + 1) + (expandPoly h (r + 1) <<< 3 ^ r) = expandPoly h r :=
      (expandPoly_step hr_lt).symm
    have hfit_poly : Fits w (expandPoly h r) := by
      rw [fits_iff]
      exact (expandPoly_lt (le_of_lt hr_lt)).trans_le (Nat.pow_le_pow_right (by decide) h3h_le)
    have hfit_pshift : Fits w (expandPoly h (r + 1) <<< 3 ^ r) :=
      hfit_poly.of_le (by rw [← hpoly_eq]; exact Nat.le_add_left _ _)
    have hfit_p2_next : Fits w (2 ^ r >>> 1) := hfitW.of_le (by
      rw [Nat.shiftRight_one]
      exact (Nat.div_le_self _ _).trans (le_of_lt (hfit_2r_lt.trans_le h3h_le)))
    have hfit_p3_next : Fits w (3 ^ r / 3) := hfitW.of_le (by
      exact (Nat.div_le_self _ _).trans
        ((Nat.pow_le_pow_right (by decide) (le_of_lt hr_lt)).trans h3h_le))
    have hfit_r1 : Fits w (r - 1) := hfitW.of_le (by
      have : r < 3 ^ h := lt_trans hr_lt (Nat.lt_pow_self (by decide : 1 < 3)); omega)
    have hfit_or_step : Fits w ((y.regs rS6 ^^^ (y.regs rS6 &&&
        (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r)))) |||
        ((y.regs rS6 &&& (expandPoly h (r + 1) * (((1 <<< 2 ^ r) - 1) <<< 2 ^ r))) <<<
          (3 ^ r - 2 ^ r))) := hfit_step
    wram_exec [hy1, hy3, hy5, hy7, hy8]
    refine ⟨⟨hym, fun i hi ↦ ?_, fun hh0 ↦ by omega, fun _ ↦ ?_⟩, ?_⟩
    · have hi4 : i ≠ rS4 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi5 : i ≠ rS5 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi6 : i ≠ rS6 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi7 : i ≠ rS7 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi8 : i ≠ rS8 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi9 : i ≠ rS9 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi10 : i ≠ rS10 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi11 : i ≠ rS11 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      wram_simp [hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hyf i hi]
    · wram_simp
      have hr_eq : r - 1 + 1 = r := by omega
      have h2_div : 2 ^ r >>> 1 = 2 ^ (r - 1) := by
        rw [Nat.shiftRight_one, show r = (r - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      have h3_div : 3 ^ r / 3 = 3 ^ (r - 1) := by
        rw [show r = (r - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_cancel _ (by decide)
      refine ⟨by omega, h2_div, h3_div, by rw [hpoly_eq, hr_eq], ?_, ?_⟩
      · rw [hr_eq]
        change expandBlockAux h r (expandBlockStep h r (y.regs rS6)) = expandBlock h v0
        exact hy_aux
      · rw [hr_eq]
        intro j
        exact testBit_expandBlockStep hr_lt g (y.regs rS6) hy_bits j
    · wram_simp; omega
  refine WP.of_spec (ExecWithin.loop_invariant (T := 14) I (fun y ↦ y.regs rS4) hbody ?_) ?_
  · refine ⟨rfl, fun i hi ↦ by
      have hi4 : i ≠ rS4 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi5 : i ≠ rS5 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi7 : i ≠ rS7 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have hi8 : i ≠ rS8 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      wram_simp [hi4, hi5, hi7, hi8],
      fun hh0 ↦ by wram_simp [v0]; rw [show min n (Nat.log 3 w) = h from rfl, hh0],
      fun hh1 ↦ ?_⟩
    wram_simp
    have hh_eq : h - 1 + 1 = h := by omega
    have h2_div : 2 ^ h >>> 1 = 2 ^ (h - 1) := by
      rw [Nat.shiftRight_one, show h = (h - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    have h3_div : 3 ^ h / 3 = 3 ^ (h - 1) := by
      rw [show h = (h - 1) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    refine ⟨le_refl _, h2_div, h3_div, ?_, ?_, ?_⟩
    · rw [hh_eq, expandPoly_of_ge (le_refl h)]
    · rw [hh_eq]; rfl
    · rw [hh_eq]; exact hv0_bits
  · rintro y ⟨⟨hym, hyf, hy0, hy1h⟩, hstop⟩
    have hyZ : y.regs rZero = 0 := (hyf rZero (by decide)).trans hp.zero
    have hr0 : y.regs rS4 = 0 := by simp only [Cond.holds_lt, hyZ, not_lt] at hstop; omega
    refine ⟨by wram_simp; omega, hym, ?_, hyf⟩
    by_cases hh0 : h = 0
    · obtain ⟨_, hv_eq⟩ := hy0 hh0
      rw [hv_eq, hh0]; rfl
    · obtain ⟨_, _, _, _, hy_aux, _⟩ := hy1h (by omega)
      rw [hr0] at hy_aux
      simpa only [expandBlockAux_succ, expandBlockAux_zero, expandBlockStep_zero] using hy_aux

private theorem binToTernCode_execWithin {w n : ℕ} (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) (x : Data 28) (hp : ParamsHold w n x)
    (ha : Fits w (x.regs rS0)) :
    ∃ y, ExecWithin w binToTernCode x y (8 * (n - min n (Nat.log 3 w)) + 6) ∧
      y.mem = x.mem ∧
      y.regs rS7 = binToTern (n - min n (Nat.log 3 w)) (x.regs rS0) ∧
      (∀ i : Fin 28, (i.val < 19 ∨ i = rS6) → y.regs i = x.regs i) := by
  set m := n - min n (Nat.log 3 w)
  set a := x.regs rS0
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := fits_one (by omega)
  have hfit3m : Fits w (3 ^ m) := hfit.of_le (pow_three_le_storageBound w n)
  have hfitM : Fits w m := hfit3m.of_le (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
  unfold binToTernCode
  wram_exec [hp.one, hp.three, hp.mReg]
  let P (k : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧
    y.regs rM = m ∧
    y.regs rOne = 1 ∧
    y.regs rThree = 3 ∧
    y.regs rS4 = a >>> k ∧
    y.regs rS5 = 3 ^ k ∧
    y.regs rS7 = binToTern k a ∧
    (∀ i : Fin 28, (i.val < 19 ∨ i = rS6) → y.regs i = x.regs i)
  refine WP.of_spec (ExecWithin.loop_count (index := rS8) (limit := rM) (N := m) (T := 6) P
    (fun y hy ↦ hy.2.1) ?_ (by wram_simp; exact Nat.zero_le _) ?_) ?_
  · intro y hy hlt
    obtain ⟨hym, hyM, hy1, hy3, hy4, hy5, hy7, hyf⟩ := hy
    set k := y.regs rS8
    have hbit_eq : (a >>> k) &&& 1 = if a.testBit k then 1 else 0 := by
      have h1 : (a >>> k) &&& 1 = (a >>> k) % 2 := by simp [Nat.and_one_is_mod]
      rw [h1, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
      have hmod : (a >>> k) % 2 = 0 ∨ (a >>> k) % 2 = 1 := by omega
      rcases hmod with h | h <;> simp [h]
    have hfit_bit : Fits w ((a >>> k) &&& 1) := hfit1.of_le (by rw [hbit_eq]; split_ifs <;> omega)
    have hfit_addend : Fits w (((a >>> k) &&& 1) * 3 ^ k) :=
      hfit3m.of_le (by
        rw [hbit_eq]
        have hle : 3 ^ k ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
        split_ifs <;> omega)
    have htern_step : binToTern k a + ((a >>> k) &&& 1) * 3 ^ k = binToTern (k + 1) a := by
      rw [binToTern_succ, hbit_eq]
      split_ifs <;> simp
    have hfit_tern : Fits w (binToTern k a + ((a >>> k) &&& 1) * 3 ^ k) :=
      hfit3m.of_le (by
        rw [htern_step]
        exact (le_of_lt (binToTern_lt (k + 1) a)).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
    have hfit_shr : Fits w ((a >>> k) >>> 1) :=
      ha.of_le (by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    have hfit_p3 : Fits w (3 ^ k * 3) :=
      hfit3m.of_le (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hfit_k1 : Fits w (k + 1) := hfitM.of_le (by omega)
    wram_exec [hy1, hy3, hy4, hy5, hy7]
    refine ⟨⟨hym, by wram_simp [hyM], by wram_simp [hy1], by wram_simp [hy3],
      by wram_simp [Nat.shiftRight_add], by wram_simp [pow_succ],
      by wram_simp [htern_step], fun i hi ↦ ?_⟩, by wram_simp [k]⟩
    have hi4 : i ≠ rS4 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi5 : i ≠ rS5 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi7 : i ≠ rS7 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi8 : i ≠ rS8 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi9 : i ≠ rS9 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi11 : i ≠ rS11 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    wram_simp [hi4, hi5, hi7, hi8, hi9, hi11, hyf i hi]
  · refine ⟨rfl, by wram_simp [hp.mReg]; rfl, by wram_simp [hp.one], by wram_simp [hp.three],
      by wram_simp [a]; rfl, by wram_simp; rfl, by wram_simp; rfl, fun i hi ↦ ?_⟩
    have hi4 : i ≠ rS4 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi5 : i ≠ rS5 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi7 : i ≠ rS7 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    have hi8 : i ≠ rS8 := fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
    wram_simp [hi4, hi5, hi7, hi8]
  · rintro y ⟨⟨hym, _, _, _, _, _, hy7, hyf⟩, _⟩
    exact ⟨by wram_simp; omega, hym, hy7, hyf⟩

private theorem testBit_pow_two_sub_one (k j : ℕ) :
    (2 ^ k - 1).testBit j = decide (j < k) := by
  have hgeom : ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
    have h := geom_pow_two_mul (d := 1) (m := k) (le_refl 1)
    simpa using h
  rw [← hgeom, testBit_sum_pow_two]
  simp

private theorem extractSliceCode_execBounded {w n : ℕ} (f : Cslib.BooleanFunction n) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) {a : ℕ} (x : Data 28) (hp : ParamsHold w n x)
    (ha : a < 2 ^ (n - min n (Nat.log 3 w)))
    (hs1 : x.regs rS1 = 2 + (a * 2 ^ min n (Nat.log 3 w)) / w)
    (hs2 : x.regs rS2 = (a * 2 ^ min n (Nat.log 3 w)) % w)
    (hs3 : x.regs rS3 = 2 ^ (2 ^ min n (Nat.log 3 w)) - 1)
    (hmem : ∀ q (hq : q < (2 ^ n + w - 1) / w),
      x.mem (2 + q) = (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega)) :
    let h := min n (Nat.log 3 w)
    let hh : h ≤ n := min_le_left _ _
    let L := denseQMCStorageBound w n
    ∃ y, ExecBounded w L extractSliceCode x y 15 ∧
      y.mem = x.mem ∧
      y.regs rS6 = truthTableSlice hh f a ∧
      y.regs rS1 = 2 + ((a + 1) * 2 ^ h) / w ∧
      y.regs rS2 = ((a + 1) * 2 ^ h) % w ∧
      (∀ i : Fin 28, (i.val < 16 ∨ i = rS3) → y.regs i = x.regs i) := by
  intro h hh L
  set m := n - h
  set M := (2 ^ n + w - 1) / w
  set q := (a * 2 ^ h) / w
  set off := (a * 2 ^ h) % w
  set rem := w - off
  have h2h_lt_w : 2 ^ h < w := pow_two_min_log_lt hw
  have hoff_lt : off < w := Nat.mod_lt _ (by omega)
  have h2n_eq : 2 ^ m * 2 ^ h = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hh]
  have ha2h_lt : a * 2 ^ h < 2 ^ n := by
    calc a * 2 ^ h < 2 ^ m * 2 ^ h := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2 ^ n := h2n_eq
  have ha1_add : (a + 1) * 2 ^ h = a * 2 ^ h + 2 ^ h := by ring
  have ha1_le : (a + 1) * 2 ^ h ≤ 2 ^ n := by
    calc (a + 1) * 2 ^ h ≤ 2 ^ m * 2 ^ h := Nat.mul_le_mul_right _ ha
      _ = 2 ^ n := h2n_eq
  have hM_mul : 2 ^ n ≤ M * w := by
    have hdm := Nat.div_add_mod (2 ^ n + w - 1) w
    have hml := Nat.mod_lt (2 ^ n + w - 1) (by omega : 0 < w)
    dsimp only [M]
    rw [mul_comm]
    omega
  have hq_lt_M : q < M := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have hL_ge : 2 + M < L := by
    have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    have hL_eq : L = 3 + M + 3 ^ m := denseQMCStorageBound_eq w n
    omega
  have haddr0_lt : 2 + q < L := by omega
  have hw0_eq : x.mem (2 + q) =
      (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega) := hmem q hq_lt_M
  set w0 := x.mem (2 + q)
  have hw0_lt : w0 < 2 ^ w := hw0_eq ▸ encodeTruthTable_data_lt f hq_lt_M
  have hfit_rem : Fits w rem := (fits_self w).of_le (Nat.sub_le _ _)
  have hfit_lo : Fits w (w0 >>> off) := by
    rw [fits_iff, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt hw0_lt
  -- Step 1: rS4 ← rW - rS2
  have h1 : ExecBounded w L (.op (.bin .sub rS4 rW rS2)) x (x.set rS4 rem) 1 := by
    have hb := ExecBounded.bin (w := w) (L := L) (f := .sub) (d := rS4) (i := rW) (j := rS2) (x :=
      x)
      (by simp only [BinOp.eval, hp.width, hs2]; exact hfit_rem)
    simpa only [BinOp.eval, hp.width, hs2] using hb
  set x1 := x.set rS4 rem
  -- Step 2: rS5 ← *rS1
  have h2 : ExecBounded (B := .standard) w L (.op (.load rS5 rS1)) x1 (x1.set rS5 w0) 1 := by
    have hr1 : x1.regs rS1 = 2 + q := by simp only [x1]; wram_simp [hs1]
    have hl := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS5) (a := rS1) (x := x1)
      (by rw [hr1]; exact haddr0_lt)
    simpa only [hr1, x1, Data.set_mem] using hl
  set x2 := x1.set rS5 w0
  -- Step 3: rS5 ← rS5 >>> rS2
  have h3 : ExecBounded w L (.op (.bin .shiftRight rS5 rS5 rS2)) x2
      (x2.set rS5 (w0 >>> off)) 1 := by
    have hr5 : x2.regs rS5 = w0 := by simp only [x2]; wram_simp
    have hr2 : x2.regs rS2 = off := by simp only [x2, x1]; wram_simp [hs2]
    have hb := ExecBounded.bin (w := w) (L := L) (f := .shiftRight) (d := rS5) (i := rS5) (j := rS2)
      (x := x2) (by simp only [BinOp.eval, hr5, hr2]; exact hfit_lo)
    simpa only [BinOp.eval, hr5, hr2] using hb
  set x3 := x2.set rS5 (w0 >>> off)
  have hx3_mem : x3.mem = x.mem := rfl
  have hx3_r4 : x3.regs rS4 = rem := by simp only [x3, x2, x1]; wram_simp
  have hx3_p2 : x3.regs rPow2h = 2 ^ h := by simp only [x3, x2, x1]; wram_simp [hp.pow2h]; rfl
  have hx3_r1 : x3.regs rS1 = 2 + q := by simp only [x3, x2, x1]; wram_simp [hs1]
  have hx3_r2 : x3.regs rS2 = off := by simp only [x3, x2, x1]; wram_simp [hs2]
  have hx3_r3 : x3.regs rS3 = 2 ^ (2 ^ h) - 1 := by simp only [x3, x2, x1]; wram_simp [hs3]; rfl
  have hx3_r5 : x3.regs rS5 = w0 >>> off := by simp only [x3]; wram_simp
  have hx3_1 : x3.regs rOne = 1 := by simp only [x3, x2, x1]; wram_simp [hp.one]
  by_cases hcross : rem < 2 ^ h
  · -- Branch 1: slice crosses from word q to word q + 1
    have hq1_mul : (q + 1) * w = a * 2 ^ h + rem := by
      have hdm := Nat.div_add_mod (a * 2 ^ h) w
      have hmul : (q + 1) * w = w * q + w := by ring
      dsimp only [q, off, rem] at hmul ⊢
      omega
    have hq1_lt_M : q + 1 < M := by
      have hlt2n : (q + 1) * w < 2 ^ n := by omega
      have : (q + 1) * w < M * w := lt_of_lt_of_le hlt2n hM_mul
      exact Nat.lt_of_mul_lt_mul_right this
    have haddr1_lt : 2 + (q + 1) < L := by omega
    have hfit_addr1 : Fits w (2 + q + 1) := hfit.of_le (by omega)
    have hb1 : ExecBounded w L (.op (.bin .add rS1 rS1 rOne)) x3 (x3.set rS1 (2 + q + 1)) 1 := by
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS1) (i := rS1) (j := rOne)
        (x := x3) (by simp only [BinOp.eval, hx3_r1, hx3_1]; exact hfit_addr1)
      simpa only [BinOp.eval, hx3_r1, hx3_1] using hb
    set x4 := x3.set rS1 (2 + q + 1)
    set w1 := x.mem (2 + (q + 1))
    have hw1_eq : w1 =
        (encodeTruthTable w n f)[1 + (q + 1)]'(by rw [encodeTruthTable_length]; omega) :=
      hmem (q + 1) hq1_lt_M
    have hw1_lt : w1 < 2 ^ w := hw1_eq ▸ encodeTruthTable_data_lt f hq1_lt_M
    have hb2 : ExecBounded (B := .standard) w L (.op (.load rS7 rS1)) x4 (x4.set rS7 w1) 1 := by
      have hr1 : x4.regs rS1 = 2 + (q + 1) := by simp only [x4]; wram_simp; omega
      have hl := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS7) (a := rS1) (x := x4)
        (by rw [hr1]; exact haddr1_lt)
      simpa only [hr1, x4, Data.set_mem, hx3_mem] using hl
    set x5 := x4.set rS7 w1
    set extra := 2 ^ h - rem
    have hextra_lt : extra < w := by omega
    have hfit_extra : Fits w extra := (fits_self w).of_le (le_of_lt hextra_lt)
    have hfit_sh_ex : Fits w (1 <<< extra) := by
      rw [fits_iff, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) hextra_lt
    have hfit_mask_ex : Fits w (1 <<< extra - 1) := hfit_sh_ex.of_le (Nat.sub_le _ _)
    have hfit_and_ex : Fits w (w1 &&& (1 <<< extra - 1)) :=
      hfit_mask_ex.of_le Nat.and_le_right
    have hhi_lt : ((w1 &&& (1 <<< extra - 1)) <<< rem) < 2 ^ (2 ^ h) := by
      refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
      rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
        testBit_pow_two_sub_one]
      by_cases hge : rem ≤ j
      · have hnot : ¬(j - rem < extra) := by omega
        simp [hge, hnot]
      · simp [hge]
    have hfit_hi : Fits w ((w1 &&& (1 <<< extra - 1)) <<< rem) := by
      rw [fits_iff]; exact hhi_lt.trans (Nat.pow_lt_pow_right (by decide) h2h_lt_w)
    have hslice_eq : (w0 >>> off) ||| ((w1 &&& (1 <<< extra - 1)) <<< rem) =
        truthTableSlice hh f a := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and,
        Nat.shiftLeft_eq, one_mul, testBit_pow_two_sub_one, testBit_truthTableSlice]
      by_cases hj : j < 2 ^ h
      · simp only [hj, ↓reduceIte]
        by_cases hjr : j < rem
        · have hnot : ¬(rem ≤ j) := by omega
          have hoffj : off + j < w := by omega
          have hidx : q * w + (off + j) = a * 2 ^ h + j := by
            have hdm := Nat.div_add_mod (a * 2 ^ h) w
            have : q * w = w * q := mul_comm q w
            dsimp only [q, off] at this ⊢; omega
          simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
          rw [hw0_eq, testBit_encodeTruthTable f hq_lt_M hoffj, hidx]
          have hlt2n : a * 2 ^ h + j < 2 ^ n := by omega
          simp [hlt2n]
        · have hge_r : rem ≤ j := by omega
          have hge_w : w ≤ off + j := by omega
          have hlo0 : w0.testBit (off + j) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hw0_lt (Nat.pow_le_pow_right (by decide) hge_w))
          have hsub_lt : j - rem < extra := by omega
          have hsub_w : j - rem < w := by omega
          have hidx : (q + 1) * w + (j - rem) = a * 2 ^ h + j := by omega
          simp only [hlo0, Bool.false_or, decide_eq_true hge_r, decide_eq_true hsub_lt,
            Bool.true_and, Bool.and_true]
          rw [hw1_eq, testBit_encodeTruthTable f hq1_lt_M hsub_w, hidx]
          have hlt2n : a * 2 ^ h + j < 2 ^ n := by omega
          simp [hlt2n]
      · simp only [hj, ↓reduceIte]
        have hge_w : w ≤ off + j := by omega
        have hlo0 : w0.testBit (off + j) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hw0_lt (Nat.pow_le_pow_right (by decide) hge_w))
        have hnot_ex : ¬(j - rem < extra) := by omega
        simp [hlo0, hnot_ex]
    have hfit_or : Fits w ((w0 >>> off) ||| ((w1 &&& (1 <<< extra - 1)) <<< rem)) := by
      rw [hslice_eq, fits_iff]
      exact (truthTableSlice_lt hh f a).trans (Nat.pow_lt_pow_right (by decide) h2h_lt_w)
    have hcross_raw : ∃ y, ExecWithin w extractSliceCrossCode x5 y 7 ∧
        y.mem = x.mem ∧
        y.regs rS6 = truthTableSlice hh f a ∧
        y.regs rS1 = 2 + ((a + 1) * 2 ^ h) / w ∧
        y.regs rS2 = ((a + 1) * 2 ^ h) % w ∧
        (∀ i : Fin 28, (i.val < 16 ∨ i = rS3) → y.regs i = x.regs i) := by
      have hx5_p2 : x5.regs rPow2h = 2 ^ h := by simp only [x5, x4]; wram_simp [hx3_p2]
      have hx5_r4 : x5.regs rS4 = rem := by simp only [x5, x4]; wram_simp [hx3_r4]
      have hx5_1 : x5.regs rOne = 1 := by simp only [x5, x4]; wram_simp [hx3_1]
      have hx5_r7 : x5.regs rS7 = w1 := by simp only [x5]; wram_simp
      have hx5_r5 : x5.regs rS5 = w0 >>> off := by simp only [x5, x4]; wram_simp [hx3_r5]
      unfold extractSliceCrossCode
      wram_exec [hx5_p2, hx5_r4, hx5_1, hx5_r7, hx5_r5]
      have ha1_eq : (a + 1) * 2 ^ h = w * (q + 1) + extra := by
        have hmul : (q + 1) * w = w * (q + 1) := mul_comm _ _
        have hex : (a + 1) * 2 ^ h = a * 2 ^ h + 2 ^ h := by ring
        omega
      have hdiv_eq : ((a + 1) * 2 ^ h) / w = q + 1 := by
        rw [ha1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hextra_lt, add_zero]
      have hmod_eq : ((a + 1) * 2 ^ h) % w = extra := by
        rw [ha1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hextra_lt]
      refine ⟨hx3_mem, by wram_simp; exact hslice_eq, ?_, ?_, fun i hi ↦ ?_⟩
      · simp only [x5, x4]; wram_simp [hdiv_eq]; omega
      · wram_simp [hmod_eq]; rfl
      · have hi2 : i ≠ rS2 :=
        fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi6 : i ≠ rS6 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi8 : i ≠ rS8 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi9 : i ≠ rS9 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi10 : i ≠ rS10 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi1 : i ≠ rS1 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi4 : i ≠ rS4 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi5 : i ≠ rS5 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi7 : i ≠ rS7 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        simp only [x5, x4, x3, x2, x1]
        wram_simp [hi1, hi2, hi4, hi5, hi6, hi7, hi8, hi9, hi10]
    obtain ⟨y, hy_ew, hy_mem, hy_6, hy_1, hy_2, hy_f⟩ := hcross_raw
    have hb3 : ExecBounded w L extractSliceCrossCode x5 y 7 :=
      ExecBounded.of_execWithin_regOnly (by decide) hy_ew
    have hbr : ExecBounded w L
        (.branch (.lt rS4 rPow2h)
          ram[rS1 ← rS1 + rOne; rS7 ← *rS1; ⟪extractSliceCrossCode⟫]
          extractSliceSameCode) x3 y 10 :=
      ExecBounded.branch_pos (by simp only [Cond.holds_lt, hx3_r4, hx3_p2]; exact hcross)
        (hb1.seq (hb2.seq hb3))
    exact ⟨y, (h1.seq (h2.seq (h3.seq hbr))).mono (by omega), hy_mem, hy_6, hy_1, hy_2, hy_f⟩
  · -- Branch 2: slice fits completely inside word q
    have hslice_eq : (w0 >>> off) &&& (2 ^ (2 ^ h) - 1) = truthTableSlice hh f a := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pow_two_sub_one, testBit_truthTableSlice]
      by_cases hj : j < 2 ^ h
      · have hoffj : off + j < w := by omega
        have hidx : q * w + (off + j) = a * 2 ^ h + j := by
          have hdm := Nat.div_add_mod (a * 2 ^ h) w
          have : q * w = w * q := mul_comm q w
          dsimp only [q, off] at this ⊢; omega
        have hlt2n : a * 2 ^ h + j < 2 ^ n := by omega
        simp only [hj, decide_true, Bool.and_true, ↓reduceIte]
        rw [hw0_eq, testBit_encodeTruthTable f hq_lt_M hoffj, hidx]
        simp [hlt2n]
      · simp [hj]
    have hfit_slice : Fits w ((w0 >>> off) &&& (2 ^ (2 ^ h) - 1)) := by
      rw [hslice_eq, fits_iff]
      exact (truthTableSlice_lt hh f a).trans (Nat.pow_lt_pow_right (by decide) h2h_lt_w)
    have hsame_raw : ∃ y, ExecWithin w extractSliceSameCode x3 y 5 ∧
        y.mem = x.mem ∧
        y.regs rS6 = truthTableSlice hh f a ∧
        y.regs rS1 = 2 + ((a + 1) * 2 ^ h) / w ∧
        y.regs rS2 = ((a + 1) * 2 ^ h) % w ∧
        (∀ i : Fin 28, (i.val < 16 ∨ i = rS3) → y.regs i = x.regs i) := by
      have ha1_eq : (a + 1) * 2 ^ h = w * q + (off + 2 ^ h) := by
        have hdm := Nat.div_add_mod (a * 2 ^ h) w
        have hex : (a + 1) * 2 ^ h = a * 2 ^ h + 2 ^ h := by ring
        dsimp only [q, off] at ⊢; omega
      by_cases hlt_rem : 2 ^ h < rem
      · have hoff2_lt : off + 2 ^ h < w := by omega
        have hfit_off2 : Fits w (off + 2 ^ h) := (fits_self w).of_le (le_of_lt hoff2_lt)
        have hdiv_eq : ((a + 1) * 2 ^ h) / w = q := by
          rw [ha1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hoff2_lt, add_zero]
        have hmod_eq : ((a + 1) * 2 ^ h) % w = off + 2 ^ h := by
          rw [ha1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff2_lt]
        unfold extractSliceSameCode
        wram_exec [hx3_r5, hx3_r3, hx3_p2, hx3_r4, hx3_r2]
        refine ⟨hx3_mem, by wram_simp; exact hslice_eq, by wram_simp [hx3_r1, hdiv_eq],
          by wram_simp [hmod_eq], fun i hi ↦ ?_⟩
        have hi2 : i ≠ rS2 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi4 : i ≠ rS4 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi5 : i ≠ rS5 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi6 : i ≠ rS6 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        simp only [x3, x2, x1]; wram_simp [hi2, hi4, hi5, hi6]
      · have heq_rem : off + 2 ^ h = w := by omega
        have ha1_mul : (a + 1) * 2 ^ h = w * (q + 1) := by rw [ha1_eq, heq_rem]; ring
        have hdiv_eq : ((a + 1) * 2 ^ h) / w = q + 1 := by
          rw [ha1_mul, Nat.mul_div_cancel_left _ (by omega)]
        have hmod_eq : ((a + 1) * 2 ^ h) % w = 0 := by
          rw [ha1_mul, Nat.mul_mod_right]
        have hq1_le_M : q + 1 ≤ M := by
          have hle : (q + 1) * w ≤ M * w := by
            have : (q + 1) * w = (a + 1) * 2 ^ h := by rw [ha1_mul]; ring
            omega
          exact Nat.le_of_mul_le_mul_right hle (by omega)
        have hfit_q1 : Fits w (2 + q + 1) := hfit.of_le (by omega)
        have hfit0 : Fits w 0 := fits_zero w
        unfold extractSliceSameCode
        wram_exec [hx3_r5, hx3_r3, hx3_p2, hx3_r4, hx3_r1, hx3_1]
        refine ⟨hx3_mem, by wram_simp; exact hslice_eq,
          by wram_simp [hdiv_eq]; omega, by wram_simp [hmod_eq], fun i hi ↦ ?_⟩
        have hi1 : i ≠ rS1 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi2 : i ≠ rS2 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi4 : i ≠ rS4 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi5 : i ≠ rS5 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        have hi6 : i ≠ rS6 :=
          fun h ↦ by subst h; rcases hi with h | h <;> exact absurd h (by decide)
        simp only [x3, x2, x1]; wram_simp [hi1, hi2, hi4, hi5, hi6]
    obtain ⟨y, hy_ew, hy_mem, hy_6, hy_1, hy_2, hy_f⟩ := hsame_raw
    have hbr : ExecBounded w L
        (.branch (.lt rS4 rPow2h)
          ram[rS1 ← rS1 + rOne; rS7 ← *rS1; ⟪extractSliceCrossCode⟫]
          extractSliceSameCode) x3 y 7 :=
      ExecBounded.branch_neg (by simp only [Cond.holds_lt, hx3_r4, hx3_p2]; exact hcross)
        (ExecBounded.of_execWithin_regOnly (by decide) hy_ew)
    exact ⟨y, (h1.seq (h2.seq (h3.seq hbr))).mono (by omega), hy_mem, hy_6, hy_1, hy_2, hy_f⟩

/-- **Phase 1 (`loadCode`) specification**: unpacks `encodeTruthTable w n f` into the `3^(n - h)`
working blocks starting at `dataBase`, matching `boolToTwoLayer hh (supportIndicator fRot)` on
every block while preserving `ParamsHold`, `mem[outBase] = 3^m`, and staying strictly below
`denseQMCStorageBound w n` within `2^m * (16 * n + 32) + 7` instructions. -/
theorem loadCode_execBounded {w n : ℕ} (f : Cslib.BooleanFunction n) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) (x : Data 28) (hp : ParamsHold w n x)
    (hmem_in : ∀ q (hq : q < (2 ^ n + w - 1) / w),
      x.mem (2 + q) = (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega))
    (hmem_out : x.mem (2 + (2 ^ n + w - 1) / w) = 3 ^ (n - min n (Nat.log 3 w)))
    (hmem_zero : ∀ k < 3 ^ (n - min n (Nat.log 3 w)),
      x.mem (3 + (2 ^ n + w - 1) / w + k) = 0) :
    let h := min n (Nat.log 3 w)
    let hh : h ≤ n := min_le_left _ _
    let m := n - h
    let M := (2 ^ n + w - 1) / w
    let L := denseQMCStorageBound w n
    let fRot : Cslib.BooleanFunction n := fun z ↦ f (z ∘ rotBlock hh)
    ∃ y, ExecBounded w L loadCode x y (2 ^ m * (16 * n + 32) + 7) ∧
      ParamsHold w n y ∧
      y.mem (2 + M) = 3 ^ m ∧
      ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = boolToTwoLayer hh (supportIndicator fRot) k := by
  intro h hh m M L fRot
  have h2h_lt_w : 2 ^ h < w := pow_two_min_log_lt hw
  have hfit0 : Fits w 0 := fits_zero w
  have hfit2 : Fits w 2 := by
    rw [fits_iff]; have : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hfit_sh : Fits w (1 <<< 2 ^ h) := by
    rw [fits_iff, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) h2h_lt_w
  have hfit_mask : Fits w (1 <<< 2 ^ h - 1) := hfit_sh.of_le (Nat.sub_le _ _)
  have hinit_raw : ∃ x0, ExecWithin w loadInitCode x x0 5 ∧
      x0.mem = x.mem ∧ ParamsHold w n x0 ∧
      x0.regs rS0 = 0 ∧ x0.regs rS1 = 2 ∧ x0.regs rS2 = 0 ∧
      x0.regs rS3 = 2 ^ (2 ^ h) - 1 := by
    unfold loadInitCode
    wram_exec [hp.one, hp.pow2h]
    refine ⟨rfl, hp.of_regs_eq fun i hi ↦ ?_, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [Nat.shiftLeft_eq, one_mul]; rfl⟩
    have hi0 : i ≠ rS0 := fun h ↦ absurd (h ▸ hi) (by decide)
    have hi1 : i ≠ rS1 := fun h ↦ absurd (h ▸ hi) (by decide)
    have hi2 : i ≠ rS2 := fun h ↦ absurd (h ▸ hi) (by decide)
    have hi3 : i ≠ rS3 := fun h ↦ absurd (h ▸ hi) (by decide)
    wram_simp [hi0, hi1, hi2, hi3]
  obtain ⟨x0, hx0_ew, hx0_mem, hx0_p, hx0_0, hx0_1, hx0_2, hx0_3⟩ := hinit_raw
  have hinit : ExecBounded w L loadInitCode x x0 5 :=
    ExecBounded.of_execWithin_regOnly (by decide) hx0_ew
  let body : Code .standard 28 :=
    ram[
      ⟪extractSliceCode⟫;
      ⟪expandBlockCode⟫;
      ⟪binToTernCode⟫;
      rS10 ← rDataBase + rS7;
      *rS10 ← rS6;
      rS0 ← rS0 + rOne
    ]
  let Inv (a : ℕ) (y : Data 28) : Prop :=
    ParamsHold w n y ∧
    y.regs rS0 = a ∧
    y.regs rS1 = 2 + (a * 2 ^ h) / w ∧
    y.regs rS2 = (a * 2 ^ h) % w ∧
    y.regs rS3 = 2 ^ (2 ^ h) - 1 ∧
    (∀ q (hq : q < M),
      y.mem (2 + q) = (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega)) ∧
    y.mem (2 + M) = 3 ^ m ∧
    (∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) =
      if ∃ j < a, binToTern m j = k.val then boolToTwoLayer hh (supportIndicator fRot) k else 0)
  have hstep (a : ℕ) (ha : a < 2 ^ m) (y : Data 28) (hy : Inv a y) :
      ∃ z, ExecBounded w L body y z (16 * n + 30) ∧ Inv (a + 1) z := by
    obtain ⟨hyp, hy0, hy1, hy2, hy3, hym_in, hym_out, hym_blk⟩ := hy
    -- 1. extractSliceCode
    obtain ⟨y1, hy1_eb, hy1_mem, hy1_6, hy1_1, hy1_2, hy1_f⟩ :=
      extractSliceCode_execBounded f hw hfit y hyp ha hy1 hy2 hy3 hym_in
    have hy1_p : ParamsHold w n y1 := hyp.of_regs_eq fun i hi ↦ hy1_f i (Or.inl (by omega))
    have hy1_0 : y1.regs rS0 = a := (hy1_f rS0 (Or.inl (by decide))).trans hy0
    have hy1_3 : y1.regs rS3 = 2 ^ (2 ^ h) - 1 := (hy1_f rS3 (Or.inr rfl)).trans hy3
    -- 2. expandBlockCode
    obtain ⟨y2, hy2_ew, hy2_mem, hy2_6, hy2_f⟩ :=
      expandBlockCode_execWithin hw y1 hy1_p (hy1_6 ▸ truthTableSlice_lt hh f a)
    have hy2_eb : ExecBounded w L expandBlockCode y1 y2 (16 * h + 6) :=
      ExecBounded.of_execWithin_regOnly (by decide) hy2_ew
    have hy2_p : ParamsHold w n y2 := hy1_p.of_regs_eq fun i hi ↦ hy2_f i (by omega)
    have hy2_0 : y2.regs rS0 = a := (hy2_f rS0 (by decide)).trans hy1_0
    have hy2_1 : y2.regs rS1 = 2 + ((a + 1) * 2 ^ h) / w := (hy2_f rS1 (by decide)).trans hy1_1
    have hy2_2 : y2.regs rS2 = ((a + 1) * 2 ^ h) % w := (hy2_f rS2 (by decide)).trans hy1_2
    have hy2_3 : y2.regs rS3 = 2 ^ (2 ^ h) - 1 := (hy2_f rS3 (by decide)).trans hy1_3
    -- 3. binToTernCode
    have ha_fits : Fits w (y2.regs rS0) := by
      rw [hy2_0]
      have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
      exact hfit.of_le ((le_of_lt ha).trans (h23.trans (pow_three_le_storageBound w n)))
    obtain ⟨y3, hy3_ew, hy3_mem, hy3_7, hy3_f⟩ := binToTernCode_execWithin hw hfit y2 hy2_p ha_fits
    have hy3_eb : ExecBounded w L binToTernCode y2 y3 (8 * m + 6) :=
      ExecBounded.of_execWithin_regOnly (by decide) hy3_ew
    have hy3_p : ParamsHold w n y3 := hy2_p.of_regs_eq fun i hi ↦ hy3_f i (Or.inl (by omega))
    have hy3_0 : y3.regs rS0 = a := (hy3_f rS0 (Or.inl (by decide))).trans hy2_0
    have hy3_1 : y3.regs rS1 = 2 + ((a + 1) * 2 ^ h) / w :=
      (hy3_f rS1 (Or.inl (by decide))).trans hy2_1
    have hy3_2 : y3.regs rS2 = ((a + 1) * 2 ^ h) % w :=
      (hy3_f rS2 (Or.inl (by decide))).trans hy2_2
    have hy3_3 : y3.regs rS3 = 2 ^ (2 ^ h) - 1 := (hy3_f rS3 (Or.inl (by decide))).trans hy2_3
    have hy3_6 : y3.regs rS6 = expandBlock h (truthTableSlice hh f a) :=
      (hy3_f rS6 (Or.inr rfl)).trans (hy1_6 ▸ hy2_6)
    have hy3_7' : y3.regs rS7 = binToTern m a := hy2_0 ▸ hy3_7
    -- 4. addr ← dataBase + ternIdx; *addr ← v; a ← a + 1
    have htern_lt : binToTern m a < 3 ^ m := binToTern_lt m a
    have haddr_lt : 3 + M + binToTern m a < L := by
      have hL_eq : L = 3 + M + 3 ^ m := denseQMCStorageBound_eq w n
      omega
    have hfit_addr : Fits w (3 + M + binToTern m a) := hfit.of_le (le_of_lt haddr_lt)
    have h4a : ExecBounded w L (.op (.bin .add rS10 rDataBase rS7)) y3
        (y3.set rS10 (3 + M + binToTern m a)) 1 := by
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS10) (i := rDataBase)
        (j := rS7) (x := y3) (by simp only [BinOp.eval, hy3_p.dataBase, hy3_7']; exact hfit_addr)
      simpa only [BinOp.eval, hy3_p.dataBase, hy3_7'] using hb
    set y4 := y3.set rS10 (3 + M + binToTern m a)
    have h4b : ExecBounded (B := .standard) w L (.op (.store rS10 rS6)) y4
        (y4.write (3 + M + binToTern m a) (expandBlock h (truthTableSlice hh f a))) 1 := by
      have hr10 : y4.regs rS10 = 3 + M + binToTern m a := by simp only [y4]; wram_simp
      have hr6 : y4.regs rS6 = expandBlock h (truthTableSlice hh f a) := by
        simp only [y4]; wram_simp [hy3_6]
      have hs := ExecBounded.store (B := .standard) (w := w) (L := L) (a := rS10) (s := rS6)
        (x := y4) (by rw [hr10]; exact haddr_lt)
      simpa only [hr10, hr6] using hs
    set y5 := y4.write (3 + M + binToTern m a) (expandBlock h (truthTableSlice hh f a))
    have hfit_a1 : Fits w (a + 1) := by
      have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
      exact hfit.of_le ((Nat.succ_le_of_lt ha).trans (h23.trans (pow_three_le_storageBound w n)))
    have h4c : ExecBounded w L (.op (.bin .add rS0 rS0 rOne)) y5 (y5.set rS0 (a + 1)) 1 := by
      have hr0 : y5.regs rS0 = a := by simp only [y5, y4]; wram_simp [hy3_0]
      have hr1 : y5.regs rOne = 1 := by simp only [y5, y4]; wram_simp [hy3_p.one]
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS0) (i := rS0) (j := rOne)
        (x := y5) (by simp only [BinOp.eval, hr0, hr1]; exact hfit_a1)
      simpa only [BinOp.eval, hr0, hr1] using hb
    set z := y5.set rS0 (a + 1)
    have hcomb : ExecBounded w L body y z (16 * n + 30) :=
      (hy1_eb.seq (hy2_eb.seq (hy3_eb.seq (h4a.seq (h4b.seq h4c))))).mono (by omega)
    refine ⟨z, hcomb, ?_, by simp only [z]; wram_simp,
      by simp only [z, y5, y4]; wram_simp [hy3_1],
      by simp only [z, y5, y4]; wram_simp [hy3_2],
      by simp only [z, y5, y4]; wram_simp [hy3_3], ?_, ?_, ?_⟩
    · exact hy3_p.of_regs_eq fun i hi ↦ by
        have hi0 : i ≠ rS0 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hi10 : i ≠ rS10 := fun h ↦ absurd (h ▸ hi) (by decide)
        simp only [z, y5, y4]; wram_simp [hi0, hi10]
    · intro q hq
      have hne : 2 + q ≠ 3 + M + binToTern m a := by omega
      simp only [z, y5, y4, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
        hy3_mem, hy2_mem, hy1_mem]
      exact hym_in q hq
    · have hne : 2 + M ≠ 3 + M + binToTern m a := by omega
      simp only [z, y5, y4, Data.set_mem, Data.write_mem, Function.update_of_ne hne,
        hy3_mem, hy2_mem, hy1_mem]
      exact hym_out
    · intro k
      simp only [z, y5, y4, Data.set_mem, Data.write_mem]
      by_cases hk : k.val = binToTern m a
      · have haddr_eq : 3 + M + k.val = 3 + M + binToTern m a := by omega
        rw [haddr_eq, Function.update_self]
        have hex : ∃ j < a + 1, binToTern m j = k.val := ⟨a, by omega, hk.symm⟩
        simp only [hex, ↓reduceIte]
        have hkeq : (⟨binToTern m a, binToTern_lt m a⟩ : Fin (3 ^ m)) = k := Fin.ext hk.symm
        rw [← hkeq]
        exact expandBlock_truthTableSlice_eq hh f a
      · have hne : 3 + M + k.val ≠ 3 + M + binToTern m a := by omega
        rw [Function.update_of_ne hne, hy3_mem, hy2_mem, hy1_mem, hym_blk k]
        have hiff : (∃ j < a, binToTern m j = k.val) ↔ (∃ j < a + 1, binToTern m j = k.val) := by
          constructor
          · rintro ⟨j, hj, heq⟩; exact ⟨j, by omega, heq⟩
          · rintro ⟨j, hj, heq⟩
            have hne_ja : j ≠ a := fun hja ↦ hk (hja ▸ heq.symm)
            exact ⟨j, by omega, heq⟩
        simp only [hiff]
  -- Run loop by induction on `t ≤ 2^m`
  have hloop_gen : ∀ t ≤ 2 ^ m, ∀ y, Inv (2 ^ m - t) y →
      ∃ z, ExecBounded w L (.loop (.lt rS0 rNumBin) body) y z (t * (16 * n + 32) + 2) ∧
        Inv (2 ^ m) z := by
    intro t
    induction t with
    | zero =>
      intro _ y hy
      have hstop : ¬(Cond.lt rS0 rNumBin).Holds y := by
        simp only [Cond.holds_lt, hy.1.numBin, hy.2.1]
        change ¬(2 ^ m - 0 < 2 ^ m)
        omega
      exact ⟨y, (ExecBounded.loop_exit hstop).mono (by omega), by simpa using hy⟩
    | succ t ih =>
      intro ht y hy
      have ha_lt : 2 ^ m - (t + 1) < 2 ^ m := by omega
      have hcond : (Cond.lt rS0 rNumBin).Holds y := by
        simp only [Cond.holds_lt, hy.1.numBin, hy.2.1]; exact ha_lt
      obtain ⟨u, hu_eb, hu_inv⟩ := hstep (2 ^ m - (t + 1)) ha_lt y hy
      have hsub_eq : 2 ^ m - (t + 1) + 1 = 2 ^ m - t := by omega
      obtain ⟨z, hz_eb, hz_inv⟩ := ih (by omega) u (hsub_eq ▸ hu_inv)
      refine ⟨z, (ExecBounded.loop_iter hcond hu_eb hz_eb).mono ?_, hz_inv⟩
      ring_nf; omega
  have hinv0 : Inv 0 x0 := by
    refine ⟨hx0_p, hx0_0, by simp [hx0_1], by simp [hx0_2], hx0_3,
      fun q hq ↦ by rw [hx0_mem]; exact hmem_in q hq,
      by rw [hx0_mem]; exact hmem_out, fun k ↦ ?_⟩
    simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte, hx0_mem]
    exact hmem_zero k.val k.isLt
  obtain ⟨y, hy_eb, hy_p, _, _, _, _, _, hy_out, hy_blk⟩ :=
    hloop_gen (2 ^ m) (le_refl _) x0 (by simpa using hinv0)
  refine ⟨y, (hinit.seq hy_eb).mono (by omega), hy_p, hy_out, fun k ↦ ?_⟩
  rw [hy_blk k]
  by_cases hstar : ∃ i : Fin m, (rho m).symm k i = .star
  · have hzero := boolToTwoLayer_supportIndicator_eq_zero_of_star hh fRot k hstar
    rw [hzero]
    split_ifs <;> rfl
  · push Not at hstar
    let xBits : Cslib.BitString m := fun i ↦ (rho m).symm k i == .one
    have hof : Minterm.ofBitString xBits = (rho m).symm k := by
      funext i
      have hne := hstar i
      rw [Minterm.ofBitString_apply]
      unfold xBits
      cases hsi : (rho m).symm k i with
      | zero => rfl
      | one => rfl
      | star => exact absurd hsi hne
    have hex : ∃ j < 2 ^ m, binToTern m j = k.val := by
      refine ⟨bitStringToNat xBits, bitStringToNat_lt xBits, ?_⟩
      rw [binToTern_eq_rhoVal, natToBitString_bitStringToNat, hof]
      have h1 : rho m ((rho m).symm k) = k := Equiv.apply_symm_apply _ k
      exact congrArg Fin.val h1
    simp only [hex, ↓reduceIte]

end Papers.arxiv_2302_10083
