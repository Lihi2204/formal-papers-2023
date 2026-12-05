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

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2302_10083.WordRAMTopPass
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM DenseQMC: Bottom-Layer Passes and Theorem 2

Completes the uniform Word-RAM implementation of Algorithm 4 (,
`main.tex:837-902`) and proves **Theorem 2** (`main.tex:830-832`): on a standard Word-RAM with
word size `w ≥ 3` (sufficient to address the `O(3^n / w)` working array), a single uniform program
`denseQMCProgram` computes all prime implicants of any `n`-variable Boolean function `f` from its
standard packed `w`-bit truth table in `O(3^n · n / w)` Word-RAM instructions and `O(3^n / w)`
words of memory.

## Main definitions

* `bottomMaskCode`, `bottomWordStepCode`, `bottomInnerBody`, `bottomOuterBody`, `bottomPassCode`:
  Phases 3 & 5 (on-the-fly mask computation via `bottomMask_eq_div_mul` / `bottomMask_top` and
  bottom-layer `Merge` / `Reduce` across dimensions `1, ..., h`).
* `denseQMCCode`, `denseQMCProgram`: the complete uniform 28-register Word-RAM program.
* `majority3`: 3-variable majority witness function.

## Main results

* `bottomPassCode_execBounded`: frontier-bounded correctness and `35 * h * 3^m + 4` step bound
  for Phases 3 & 5.
* `theorem2_denseqmc_wordram`: exact `ExecutesList` + `ExecBounded` correctness, `O(n · ⌈3^n/w⌉)`
  time bound, and `O(⌈3^n/w⌉)` storage bound for every `n`, `w ≥ 3` with
  `Fits w (denseQMCStorageBound w n)`, and `f : Cslib.BooleanFunction n`.
* `theorem2_denseqmc_wordram_asymptotic`: exact `O(3^n · n / w)` instruction bound and
  `O(3^n / w)` word-storage bound for `1 ≤ n` and `3 ≤ w ≤ 3^n`.
* `theorem2_word_width_sufficient`: `max 3 (2 * n + 2) ≤ w` suffices for
  `Fits w (denseQMCStorageBound w n)`.
* `theorem2_nonvacuity_majority3`: concrete non-degenerate joint-hypothesis non-vacuity witness on
  3-variable majority (`n = 3`, `w = 10`, exercising both top and bottom layers).
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.WordRAM

/-! ### Phases 3 & 5: Bottom-layer `Merge` / `Reduce` passes -/

/-- Register-only subroutine computing `rS4 ← bottomMask h (dim + 1)` from `rS1 = 3^dim`,
`rS3 = 3^(dim + 1)`, `rPow3h = 3^h`, and `rAllOnes = 2^(3^h) - 1`, avoiding `1 <<< 3^h`
overflow at `dim + 1 = h` via `bottomMask_top` and using `bottomMask_eq_div_mul` otherwise. -/
def bottomMaskCode : Code .standard 28 :=
  ram[
    rS11 ← rOne <<< rS1;
    rS11 ← rS11 - rOne;
    if rS3 < rPow3h then [
      rS12 ← rOne <<< rS3;
      rS12 ← rS12 - rOne;
      rS4 ← rAllOnes / rS12;
      rS4 ← rS4 * rS11
    ] else [
      rS4 ← rS11
    ]
  ]

/-- Register-only subroutine updating `rS7` from `v` to `bottomLayerStep isMerge h (dim + 1) v`
given `rS1 = 3^dim`, `rS2 = 2 · 3^dim`, and `rS4 = bottomMask h (dim + 1)`. -/
def bottomWordStepCode (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS8 ← rS7 &&& rS4;
    rS9 ← rS7 >>> rS1;
    rS9 ← rS9 &&& rS4;
    rS10 ← rS7 >>> rS2;
    rS10 ← rS10 &&& rS4;
    ⟪if isMerge then
       ram[
         rS11 ← rS8 &&& rS9;
         rS10 ← rS10 ||| rS11
       ]
     else
       ram[
         rS11 ← rS8 &&& rS10;
         rS8 ← rS8 ^^^ rS11;
         rS11 ← rS9 &&& rS10;
         rS9 ← rS9 ^^^ rS11
       ]⟫;
    rS11 ← rS9 <<< rS1;
    rS7 ← rS8 ||| rS11;
    rS12 ← rS10 <<< rS2;
    rS7 ← rS7 ||| rS12
  ]

/-- Inner-loop body applying `bottomWordStepCode isMerge` to block `rS5`. -/
def bottomInnerBody (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS6 ← rDataBase + rS5;
    rS7 ← *rS6;
    ⟪bottomWordStepCode isMerge⟫;
    *rS6 ← rS7;
    rS5 ← rS5 + rOne
  ]

/-- Outer-loop body computing `μ_{dim+1}` once and applying it across all `3^m` blocks. -/
def bottomOuterBody (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS2 ← rS1 + rS1;
    rS3 ← rS2 + rS1;
    ⟪bottomMaskCode⟫;
    rS5 ← #0;
    while rS5 < rNumBlk do [
      ⟪bottomInnerBody isMerge⟫
    ];
    rS1 ← rS3;
    rS0 ← rS0 + rOne
  ]

/-- **Phases 3 & 5 (`bottomPassCode`)**: executes `bottomLayerPass isMerge m h` in place on the
`3^m` working words in `O(h · 3^m)` instructions and `< L` memory accesses. -/
def bottomPassCode (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS0 ← #0;
    rS1 ← #1;
    while rS0 < rH do [
      ⟪bottomOuterBody isMerge⟫
    ]
  ]

/-- Every value whose `1`-bits are contained in `bottomMask h i` (`1 ≤ i ≤ h`) lies strictly below
`2 ^ (3^h - 2 * 3^(i - 1))`, so shifting it left by `3^(i - 1)` or `2 * 3^(i - 1)` never overflows
a `3^h`-bit word. -/
private theorem lt_pow_two_sub_of_submask {h i x : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h)
    (hx : ∀ k, x.testBit k = true → (bottomMask h i).testBit k = true) :
    x < 2 ^ (3 ^ h - 2 * 3 ^ (i - 1)) := by
  have hpow_i : 3 ^ i = 3 * 3 ^ (i - 1) := by
    cases i with
    | zero => omega
    | succ k => simp [pow_succ']
  have hpow_h : 3 ^ h = 3 ^ i * 3 ^ (h - i) := by rw [← pow_add, Nat.add_sub_of_le hih]
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  by_contra hne
  have htrue : x.testBit j = true := by cases h : x.testBit j <;> simp_all
  have hm := hx j htrue
  rw [testBit_bottomMask hi1 hih, decide_eq_true_eq] at hm
  set q := j / 3 ^ (i - 1)
  set r := j % 3 ^ (i - 1)
  have hpos : 0 < 3 ^ (i - 1) := by positivity
  have hr_lt : r < 3 ^ (i - 1) := Nat.mod_lt j hpos
  have hj_eq : j = 3 ^ (i - 1) * q + r := (Nat.div_add_mod j (3 ^ (i - 1))).symm
  have hq3 : q % 3 = 0 := hm.2
  have h3h_eq : 3 ^ h = 3 ^ (i - 1) * (3 * 3 ^ (h - i)) := by rw [hpow_h, hpow_i]; ring
  have hq_lt : q < 3 * 3 ^ (h - i) := by
    by_contra hge
    have hmul : 3 ^ (i - 1) * (3 * 3 ^ (h - i)) ≤ 3 ^ (i - 1) * q :=
      Nat.mul_le_mul_left _ (not_lt.mp hge)
    omega
  have hq_le : q + 3 ≤ 3 * 3 ^ (h - i) := by omega
  have hj_bound : j + 2 * 3 ^ (i - 1) < 3 ^ h := by
    calc j + 2 * 3 ^ (i - 1) = 3 ^ (i - 1) * (q + 2) + r := by rw [hj_eq]; ring
      _ < 3 ^ (i - 1) * (q + 3) := by nlinarith
      _ ≤ 3 ^ (i - 1) * (3 * 3 ^ (h - i)) := Nat.mul_le_mul_left _ hq_le
      _ = 3 ^ h := h3h_eq.symm
  omega

private theorem shiftLeft_submask_lt {h i x d : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h) (hd : d ≤ 2)
    (hx : ∀ k, x.testBit k = true → (bottomMask h i).testBit k = true) :
    x <<< (d * 3 ^ (i - 1)) < 2 ^ (3 ^ h) := by
  have hlt := lt_pow_two_sub_of_submask hi1 hih hx
  have h2le : 2 * 3 ^ (i - 1) ≤ 3 ^ h := by
    have hpow_i : 3 ^ i = 3 * 3 ^ (i - 1) := by
      cases i with
      | zero => omega
      | succ k => simp [pow_succ']
    have hle : 3 ^ i ≤ 3 ^ h := Nat.pow_le_pow_right (by decide) hih
    omega
  rw [Nat.shiftLeft_eq]
  calc x * 2 ^ (d * 3 ^ (i - 1))
      < 2 ^ (3 ^ h - 2 * 3 ^ (i - 1)) * 2 ^ (d * 3 ^ (i - 1)) :=
        Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = 2 ^ (3 ^ h - 2 * 3 ^ (i - 1) + d * 3 ^ (i - 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (3 ^ h) := Nat.pow_le_pow_right (by decide) (by
        have : d * 3 ^ (i - 1) ≤ 2 * 3 ^ (i - 1) := Nat.mul_le_mul_right _ hd
        omega)

private theorem bottomMaskCode_execWithin {w n dim : ℕ} (hw : 3 ≤ w) (x : Data 28)
    (hp : ParamsHold w n x) (hdim : dim < min n (Nat.log 3 w))
    (hs1 : x.regs rS1 = 3 ^ dim) (hs3 : x.regs rS3 = 3 ^ (dim + 1)) :
    let h := min n (Nat.log 3 w)
    ∃ y, ExecWithin w bottomMaskCode x y 7 ∧
      y.mem = x.mem ∧
      y.regs rS4 = bottomMask h (dim + 1) ∧
      (∀ i : Fin 28, i.val < 19 → y.regs i = x.regs i) := by
  intro h
  have h3h_le_w : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have h3d_lt_w : 3 ^ dim < w :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hdim) h3h_le_w
  have hfit_sh1 : Fits w (1 <<< 3 ^ dim) := by
    rw [fits_iff, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) h3d_lt_w
  have hfit_m1 : Fits w (1 <<< 3 ^ dim - 1) := hfit_sh1.of_le (Nat.sub_le _ _)
  by_cases hlt : 3 ^ (dim + 1) < 3 ^ h
  · have h3d1_lt_w : 3 ^ (dim + 1) < w := lt_of_lt_of_le hlt h3h_le_w
    have hfit_sh3 : Fits w (1 <<< 3 ^ (dim + 1)) := by
      rw [fits_iff, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) h3d1_lt_w
    have hfit_m3 : Fits w (1 <<< 3 ^ (dim + 1) - 1) := hfit_sh3.of_le (Nat.sub_le _ _)
    have hden_pos : 0 < 1 <<< 3 ^ (dim + 1) - 1 := by
      rw [Nat.shiftLeft_eq, one_mul]
      have hge1 : 1 ≤ 3 ^ (dim + 1) := Nat.one_le_pow (dim + 1) 3 (by decide)
      have : 2 ≤ 2 ^ (3 ^ (dim + 1)) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (3 ^ (dim + 1)) := Nat.pow_le_pow_right (by decide) hge1
      omega
    have hfit_div : Fits w ((2 ^ (3 ^ h) - 1) / (1 <<< 3 ^ (dim + 1) - 1)) := by
      rw [fits_iff]
      have h1 : (2 ^ (3 ^ h) - 1) / (1 <<< 3 ^ (dim + 1) - 1) ≤ 2 ^ (3 ^ h) - 1 :=
        Nat.div_le_self _ _
      have h2 : 2 ^ (3 ^ h) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h3h_le_w
      have h3 : 1 ≤ 2 ^ (3 ^ h) := Nat.one_le_two_pow
      omega
    have hmask_eq : ((2 ^ (3 ^ h) - 1) / (1 <<< 3 ^ (dim + 1) - 1)) * (1 <<< 3 ^ dim - 1) =
        bottomMask h (dim + 1) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
      simpa only [Nat.add_sub_cancel] using (bottomMask_eq_div_mul (h := h) (i := dim + 1)
        (by omega)).symm
    have hfit_mul : Fits w (((2 ^ (3 ^ h) - 1) / (1 <<< 3 ^ (dim + 1) - 1)) *
        (1 <<< 3 ^ dim - 1)) := by
      rw [hmask_eq, fits_iff]
      exact (bottomMask_lt (by omega) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) h3h_le_w)
    unfold bottomMaskCode
    wram_exec [hp.one, hp.pow3h, hp.allOnes, hs1, hs3]
    refine ⟨rfl, by wram_simp; exact hmask_eq, fun i hi ↦ ?_⟩
    have h4 : i ≠ rS4 := fun h ↦ absurd (h ▸ hi) (by decide)
    have h11 : i ≠ rS11 := fun h ↦ absurd (h ▸ hi) (by decide)
    have h12 : i ≠ rS12 := fun h ↦ absurd (h ▸ hi) (by decide)
    wram_simp [h4, h11, h12]
  · have hdim1_eq : dim + 1 = h := by
      by_contra hne
      have hlt_exp : dim + 1 < h := by omega
      exact hlt (Nat.pow_lt_pow_right (by decide) hlt_exp)
    have hmask_eq : 1 <<< 3 ^ dim - 1 = bottomMask h (dim + 1) := by
      rw [Nat.shiftLeft_eq, one_mul, hdim1_eq, bottomMask_top]
      have : h - 1 = dim := by omega
      rw [this]
    unfold bottomMaskCode
    wram_exec [hp.one, hp.pow3h, hs1, hs3]
    refine ⟨rfl, by wram_simp; exact hmask_eq, fun i hi ↦ ?_⟩
    have h4 : i ≠ rS4 := fun h ↦ absurd (h ▸ hi) (by decide)
    have h11 : i ≠ rS11 := fun h ↦ absurd (h ▸ hi) (by decide)
    wram_simp [h4, h11]

private theorem bottomWordStepCode_execWithin {w n dim : ℕ} (isMerge : Bool) (hw : 3 ≤ w)
    (x : Data 28) (hdim : dim < min n (Nat.log 3 w))
    (hs1 : x.regs rS1 = 3 ^ dim) (hs2 : x.regs rS2 = 2 * 3 ^ dim)
    (hs4 : x.regs rS4 = bottomMask (min n (Nat.log 3 w)) (dim + 1))
    (hs7_lt : x.regs rS7 < 2 ^ (3 ^ min n (Nat.log 3 w))) :
    let h := min n (Nat.log 3 w)
    ∃ y, ExecWithin w (bottomWordStepCode isMerge) x y 13 ∧
      y.mem = x.mem ∧
      y.regs rS7 = bottomLayerStep isMerge h (dim + 1) (x.regs rS7) ∧
      (∀ i : Fin 28, i.val < 22 → y.regs i = x.regs i) := by
  intro h
  set sh := 3 ^ dim
  set mask := bottomMask h (dim + 1)
  set v := x.regs rS7
  have h3h_le_w : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have h2pow_le : 2 ^ (3 ^ h) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h3h_le_w
  have hmask_lt : mask < 2 ^ (3 ^ h) := bottomMask_lt (by omega) (by omega)
  have hfit_s : Fits w (v &&& mask) := by
    rw [fits_iff]; exact (Nat.and_le_right.trans_lt hmask_lt).trans_le h2pow_le
  have hfit_vs1 : Fits w (v >>> sh) := by
    rw [fits_iff, Nat.shiftRight_eq_div_pow]
    exact ((Nat.div_le_self _ _).trans_lt hs7_lt).trans_le h2pow_le
  have hfit_t : Fits w ((v >>> sh) &&& mask) := by
    rw [fits_iff]; exact (Nat.and_le_right.trans_lt hmask_lt).trans_le h2pow_le
  have hfit_vs2 : Fits w (v >>> (2 * sh)) := by
    rw [fits_iff, Nat.shiftRight_eq_div_pow]
    exact ((Nat.div_le_self _ _).trans_lt hs7_lt).trans_le h2pow_le
  have hfit_u : Fits w ((v >>> (2 * sh)) &&& mask) := by
    rw [fits_iff]; exact (Nat.and_le_right.trans_lt hmask_lt).trans_le h2pow_le
  have hsub_and : ∀ a k, (a &&& mask).testBit k = true → mask.testBit k = true := by
    intro a k hk; simp only [Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  cases isMerge with
  | true =>
    have hs_lt : v &&& mask < 2 ^ (3 ^ h) := Nat.and_le_right.trans_lt hmask_lt
    have ht_lt : (v >>> sh) &&& mask < 2 ^ (3 ^ h) := Nat.and_le_right.trans_lt hmask_lt
    have hu_lt : (v >>> (2 * sh)) &&& mask < 2 ^ (3 ^ h) := Nat.and_le_right.trans_lt hmask_lt
    have hfit_st : Fits w ((v &&& mask) &&& ((v >>> sh) &&& mask)) := by
      rw [fits_iff]; exact (Nat.and_le_left.trans_lt hs_lt).trans_le h2pow_le
    have hfit_u' : Fits w (((v >>> (2 * sh)) &&& mask) |||
        ((v &&& mask) &&& ((v >>> sh) &&& mask))) := by
      rw [fits_iff]; exact (or_and_lt hs_lt ht_lt hu_lt).trans_le h2pow_le
    have hsh1_lt : ((v >>> sh) &&& mask) <<< sh < 2 ^ (3 ^ h) := by
      simpa only [one_mul, Nat.add_sub_cancel] using
        shiftLeft_submask_lt (h := h) (i := dim + 1) (d := 1) (by omega) (by omega) (by decide)
          (hsub_and _)
    have hfit_sh1 : Fits w (((v >>> sh) &&& mask) <<< sh) := by
      rw [fits_iff]; exact hsh1_lt.trans_le h2pow_le
    have hfit_or1 : Fits w ((v &&& mask) ||| (((v >>> sh) &&& mask) <<< sh)) := by
      rw [fits_iff]; exact (Nat.or_lt_two_pow hs_lt hsh1_lt).trans_le h2pow_le
    have hsh2_lt : (((v >>> (2 * sh)) &&& mask) |||
        ((v &&& mask) &&& ((v >>> sh) &&& mask))) <<< (2 * sh) < 2 ^ (3 ^ h) := by
      refine shiftLeft_submask_lt (h := h) (i := dim + 1) (d := 2) (by omega) (by omega)
        (le_refl 2) fun k hk ↦ ?_
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨_, hm⟩ | ⟨⟨_, hm⟩, _⟩ <;> exact hm
    have hfit_sh2 : Fits w ((((v >>> (2 * sh)) &&& mask) |||
        ((v &&& mask) &&& ((v >>> sh) &&& mask))) <<< (2 * sh)) := by
      rw [fits_iff]; exact hsh2_lt.trans_le h2pow_le
    have hfit_or2 : Fits w (((v &&& mask) ||| (((v >>> sh) &&& mask) <<< sh)) |||
        ((((v >>> (2 * sh)) &&& mask) |||
          ((v &&& mask) &&& ((v >>> sh) &&& mask))) <<< (2 * sh))) := by
      rw [fits_iff]
      exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow hs_lt hsh1_lt) hsh2_lt).trans_le h2pow_le
    unfold bottomWordStepCode
    simp only [↓reduceIte]
    wram_exec [hs1, hs2, hs4]
    refine ⟨rfl, ?_, fun i hi ↦ ?_⟩
    · wram_simp
      rw [bottomLayerStep_true_eq]
      simp only [Nat.add_sub_cancel]
      rfl
    · have h7 : i ≠ rS7 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h8 : i ≠ rS8 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h9 : i ≠ rS9 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h10 : i ≠ rS10 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h11 : i ≠ rS11 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h12 : i ≠ rS12 := fun h ↦ absurd (h ▸ hi) (by decide)
      wram_simp [h7, h8, h9, h10, h11, h12]
  | false =>
    have hs_lt : v &&& mask < 2 ^ (3 ^ h) := Nat.and_le_right.trans_lt hmask_lt
    have ht_lt : (v >>> sh) &&& mask < 2 ^ (3 ^ h) := Nat.and_le_right.trans_lt hmask_lt
    have hfit_su : Fits w ((v &&& mask) &&& ((v >>> (2 * sh)) &&& mask)) := by
      rw [fits_iff]; exact (Nat.and_le_left.trans_lt hs_lt).trans_le h2pow_le
    have hs'_lt : (v &&& mask) ^^^ ((v &&& mask) &&& ((v >>> (2 * sh)) &&& mask)) < 2 ^ (3 ^ h) :=
      xor_and_lt hs_lt
    have hfit_s' : Fits w ((v &&& mask) ^^^ ((v &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) := by
      rw [fits_iff]; exact hs'_lt.trans_le h2pow_le
    have hfit_tu : Fits w (((v >>> sh) &&& mask) &&& ((v >>> (2 * sh)) &&& mask)) := by
      rw [fits_iff]; exact (Nat.and_le_left.trans_lt ht_lt).trans_le h2pow_le
    have hfit_t' : Fits w (((v >>> sh) &&& mask) ^^^
        (((v >>> sh) &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) := by
      rw [fits_iff]; exact (xor_and_lt ht_lt).trans_le h2pow_le
    have hsh1_lt : (((v >>> sh) &&& mask) ^^^
        (((v >>> sh) &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) <<< sh < 2 ^ (3 ^ h) := by
      simpa only [one_mul, Nat.add_sub_cancel] using
        shiftLeft_submask_lt (h := h) (i := dim + 1) (d := 1) (by omega) (by omega) (by decide)
          fun k hk ↦ by
            rw [testBit_xor_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hk
            exact hk.1.2
    have hfit_sh1 : Fits w ((((v >>> sh) &&& mask) ^^^
        (((v >>> sh) &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) <<< sh) := by
      rw [fits_iff]; exact hsh1_lt.trans_le h2pow_le
    have hfit_or1 : Fits w (((v &&& mask) ^^^ ((v &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) |||
        ((((v >>> sh) &&& mask) ^^^
          (((v >>> sh) &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) <<< sh)) := by
      rw [fits_iff]; exact (Nat.or_lt_two_pow hs'_lt hsh1_lt).trans_le h2pow_le
    have hsh2_lt : ((v >>> (2 * sh)) &&& mask) <<< (2 * sh) < 2 ^ (3 ^ h) := by
      simpa only [Nat.add_sub_cancel] using
        shiftLeft_submask_lt (h := h) (i := dim + 1) (d := 2) (by omega) (by omega) (le_refl 2)
          (hsub_and _)
    have hfit_sh2 : Fits w (((v >>> (2 * sh)) &&& mask) <<< (2 * sh)) := by
      rw [fits_iff]; exact hsh2_lt.trans_le h2pow_le
    have hfit_or2 : Fits w ((((v &&& mask) ^^^ ((v &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) |||
        ((((v >>> sh) &&& mask) ^^^
          (((v >>> sh) &&& mask) &&& ((v >>> (2 * sh)) &&& mask))) <<< sh)) |||
        (((v >>> (2 * sh)) &&& mask) <<< (2 * sh))) := by
      rw [fits_iff]
      exact (Nat.or_lt_two_pow (Nat.or_lt_two_pow hs'_lt hsh1_lt) hsh2_lt).trans_le h2pow_le
    unfold bottomWordStepCode
    simp only [Bool.false_eq_true, ↓reduceIte]
    wram_exec [hs1, hs2, hs4]
    refine ⟨rfl, ?_, fun i hi ↦ ?_⟩
    · wram_simp
      rw [bottomLayerStep_false_eq]
      simp only [Nat.add_sub_cancel]
      rfl
    · have h7 : i ≠ rS7 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h8 : i ≠ rS8 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h9 : i ≠ rS9 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h10 : i ≠ rS10 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h11 : i ≠ rS11 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h12 : i ≠ rS12 := fun h ↦ absurd (h ▸ hi) (by decide)
      wram_simp [h7, h8, h9, h10, h11, h12]

/-- **Phases 3 & 5 (`bottomPassCode`) specification**: updates the `3^m` working words from `S` to
`bottomLayerPass isMerge m h S` within `35 * h * 3^m + 4` instructions and strictly `< L` memory
accesses, preserving `ParamsHold`, `mem[outBase]`, and the `< 2^(3^h)` block bound. -/
theorem bottomPassCode_execBounded {w n : ℕ} (isMerge : Bool) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) (x : Data 28) (hp : ParamsHold w n x)
    (S : Fin (3 ^ (n - min n (Nat.log 3 w))) → ℕ)
    (hS_lt : ∀ k, S k < 2 ^ (3 ^ min n (Nat.log 3 w)))
    (hmem_out : x.mem (2 + (2 ^ n + w - 1) / w) = 3 ^ (n - min n (Nat.log 3 w)))
    (hmem_blk : ∀ k : Fin (3 ^ (n - min n (Nat.log 3 w))),
      x.mem (3 + (2 ^ n + w - 1) / w + k.val) = S k) :
    let h := min n (Nat.log 3 w)
    let m := n - h
    let M := (2 ^ n + w - 1) / w
    let L := denseQMCStorageBound w n
    ∃ y, ExecBounded w L (bottomPassCode isMerge) x y (35 * h * 3 ^ m + 4) ∧
      ParamsHold w n y ∧
      y.mem (2 + M) = 3 ^ m ∧
      ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = bottomLayerPass isMerge m h S k := by
  intro h m M L
  have h3h_le_w : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := by
    rw [fits_iff]; have : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hL_eq : L = 3 + M + 3 ^ m := rfl
  have hfit3m : Fits w (3 ^ m) := hfit.of_le (Nat.le_add_left (3 ^ m) (3 + M))
  set x0 := (x.set rS0 0).set rS1 1
  have hx0_p : ParamsHold w n x0 := hp.of_regs_eq fun i hi ↦ by
    have hi0 : i ≠ rS0 := fun heq ↦ absurd (heq ▸ hi) (by decide)
    have hi1 : i ≠ rS1 := fun heq ↦ absurd (heq ▸ hi) (by decide)
    simp only [x0]; wram_simp [hi0, hi1]
  let stAt (dim : ℕ) (k : Fin (3 ^ m)) : ℕ :=
    ((List.range dim).map (· + 1)).foldl (fun acc i ↦ bottomLayerStep isMerge h i acc) (S k)
  have hst_lt : ∀ dim ≤ h, ∀ k, stAt dim k < 2 ^ (3 ^ h) := by
    intro dim
    induction dim with
    | zero => intro _ k; simpa [stAt] using hS_lt k
    | succ dim ih =>
      intro hle k
      have hfold : stAt (dim + 1) k = bottomLayerStep isMerge h (dim + 1) (stAt dim k) := by
        simp [stAt, List.range_succ, List.foldl_append]
      rw [hfold]
      exact bottomLayerStep_lt (by omega) hle isMerge _
  have houter (dim : ℕ) (hdim : dim < h) (y : Data 28) (hyp : ParamsHold w n y)
      (hy0 : y.regs rS0 = dim) (hy1 : y.regs rS1 = 3 ^ dim)
      (hy_out : y.mem (2 + M) = 3 ^ m)
      (hy_blk : ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = stAt dim k) :
      ∃ z, ExecBounded w L (bottomOuterBody isMerge) y z (35 * 3 ^ m - 2) ∧
        ParamsHold w n z ∧ z.regs rS0 = dim + 1 ∧ z.regs rS1 = 3 ^ (dim + 1) ∧
        z.mem (2 + M) = 3 ^ m ∧
        ∀ k : Fin (3 ^ m), z.mem (3 + M + k.val) = stAt (dim + 1) k := by
    set sh := 3 ^ dim
    set sh2 := 2 * sh
    set sh3 := 3 ^ (dim + 1)
    have hsh2_eq : sh + sh = sh2 := by omega
    have hsh3_eq : sh2 + sh = sh3 := by simp [sh3, sh2, sh, pow_succ']; ring
    have hsh3_le_w : sh3 ≤ w := (Nat.pow_le_pow_right (by decide) (by omega)).trans h3h_le_w
    have hfit_sh2 : Fits w sh2 := (fits_self w).of_le (by omega)
    have hfit_sh3 : Fits w sh3 := (fits_self w).of_le hsh3_le_w
    have hpre1 : ExecBounded w L (.op (.bin .add rS2 rS1 rS1)) y (y.set rS2 sh2) 1 := by
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS2) (i := rS1) (j := rS1)
        (x := y) (by simp only [BinOp.eval, hy1, hsh2_eq]; exact hfit_sh2)
      simpa only [BinOp.eval, hy1, hsh2_eq] using hb
    set y1 := y.set rS2 sh2
    have hpre2 : ExecBounded w L (.op (.bin .add rS3 rS2 rS1)) y1 (y1.set rS3 sh3) 1 := by
      have hr2 : y1.regs rS2 = sh2 := by simp only [y1]; wram_simp
      have hr1 : y1.regs rS1 = sh := by simp only [y1]; wram_simp [hy1]
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS3) (i := rS2) (j := rS1)
        (x := y1) (by simp only [BinOp.eval, hr2, hr1, hsh3_eq]; exact hfit_sh3)
      simpa only [BinOp.eval, hr2, hr1, hsh3_eq] using hb
    set y2 := y1.set rS3 sh3
    have hy2_p : ParamsHold w n y2 := hyp.of_regs_eq fun i hi ↦ by
      have h2 : i ≠ rS2 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have h3 : i ≠ rS3 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      simp only [y2, y1]; wram_simp [h2, h3]
    have hy2_1 : y2.regs rS1 = sh := by simp only [y2, y1]; wram_simp [hy1]
    have hy2_3 : y2.regs rS3 = sh3 := by simp only [y2]; wram_simp
    obtain ⟨y3, hy3_ew, hy3_mem, hy3_4, hy3_f⟩ :=
      bottomMaskCode_execWithin hw y2 hy2_p hdim hy2_1 hy2_3
    have hpre3 : ExecBounded w L bottomMaskCode y2 y3 7 :=
      ExecBounded.of_execWithin_regOnly (by decide) hy3_ew
    have hpre4 : ExecBounded (B := .standard) w L (.op (.const rS5 0)) y3 (y3.set rS5 0) 1 :=
      ExecBounded.const hfit0
    set y4 := y3.set rS5 0
    -- Inner loop over blocks `a = 0 .. 3^m - 1`
    let InInv (a : ℕ) (u : Data 28) : Prop :=
      ParamsHold w n u ∧ u.regs rS0 = dim ∧ u.regs rS1 = sh ∧ u.regs rS2 = sh2 ∧
      u.regs rS3 = sh3 ∧ u.regs rS4 = bottomMask h (dim + 1) ∧ u.regs rS5 = a ∧
      u.mem (2 + M) = 3 ^ m ∧
      ∀ k : Fin (3 ^ m), u.mem (3 + M + k.val) =
        if k.val < a then stAt (dim + 1) k else stAt dim k
    have hinner_step (a : ℕ) (ha : a < 3 ^ m) (u : Data 28) (hu : InInv a u) :
        ∃ v, ExecBounded w L (bottomInnerBody isMerge) u v 17 ∧ InInv (a + 1) v := by
      obtain ⟨hup, hu0, hu1, hu2, hu3, hu4, hu5, hu_out, hu_blk⟩ := hu
      have haddr_lt : 3 + M + a < L := by omega
      have hfit_addr : Fits w (3 + M + a) := hfit.of_le (le_of_lt haddr_lt)
      have hfit_a1 : Fits w (a + 1) := hfit3m.of_le ha
      let ka : Fin (3 ^ m) := ⟨a, ha⟩
      have hmem_a : u.mem (3 + M + a) = stAt dim ka := by
        simpa [ka] using hu_blk ka
      have hb1 : ExecBounded w L (.op (.bin .add rS6 rDataBase rS5)) u
          (u.set rS6 (3 + M + a)) 1 := by
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS6) (i := rDataBase)
          (j := rS5) (x := u) (by simp only [BinOp.eval, hup.dataBase, hu5]; exact hfit_addr)
        simpa only [BinOp.eval, hup.dataBase, hu5] using hb
      set u1 := u.set rS6 (3 + M + a)
      have hb2 : ExecBounded (B := .standard) w L (.op (.load rS7 rS6)) u1
          (u1.set rS7 (stAt dim ka)) 1 := by
        have h6 : u1.regs rS6 = 3 + M + a := by simp only [u1]; wram_simp
        have hl := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS7) (a := rS6)
          (x := u1) (by rw [h6]; exact haddr_lt)
        simpa only [h6, u1, Data.set_mem, hmem_a] using hl
      set u2 := u1.set rS7 (stAt dim ka)
      have hu2_1 : u2.regs rS1 = sh := by simp only [u2, u1]; wram_simp [hu1]
      have hu2_2 : u2.regs rS2 = sh2 := by simp only [u2, u1]; wram_simp [hu2]
      have hu2_4 : u2.regs rS4 = bottomMask h (dim + 1) := by simp only [u2, u1]; wram_simp [hu4]
      have hu2_7 : u2.regs rS7 = stAt dim ka := by simp only [u2]; wram_simp
      obtain ⟨u3, hu3_ew, hu3_mem, hu3_7, hu3_f⟩ :=
        bottomWordStepCode_execWithin isMerge hw u2 hdim hu2_1 hu2_2 hu2_4
          (hu2_7 ▸ hst_lt dim (le_of_lt hdim) ka)
      have hb3 : ExecBounded w L (bottomWordStepCode isMerge) u2 u3 13 :=
        ExecBounded.of_execWithin_regOnly (by cases isMerge <;> decide) hu3_ew
      have hst_eq : bottomLayerStep isMerge h (dim + 1) (stAt dim ka) = stAt (dim + 1) ka := by
        simp [stAt, List.range_succ, List.foldl_append]
      have hu3_7' : u3.regs rS7 = stAt (dim + 1) ka := by rw [hu3_7, hu2_7, hst_eq]
      have hu3_6 : u3.regs rS6 = 3 + M + a := by
        rw [hu3_f rS6 (by decide)]; simp only [u2, u1]; wram_simp
      have hb4 : ExecBounded (B := .standard) w L (.op (.store rS6 rS7)) u3
          (u3.write (3 + M + a) (stAt (dim + 1) ka)) 1 := by
        have hs := ExecBounded.store (B := .standard) (w := w) (L := L) (a := rS6) (s := rS7)
          (x := u3) (by rw [hu3_6]; exact haddr_lt)
        simpa only [hu3_6, hu3_7'] using hs
      set u4 := u3.write (3 + M + a) (stAt (dim + 1) ka)
      have hu4_5 : u4.regs rS5 = a := by
        simp only [u4, Data.write_regs]; rw [hu3_f rS5 (by decide)]
        simp only [u2, u1]; wram_simp [hu5]
      have hu4_one : u4.regs rOne = 1 := by
        simp only [u4, Data.write_regs]; rw [hu3_f rOne (by decide)]
        simp only [u2, u1]; wram_simp [hup.one]
      have hb5 : ExecBounded w L (.op (.bin .add rS5 rS5 rOne)) u4 (u4.set rS5 (a + 1)) 1 := by
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS5) (i := rS5) (j := rOne)
          (x := u4) (by simp only [BinOp.eval, hu4_5, hu4_one]; exact hfit_a1)
        simpa only [BinOp.eval, hu4_5, hu4_one] using hb
      set v := u4.set rS5 (a + 1)
      have hv_f : ∀ i : Fin 28, i.val < 20 → v.regs i = u.regs i := by
        intro i hi
        have h5 : i ≠ rS5 := fun h ↦ absurd (h ▸ hi) (by decide)
        have h6 : i ≠ rS6 := fun h ↦ absurd (h ▸ hi) (by decide)
        have h7 : i ≠ rS7 := fun h ↦ absurd (h ▸ hi) (by decide)
        simp only [v]
        rw [show (u4.set rS5 (a + 1)).regs i = u4.regs i by wram_simp [h5],
          show u4.regs i = u3.regs i from rfl, hu3_f i (by omega)]
        simp only [u2, u1]; wram_simp [h6, h7]
      refine ⟨v, (hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5)))).mono (by omega),
        hup.of_regs_eq fun i hi ↦ hv_f i (by omega),
        (hv_f rS0 (by decide)).trans hu0, (hv_f rS1 (by decide)).trans hu1,
        (hv_f rS2 (by decide)).trans hu2, (hv_f rS3 (by decide)).trans hu3,
        (hv_f rS4 (by decide)).trans hu4, by simp only [v]; wram_simp, ?_, fun k ↦ ?_⟩
      · have hne : 2 + M ≠ 3 + M + a := by omega
        simp only [v, u4, Data.set_mem, Data.write_mem, Function.update_of_ne hne, hu3_mem,
          u2, u1, hu_out]
      · simp only [v, u4, Data.set_mem, Data.write_mem]
        by_cases hka : k.val = a
        · have heq_k : k = ka := Fin.ext hka
          subst heq_k
          rw [Function.update_self]
          simp [ka]
        · have hne : 3 + M + k.val ≠ 3 + M + a := by omega
          rw [Function.update_of_ne hne, hu3_mem]
          simp only [u2, u1, Data.set_mem, hu_blk k]
          have hiff : k.val < a ↔ k.val < a + 1 := by omega
          simp only [hiff]
    have hinner_loop : ∀ t ≤ 3 ^ m, ∀ u, InInv (3 ^ m - t) u →
        ∃ v, ExecBounded w L (.loop (.lt rS5 rNumBlk) (bottomInnerBody isMerge)) u v
          (t * 19 + 2) ∧ InInv (3 ^ m) v := by
      intro t
      induction t with
      | zero =>
        intro _ u hu
        have hstop : ¬(Cond.lt rS5 rNumBlk).Holds u := by
          simp only [Cond.holds_lt, hu.1.numBlk, hu.2.2.2.2.2.2.1]
          change ¬(3 ^ m - 0 < 3 ^ m)
          omega
        exact ⟨u, (ExecBounded.loop_exit hstop).mono (by omega), by simpa using hu⟩
      | succ t ih =>
        intro ht u hu
        have ha_lt : 3 ^ m - (t + 1) < 3 ^ m := by omega
        have hcond : (Cond.lt rS5 rNumBlk).Holds u := by
          simp only [Cond.holds_lt, hu.1.numBlk, hu.2.2.2.2.2.2.1]; exact ha_lt
        obtain ⟨u', hu'_eb, hu'_inv⟩ := hinner_step (3 ^ m - (t + 1)) ha_lt u hu
        have hsub : 3 ^ m - (t + 1) + 1 = 3 ^ m - t := by omega
        obtain ⟨v, hv_eb, hv_inv⟩ := ih (by omega) u' (hsub ▸ hu'_inv)
        refine ⟨v, (ExecBounded.loop_iter hcond hu'_eb hv_eb).mono ?_, hv_inv⟩
        ring_nf; omega
    have hy4_inv : InInv 0 y4 := by
      have hf : ∀ i : Fin 28, i.val < 19 → y4.regs i = y2.regs i := fun i hi ↦ by
        have h5 : i ≠ rS5 := fun heq ↦ absurd (heq ▸ hi) (by decide)
        simp only [y4]
        rw [show (y3.set rS5 0).regs i = y3.regs i by wram_simp [h5]]
        exact hy3_f i hi
      refine ⟨hy2_p.of_regs_eq fun i hi ↦ hf i (by omega),
        (hf rS0 (by decide)).trans (by simp only [y2, y1]; wram_simp [hy0]),
        (hf rS1 (by decide)).trans hy2_1,
        (hf rS2 (by decide)).trans (by simp only [y2, y1]; wram_simp),
        (hf rS3 (by decide)).trans hy2_3,
        by simp only [y4]; wram_simp [hy3_4]; rfl, by simp only [y4]; wram_simp,
        by simp only [y4, Data.set_mem, hy3_mem, y2, y1, hy_out], fun k ↦ ?_⟩
      simp only [y4, Data.set_mem, hy3_mem, y2, y1, Nat.not_lt_zero, ↓reduceIte]
      exact hy_blk k
    obtain ⟨y5, hy5_eb, hy5_p, hy5_0, _, _, hy5_3, _, _, hy5_out, hy5_blk⟩ :=
      hinner_loop (3 ^ m) (le_refl _) y4 (by simpa using hy4_inv)
    have hpost1 : ExecBounded (B := .standard) w L (.op (.copy rS1 rS3)) y5 (y5.set rS1 sh3) 1 := by
      simpa only [hy5_3] using ExecBounded.copy (B := .standard) (w := w) (L := L)
        (d := rS1) (s := rS3) (x := y5)
    set y6 := y5.set rS1 sh3
    have hfit_dim1 : Fits w (dim + 1) :=
      (fits_vars_of_storageBound hw hfit).of_le (by omega)
    have hpost2 : ExecBounded w L (.op (.bin .add rS0 rS0 rOne)) y6 (y6.set rS0 (dim + 1)) 1 := by
      have hr0 : y6.regs rS0 = dim := by simp only [y6]; wram_simp [hy5_0]
      have hr1 : y6.regs rOne = 1 := by simp only [y6]; wram_simp [hy5_p.one]
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS0) (i := rS0) (j := rOne)
        (x := y6) (by simp only [BinOp.eval, hr0, hr1]; exact hfit_dim1)
      simpa only [BinOp.eval, hr0, hr1] using hb
    set z := y6.set rS0 (dim + 1)
    have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    refine ⟨z, (hpre1.seq (hpre2.seq (hpre3.seq (hpre4.seq (hy5_eb.seq
        (hpost1.seq hpost2)))))).mono (by omega),
      hy5_p.of_regs_eq fun i hi ↦ ?_,
      by simp only [z]; wram_simp, by simp only [z, y6]; wram_simp, hy5_out, fun k ↦ ?_⟩
    · have h0 : i ≠ rS0 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      have h1 : i ≠ rS1 := fun heq ↦ absurd (heq ▸ hi) (by decide)
      simp only [z, y6]; wram_simp [h0, h1]
    · rw [show z.mem = y5.mem from rfl, hy5_blk k]
      simp [k.isLt]
  -- Outer loop over `dim = 0 .. h - 1`
  let OutInv (dim : ℕ) (y : Data 28) : Prop :=
    ParamsHold w n y ∧ y.regs rS0 = dim ∧ y.regs rS1 = 3 ^ dim ∧
    y.mem (2 + M) = 3 ^ m ∧ ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = stAt dim k
  have houter_loop : ∀ t ≤ h, ∀ y, OutInv (h - t) y →
      ∃ z, ExecBounded w L (.loop (.lt rS0 rH) (bottomOuterBody isMerge)) y z
        (t * (35 * 3 ^ m) + 2) ∧ OutInv h z := by
    intro t
    induction t with
    | zero =>
      intro _ y hy
      have hstop : ¬(Cond.lt rS0 rH).Holds y := by
        simp only [Cond.holds_lt, hy.1.hReg, hy.2.1]; change ¬(h - 0 < h); omega
      exact ⟨y, (ExecBounded.loop_exit hstop).mono (by omega), by simpa using hy⟩
    | succ t ih =>
      intro ht y hy
      have hdim_lt : h - (t + 1) < h := by omega
      have hcond : (Cond.lt rS0 rH).Holds y := by
        simp only [Cond.holds_lt, hy.1.hReg, hy.2.1]; exact hdim_lt
      obtain ⟨u, hu_eb, hu_p, hu_0, hu_1, hu_out, hu_blk⟩ :=
        houter (h - (t + 1)) hdim_lt y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
      have hsub : h - (t + 1) + 1 = h - t := by omega
      have hu_inv : OutInv (h - t) u := by
        refine ⟨hu_p, by omega, by rwa [hsub] at hu_1, hu_out, by rwa [hsub] at hu_blk⟩
      obtain ⟨z, hz_eb, hz_inv⟩ := ih (by omega) u hu_inv
      have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      refine ⟨z, (ExecBounded.loop_iter hcond hu_eb hz_eb).mono ?_, hz_inv⟩
      have h1 : (t + 1) * (35 * 3 ^ m) = t * (35 * 3 ^ m) + 35 * 3 ^ m := by ring
      omega
  have hinv0 : OutInv 0 x0 := ⟨hx0_p, by simp only [x0]; wram_simp,
    by simp only [x0]; wram_simp; rfl,
    hmem_out, fun k ↦ by
      simp only [x0, Data.set_mem, stAt, List.range_zero, List.map_nil, List.foldl_nil]
      exact hmem_blk k⟩
  obtain ⟨y, hy_eb, hy_p, _, _, hy_out, hy_blk⟩ :=
    houter_loop h (le_refl _) x0 (by simpa using hinv0)
  have hfull : ExecBounded w L (bottomPassCode isMerge) x y (1 + (1 + (h * (35 * 3 ^ m) + 2))) :=
    (ExecBounded.const hfit0).seq ((ExecBounded.const hfit1).seq hy_eb)
  refine ⟨y, hfull.mono ?_, hy_p, hy_out, hy_blk⟩
  have : 35 * h * 3 ^ m = h * (35 * 3 ^ m) := by ring
  omega

/-! ### Complete uniform Word-RAM program and Theorem 2 -/

/-- Complete structured Word-RAM code for DenseQMC (Phases 0–5):
Setup → Input Load/Expansion → Top Merge → Bottom Merge → Top Reduce → Bottom Reduce. -/
def denseQMCCode : Code .standard 28 :=
  ram[
    ⟪setupCode⟫;
    ⟪loadCode⟫;
    ⟪topPassCode true⟫;
    ⟪bottomPassCode true⟫;
    ⟪topPassCode false⟫;
    ⟪bottomPassCode false⟫
  ]

/-- **Uniform Word-RAM DenseQMC program** (Theorem 2, `main.tex:830-832`), independent of `n`,
`w`, and `f`: executes `denseQMCCode` and halts returning the output array header `rOutBase`. -/
def denseQMCProgram : Program .standard 28 :=
  denseQMCCode.program rOutBase

/-- Upper bound relating the top-layer block count `3^(n - h)` to `⌈3^n / w⌉` when `3 ≤ w`. -/
theorem pow_three_sub_min_log_le {w n : ℕ} (hw : 3 ≤ w) :
    3 ^ (n - min n (Nat.log 3 w)) ≤ 3 * ((3 ^ n + w - 1) / w) := by
  have hceil_pos : 1 ≤ (3 ^ n + w - 1) / w := by
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
    exact Nat.div_pos (by omega) (by omega)
  by_cases hle : n ≤ Nat.log 3 w
  · rw [min_eq_left hle, Nat.sub_self, pow_zero]; omega
  · rw [min_eq_right (le_of_not_ge hle)]
    set h := Nat.log 3 w
    have hh : h ≤ n := le_of_not_ge hle
    have hw_lt : w < 3 ^ (h + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) w
    have hmul_lt : 3 ^ (n - h) * w < 3 * 3 ^ n := by
      calc 3 ^ (n - h) * w < 3 ^ (n - h) * 3 ^ (h + 1) :=
            Nat.mul_lt_mul_of_pos_left hw_lt (by positivity)
        _ = 3 * (3 ^ (n - h) * 3 ^ h) := by rw [pow_succ']; ring
        _ = 3 * 3 ^ n := by rw [← pow_add, Nat.sub_add_cancel hh]
    have hceil_mul : 3 ^ n ≤ (3 ^ n + w - 1) / w * w := by
      have hdm := Nat.div_add_mod (3 ^ n + w - 1) w
      have hml := Nat.mod_lt (3 ^ n + w - 1) (by omega : 0 < w)
      rw [mul_comm]; omega
    have hlt_w : 3 ^ (n - h) * w < 3 * ((3 ^ n + w - 1) / w) * w := by nlinarith
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt_w)

/-- The working storage frontier `denseQMCStorageBound w n` is bounded by `7 · ⌈3^n / w⌉`. -/
theorem storageBound_le_ceil {w n : ℕ} (hw : 3 ≤ w) :
    denseQMCStorageBound w n ≤ 7 * ((3 ^ n + w - 1) / w) := by
  rw [denseQMCStorageBound_eq]
  have h1 : 1 ≤ (3 ^ n + w - 1) / w :=
    Nat.div_pos (by have := Nat.one_le_pow n 3 (by decide); omega) (by omega)
  have hM : (2 ^ n + w - 1) / w ≤ (3 ^ n + w - 1) / w :=
    Nat.div_le_div_right (by have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n; omega)
  have hblk := pow_three_sub_min_log_le (n := n) hw
  omega

/-- Sufficient logarithmic word-width condition `max 3 (2 * n + 2) ≤ w` ensuring
`Fits w (denseQMCStorageBound w n)` (matching the standard Word-RAM assumption `w = Ω(n)`). -/
theorem theorem2_word_width_sufficient {w n : ℕ} (hw3 : 3 ≤ w) (hwn : 2 * n + 2 ≤ w) :
    Fits w (denseQMCStorageBound w n) := by
  rw [fits_iff, denseQMCStorageBound_eq]
  have hM : (2 ^ n + w - 1) / w ≤ 2 ^ n := by
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hle1 : 2 ^ n * 1 ≤ 2 ^ n * w := Nat.mul_le_mul_left _ (by omega)
    have hmul : (2 ^ n + 1) * w = 2 ^ n * w + w := by ring
    have hlt : 2 ^ n + w - 1 < (2 ^ n + 1) * w := by omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)
  have h3m : 3 ^ (n - min n (Nat.log 3 w)) ≤ 3 ^ n :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h3n_le : 3 ^ n ≤ 2 ^ (2 * n) := by
    calc 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
      _ = (2 ^ 2) ^ n := by norm_num
      _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
  have h2n_le : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4pow : 4 * 2 ^ (2 * n) = 2 ^ (2 * n + 2) := by
    rw [pow_add]; norm_num; ring
  have hpow_le : 2 ^ (2 * n + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwn
  by_cases hn : n = 0
  · subst hn
    have : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw3
    have : (2 ^ 0 + w - 1) / w = 1 := by
      have : 1 + w - 1 = w := by omega
      rw [pow_zero, this, Nat.div_self (by omega)]
    omega
  · have h2pos : 4 ≤ 2 ^ (2 * n) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **Theorem 2** (, `main.tex:830-832`): for every `n : ℕ`, word width `w ≥ 3`
with `Fits w (denseQMCStorageBound w n)`, and Boolean function `f : Cslib.BooleanFunction n`, the
single uniform Word-RAM program `denseQMCProgram`, started on the standard packed `w`-bit truth
table `encodeTruthTable w n f`, halts cleanly with:
1. every memory access strictly below `L = denseQMCStorageBound w n ≤ 7 · ⌈3^n / w⌉`,
2. output array `outputWords` of length `3^(n - h)` (`h = min n (Nat.log 3 w)`),
3. exact prime-implicant indicator bits: for every `s : Minterm n`,
   `(outputWords[ρ(s) / 3^h]).testBit (ρ(s) % 3^h) = decide (IsPrimeImplicant f s)`,
4. instruction count `steps ≤ 193 * (n + 1) * 3^(n - h) ≤ 579 * (n + 1) * ⌈3^n / w⌉`. -/
theorem theorem2_denseqmc_wordram {w n : ℕ} (f : Cslib.BooleanFunction n) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) :
    let h := min n (Nat.log 3 w)
    let m := n - h
    let L := denseQMCStorageBound w n
    ∃ (y : Data 28) (steps : ℕ) (outputWords : List ℕ),
      ExecBounded w L denseQMCCode (.init (encodeTruthTable w n f)) y
        (193 * (n + 1) * 3 ^ m) ∧
      ExecutesList w denseQMCProgram (.init (encodeTruthTable w n f)) outputWords steps ∧
      steps ≤ 193 * (n + 1) * 3 ^ m ∧
      steps ≤ 579 * (n + 1) * ((3 ^ n + w - 1) / w) ∧
      L ≤ 7 * ((3 ^ n + w - 1) / w) ∧
      ∃ hlen : outputWords.length = 3 ^ m,
        ∀ s : Minterm n,
          (outputWords[rhoVal s / 3 ^ h]'(by
            have hh : h ≤ n := min_le_left _ _
            have hlt : rhoVal s / 3 ^ h < 3 ^ m := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hh]
              exact rhoVal_lt s
            rw [hlen]; exact hlt)).testBit (rhoVal s % 3 ^ h) =
            decide (IsPrimeImplicant f s) := by
  intro h m L
  set hh : h ≤ n := min_le_left _ _
  set M := (2 ^ n + w - 1) / w
  set fRot : Cslib.BooleanFunction n := fun z ↦ f (z ∘ rotBlock hh)
  -- Phase 0: Setup
  obtain ⟨y0, hy0_eb, hy0_p, hy0_mem⟩ := setupCode_execBounded f hw hfit
  have hy0_in : ∀ q (hq : q < M), y0.mem (2 + q) =
      (encodeTruthTable w n f)[1 + q]'(by rw [encodeTruthTable_length]; omega) := by
    intro q hq
    have hne : 2 + q ≠ 2 + M := by omega
    rw [hy0_mem, Function.update_of_ne hne]
    have hsucc : 2 + q = (1 + q) + 1 := by omega
    rw [hsucc, Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [encodeTruthTable_length]; omega)]
    rfl
  have hy0_out : y0.mem (2 + M) = 3 ^ m := by
    rw [hy0_mem, Function.update_self]
  have hy0_zero : ∀ k < 3 ^ m, y0.mem (3 + M + k) = 0 := by
    intro k _
    have hne : 3 + M + k ≠ 2 + M := by omega
    rw [hy0_mem, Function.update_of_ne hne]
    have hsucc : 3 + M + k = (2 + M + k) + 1 := by omega
    rw [hsucc, Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [encodeTruthTable_length]; omega)]
    rfl
  -- Phase 1: Input expansion and loading
  obtain ⟨y1, hy1_eb, hy1_p, hy1_out, hy1_blk⟩ :=
    loadCode_execBounded f hw hfit y0 hy0_p hy0_in hy0_out hy0_zero
  set s0 := boolToTwoLayer hh (supportIndicator fRot)
  have hs0_lt : ∀ k, s0 k < 2 ^ (3 ^ h) := fun k ↦ boolToTwoLayer_lt hh _ k
  -- Phase 2: Top-layer Merge
  obtain ⟨y2, hy2_eb, hy2_p, hy2_out, hy2_blk⟩ :=
    topPassCode_execBounded true hw hfit y1 hy1_p s0 hs0_lt hy1_out hy1_blk
  set s1 := topLayerPass true m s0
  have hs1_lt : ∀ k, s1 k < 2 ^ (3 ^ h) := fun k ↦ topLayerPass_lt true hs0_lt k
  -- Phase 3: Bottom-layer Merge
  obtain ⟨y3, hy3_eb, hy3_p, hy3_out, hy3_blk⟩ :=
    bottomPassCode_execBounded true hw hfit y2 hy2_p s1 hs1_lt hy2_out hy2_blk
  set s2 := bottomLayerPass true m h s1
  have hs2_lt : ∀ k, s2 k < 2 ^ (3 ^ h) := fun k ↦ bottomLayerBlockPass_lt true (hs1_lt k)
  -- Phase 4: Top-layer Reduce
  obtain ⟨y4, hy4_eb, hy4_p, hy4_out, hy4_blk⟩ :=
    topPassCode_execBounded false hw hfit y3 hy3_p s2 hs2_lt hy3_out hy3_blk
  set s3 := topLayerPass false m s2
  have hs3_lt : ∀ k, s3 k < 2 ^ (3 ^ h) := fun k ↦ topLayerPass_lt false hs2_lt k
  -- Phase 5: Bottom-layer Reduce
  obtain ⟨y5, hy5_eb, hy5_p, hy5_out, hy5_blk⟩ :=
    bottomPassCode_execBounded false hw hfit y4 hy4_p s3 hs3_lt hy4_out hy4_blk
  -- Step bound combination
  have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2m_le_3m : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
  have hm_add_h : m + h = n := Nat.sub_add_cancel hh
  have htotal_bound :
      (11 * n + 33) + (2 ^ m * (16 * n + 32) + 7) +
      (16 * m * 3 ^ m + 4) + (35 * h * 3 ^ m + 4) +
      (16 * m * 3 ^ m + 4) + (35 * h * 3 ^ m + 4) + 1 ≤
      193 * (n + 1) * 3 ^ m := by
    have h1 : 2 ^ m * (16 * n + 32) ≤ 3 ^ m * (16 * n + 32) := Nat.mul_le_mul_right _ h2m_le_3m
    have h2 : 11 * n + 57 ≤ (11 * n + 57) * 3 ^ m := Nat.le_mul_of_pos_right _ h3m_pos
    have h3 : 32 * m * 3 ^ m + 70 * h * 3 ^ m ≤ 70 * n * 3 ^ m := by
      have : 32 * m + 70 * h ≤ 70 * (m + h) := by omega
      rw [hm_add_h] at this
      calc 32 * m * 3 ^ m + 70 * h * 3 ^ m = (32 * m + 70 * h) * 3 ^ m := by ring
        _ ≤ 70 * n * 3 ^ m := Nat.mul_le_mul_right _ this
    nlinarith
  have hall_eb : ExecBounded w L denseQMCCode (.init (encodeTruthTable w n f)) y5
      (193 * (n + 1) * 3 ^ m - 1) :=
    (hy0_eb.seq (hy1_eb.seq (hy2_eb.seq (hy3_eb.seq (hy4_eb.seq hy5_eb))))).mono (by
      dsimp only [h, m] at htotal_bound ⊢; omega)
  have hall_eb' : ExecBounded w L denseQMCCode (.init (encodeTruthTable w n f)) y5
      (193 * (n + 1) * 3 ^ m) := hall_eb.mono (Nat.sub_le _ _)
  obtain ⟨t, ht_le, he⟩ := hall_eb.toExecWithin
  set outputWords := outputList y5.mem (y5.regs rOutBase)
  have hlen : outputWords.length = 3 ^ m := by
    simp only [outputWords, length_outputList, hy5_p.outBase, hy5_out]; rfl
  have hfit_out : Fits w (y5.regs rOutBase + outputWords.length) := by
    rw [hy5_p.outBase, hlen]
    exact hfit.of_le (by rw [denseQMCStorageBound_eq]; dsimp only [m, h]; omega)
  have hexec_list : ExecutesList w denseQMCProgram (.init (encodeTruthTable w n f))
      outputWords (t + 1) :=
    he.executesList rOutBase hfit_out
  have hsteps_le : t + 1 ≤ 193 * (n + 1) * 3 ^ m := by
    have hpos : 1 ≤ 193 * (n + 1) * 3 ^ m := by nlinarith
    omega
  have hsteps_ceil : t + 1 ≤ 579 * (n + 1) * ((3 ^ n + w - 1) / w) := by
    have hblk := pow_three_sub_min_log_le (n := n) hw
    calc t + 1 ≤ 193 * (n + 1) * 3 ^ m := hsteps_le
      _ ≤ 193 * (n + 1) * (3 * ((3 ^ n + w - 1) / w)) := Nat.mul_le_mul_left _ hblk
      _ = 579 * (n + 1) * ((3 ^ n + w - 1) / w) := by ring
  refine ⟨y5, t + 1, outputWords, hall_eb', hexec_list, hsteps_le, hsteps_ceil,
    storageBound_le_ceil hw, hlen, fun s ↦ ?_⟩
  have hq_lt : rhoVal s / 3 ^ h < 3 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hh]
    exact rhoVal_lt s
  have hget : outputWords[rhoVal s / 3 ^ h]'(by rw [hlen]; exact hq_lt) =
      bitsliceDenseQMC hh fRot ⟨rhoVal s / 3 ^ h, hq_lt⟩ := by
    simp only [outputWords, getElem_outputList, hy5_p.outBase]
    have haddr : 2 + M + 1 + rhoVal s / 3 ^ h = 3 + M + rhoVal s / 3 ^ h := by omega
    rw [haddr]
    exact hy5_blk ⟨rhoVal s / 3 ^ h, hq_lt⟩
  rw [hget]
  exact testBit_bitsliceDenseQMC_rot hh f s

/-- **Theorem 2 asymptotic Word-RAM bounds** (`main.tex:830-832`): in the standard regime `1 ≤ n`
and `3 ≤ w ≤ 3^n` (with `Fits w (denseQMCStorageBound w n)`), `denseQMCProgram` computes all prime
implicants of `f` in at most `2316 * (3^n * n / w)` (`O(3^n · n / w)`) Word-RAM operations and
`14 * (3^n / w)` (`O(3^n / w)`) words of storage. -/
theorem theorem2_denseqmc_wordram_asymptotic {w n : ℕ} (f : Cslib.BooleanFunction n)
    (hn : 1 ≤ n) (hw : 3 ≤ w) (hw_le : w ≤ 3 ^ n)
    (hfit : Fits w (denseQMCStorageBound w n)) :
    let h := min n (Nat.log 3 w)
    let m := n - h
    let L := denseQMCStorageBound w n
    ∃ (steps : ℕ) (outputWords : List ℕ),
      ExecutesList w denseQMCProgram (.init (encodeTruthTable w n f)) outputWords steps ∧
      steps ≤ 2316 * (3 ^ n * n / w) ∧
      L ≤ 14 * (3 ^ n / w) ∧
      ∃ hlen : outputWords.length = 3 ^ m,
        ∀ s : Minterm n,
          (outputWords[rhoVal s / 3 ^ h]'(by
            have hh : h ≤ n := min_le_left _ _
            have hlt : rhoVal s / 3 ^ h < 3 ^ m := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hh]
              exact rhoVal_lt s
            rw [hlen]; exact hlt)).testBit (rhoVal s % 3 ^ h) =
            decide (IsPrimeImplicant f s) := by
  intro h m L
  obtain ⟨_, steps, outputWords, _, hexec, _, hsteps_ceil, hL_ceil, hlen, hbits⟩ :=
    theorem2_denseqmc_wordram f hw hfit
  have hdiv_pos : 1 ≤ 3 ^ n / w := Nat.div_pos hw_le (by omega)
  have hceil_le : (3 ^ n + w - 1) / w ≤ 2 * (3 ^ n / w) := by
    have h1 : (3 ^ n + w - 1) / w ≤ (3 ^ n + w) / w := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega : 0 < w)] at h1
    omega
  have hmul_div : n * (3 ^ n / w) ≤ 3 ^ n * n / w := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < w)]
    have h1 : 3 ^ n / w * w ≤ 3 ^ n := Nat.div_mul_le_self _ _
    calc n * (3 ^ n / w) * w = (3 ^ n / w * w) * n := by ring
      _ ≤ 3 ^ n * n := Nat.mul_le_mul_right n h1
  have hsteps_asymp : steps ≤ 2316 * (3 ^ n * n / w) := by
    calc steps ≤ 579 * (n + 1) * ((3 ^ n + w - 1) / w) := hsteps_ceil
      _ ≤ 579 * (2 * n) * (2 * (3 ^ n / w)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hceil_le
      _ = 2316 * (n * (3 ^ n / w)) := by ring
      _ ≤ 2316 * (3 ^ n * n / w) := Nat.mul_le_mul_left _ hmul_div
  have hL_asymp : L ≤ 14 * (3 ^ n / w) := by
    calc L ≤ 7 * ((3 ^ n + w - 1) / w) := hL_ceil
      _ ≤ 7 * (2 * (3 ^ n / w)) := Nat.mul_le_mul_left _ hceil_le
      _ = 14 * (3 ^ n / w) := by ring
  exact ⟨steps, outputWords, hexec, hsteps_asymp, hL_asymp, hlen, hbits⟩

/-! ### Non-degenerate joint-hypothesis non-vacuity witness for Theorem 2 -/

/-- 3-variable majority function `Maj(x₀, x₁, x₂)` used as a non-degenerate witness for Theorem 2.
-/
def majority3 : Cslib.BooleanFunction 3 :=
  fun x ↦ (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- **Joint-hypothesis non-vacuity witness for Theorem 2** on 3-variable majority at `n = 3, w = 10`
(`h = 2`, `m = 1`, exercising both top and bottom bit-slice layers simultaneously): certifies all
asymptotic hypotheses (`1 ≤ n`, `3 ≤ w ≤ 3^n`, `Fits w (denseQMCStorageBound w n)`), `InputFits`,
and distinguishes a genuine prime implicant `(1, 1, *)` (`true`) from a non-prime implicant
`(1, 1, 1)` (`false`) and a non-implicant `(0, 0, *)` (`false`). -/
theorem theorem2_nonvacuity_majority3 :
    let w := 10
    let n := 3
    1 ≤ n ∧ 3 ≤ w ∧ w ≤ 3 ^ n ∧
    Fits w (denseQMCStorageBound w n) ∧
    InputFits w (encodeTruthTable w n majority3) ∧
    ∃ (steps : ℕ) (outputWords : List ℕ),
      ExecutesList w denseQMCProgram (.init (encodeTruthTable w n majority3)) outputWords steps ∧
      steps ≤ 2316 * (3 ^ n * n / w) ∧
      denseQMCStorageBound w n ≤ 14 * (3 ^ n / w) ∧
      ∃ hlen : outputWords.length = 3,
        (outputWords[2]'(by omega)).testBit 4 = true ∧
        (outputWords[1]'(by omega)).testBit 4 = false ∧
        (outputWords[2]'(by omega)).testBit 0 = false := by
  have hlog : Nat.log 3 10 = 2 := by decide
  have hfit : Fits 10 (denseQMCStorageBound 10 3) :=
    theorem2_word_width_sufficient (by decide) (by decide)
  have hin : InputFits 10 (encodeTruthTable 10 3 majority3) :=
    inputFits_encodeTruthTable majority3 (by decide) hfit
  obtain ⟨steps, outputWords, hexec, hsteps, hL, hlen, hbits⟩ :=
    theorem2_denseqmc_wordram_asymptotic majority3 (by decide) (by decide) (by decide) hfit
  have hlen3 : outputWords.length = 3 := by simpa [hlog] using hlen
  let sPrime : Minterm 3 := ![.one, .one, .star]
  let sNonPrime : Minterm 3 := ![.one, .one, .one]
  let sNonImp : Minterm 3 := ![.zero, .zero, .star]
  have hprime : IsPrimeImplicant majority3 sPrime := by decide
  have hnonprime : ¬IsPrimeImplicant majority3 sNonPrime := by decide
  have hnonimp : ¬IsPrimeImplicant majority3 sNonImp := by decide
  have hrho_p : rhoVal sPrime = 22 := by decide
  have hrho_np : rhoVal sNonPrime = 13 := by decide
  have hrho_ni : rhoVal sNonImp = 18 := by decide
  have hb_p : (outputWords[2]'(by omega)).testBit 4 = true := by
    have hb := hbits sPrime
    simp only [hlog, hrho_p, hprime, decide_true] at hb
    exact hb
  have hb_np : (outputWords[1]'(by omega)).testBit 4 = false := by
    have hb := hbits sNonPrime
    simp only [hlog, hrho_np, hnonprime, decide_false] at hb
    exact hb
  have hb_ni : (outputWords[2]'(by omega)).testBit 0 = false := by
    have hb := hbits sNonImp
    simp only [hlog, hrho_ni, hnonimp, decide_false] at hb
    exact hb
  exact ⟨by decide, by decide, by decide, hfit, hin, steps, outputWords, hexec, hsteps, hL,
    hlen3, hb_p, hb_np, hb_ni⟩

end Papers.arxiv_2302_10083
