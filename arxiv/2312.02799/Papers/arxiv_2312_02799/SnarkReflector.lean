/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_02799.BitboardWitness

/-!
# Snark Stable Glider Reflector and Local Separation Certificates

Formalizes the Snark stable 90-degree glider reflector (`25 × 30` local bounding box) from
Section 2.5.2 of `omniperiodicity.tex` (`arXiv:2312.02799v1`,
lines 470–492), including:

* `bareSnarkConfig`: the `49`-cell bare Snark still life.
* `gPreConfig`, `gOut`: the incoming pre-collision glider and outgoing 90-degree reflected glider
  trajectory.
* `reflConfig`: the `30`-generation Snark reflection orbit from `bareSnarkConfig ∪ gPreConfig` to
  `bareSnarkConfig ∪ gOut 0`.
* `gInLocal`: the incoming glider sequence leading up to `gPreConfig` at `u = 0`.
* Local bounding-box, upper-right-region, witness-cell `(17, 11)`, and `3`-separation certificates
  for assembling parametric Snark loops of all periods `p ≥ 44`.

## Main declarations

* `Papers.arxiv_2312_02799.bareSnarkConfig`
* `Papers.arxiv_2312_02799.isStillLife_bareSnark`
* `Papers.arxiv_2312_02799.gOut`
* `Papers.arxiv_2312_02799.reflConfig`
* `Papers.arxiv_2312_02799.gInLocal`
* `Papers.arxiv_2312_02799.isSeparated_reflConfig_gOut`
* `Papers.arxiv_2312_02799.isSeparated_reflConfig_gInLocal`

## Source correspondence

* Section 2.5.2 (`The Snark`, line 471; `Snark loop` theorem, lines 483–492).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_02799

/-! ### Bitmask and 25 × 30 coordinate helpers -/

private def bboxMask25_30 : ℕ :=
  (2 ^ 25) ^ 4 * Dynamics.mkInteriorMaskGo (2 ^ 25) ((2 ^ 19 - 1) * 4) 23

private def llMask25_30 : ℕ :=
  Dynamics.mkInteriorMaskGo (2 ^ 25) (2 ^ 10 - 1) 9

private lemma testBit_mkInteriorMaskGo_local {W rowM : ℕ} (hW : 0 < W) (hrow : rowM < 2 ^ W) :
    ∀ n m, (Dynamics.mkInteriorMaskGo (2 ^ W) rowM n).testBit m =
      (decide (m / W < n) && rowM.testBit (m % W))
  | 0, m => by
    simp only [Dynamics.mkInteriorMaskGo_zero, Nat.zero_testBit, Nat.not_lt_zero, decide_false,
      Bool.false_and]
  | n + 1, m => by
    rw [Dynamics.mkInteriorMaskGo_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hrow]
    by_cases hm : m < W
    · simp only [hm, ↓reduceIte, Nat.div_eq_of_lt hm, Nat.zero_lt_succ, decide_true, Bool.true_and,
        Nat.mod_eq_of_lt hm]
    · have hdiv : m / W = (m - W) / W + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hm)]
        exact Nat.add_div_right (m - W) hW
      have hmod : m % W = (m - W) % W := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hm)]
        exact Nat.add_mod_right (m - W) W
      simp only [hm, ↓reduceIte, testBit_mkInteriorMaskGo_local hW hrow n (m - W), hdiv,
        Nat.add_lt_add_iff_right, hmod]

private lemma testBit_bboxMask25_30 {k : ℕ} :
    bboxMask25_30.testBit k = true ↔
      4 ≤ k / 25 ∧ k / 25 ≤ 26 ∧ 2 ≤ k % 25 ∧ k % 25 ≤ 20 := by
  have hrow : (2 ^ 19 - 1) * 4 < 2 ^ 25 := by decide
  have hrow_bit : ∀ j : ℕ, (((2 ^ 19 - 1) * 4).testBit j = true) ↔ 2 ≤ j ∧ j ≤ 20 := by
    intro j
    rw [show (2 ^ 19 - 1) * 4 = (2 ^ 19 - 1) * 2 ^ 2 by rfl, Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  rw [bboxMask25_30, show (2 ^ 25) ^ 4 = 2 ^ 100 by norm_num, Nat.testBit_two_pow_mul,
    testBit_mkInteriorMaskGo_local (by decide : 0 < 25) hrow, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, hrow_bit]
  by_cases hle : 100 ≤ k
  · omega
  · simp only [hle, false_and, false_iff]
    omega

private lemma testBit_llMask25_30 {k : ℕ} :
    llMask25_30.testBit k = true ↔ k / 25 < 9 ∧ k % 25 < 10 := by
  have hrow : 2 ^ 10 - 1 < 2 ^ 25 := by decide
  rw [llMask25_30, testBit_mkInteriorMaskGo_local (by decide : 0 < 25) hrow, Bool.and_eq_true,
    decide_eq_true_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private lemma decodeBitboard_bbox_of_and {g : ℕ} (hg : g &&& bboxMask25_30 = g) {c : ℤ × ℤ}
    (hc : Dynamics.decodeBitboard 25 30 g c = true) :
    2 ≤ c.1 ∧ c.1 ≤ 20 ∧ 4 ≤ c.2 ∧ c.2 ≤ 26 := by
  by_cases hmem : 0 ≤ c.1 ∧ c.1 < 25 ∧ 0 ≤ c.2 ∧ c.2 < 30
  · rw [Dynamics.decodeBitboard_apply_of_mem hmem] at hc
    rw [← hg, Nat.testBit_and, Bool.and_eq_true] at hc
    obtain ⟨hy1, hy2, hx1, hx2⟩ := testBit_bboxMask25_30.mp hc.2
    have hcx : c.1.toNat < 25 := by omega
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 25), Nat.div_eq_of_lt hcx,
      Nat.add_zero] at hy1 hy2
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcx] at hx1 hx2
    omega
  · rw [Dynamics.decodeBitboard_apply_of_not_mem hmem] at hc
    exact absurd hc Bool.false_ne_true

private lemma decodeBitboard_ur_of_and {g : ℕ} (hg : g &&& llMask25_30 = 0) {c : ℤ × ℤ}
    (hc : Dynamics.decodeBitboard 25 30 g c = true) :
    10 ≤ c.1 ∨ 9 ≤ c.2 := by
  by_cases hmem : 0 ≤ c.1 ∧ c.1 < 25 ∧ 0 ≤ c.2 ∧ c.2 < 30
  · rw [Dynamics.decodeBitboard_apply_of_mem hmem] at hc
    have hz : (g &&& llMask25_30).testBit (c.2.toNat * 25 + c.1.toNat) = false := by
      rw [hg, Nat.zero_testBit]
    rw [Nat.testBit_and, hc, Bool.true_and] at hz
    have hnot : ¬(c.2.toNat * 25 + c.1.toNat) / 25 < 9 ∨
        ¬(c.2.toNat * 25 + c.1.toNat) % 25 < 10 := by
      by_contra hall
      push Not at hall
      have := testBit_llMask25_30.mpr hall
      rw [this] at hz
      exact Bool.false_ne_true hz.symm
    have hcx : c.1.toNat < 25 := by omega
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 25), Nat.div_eq_of_lt hcx,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hcx] at hnot
    omega
  · rw [Dynamics.decodeBitboard_apply_of_not_mem hmem] at hc
    exact absurd hc Bool.false_ne_true

private lemma testBit_one_shiftLeft (n m : ℕ) : (1 <<< n).testBit m = decide (n = m) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private lemma testBit_eq_false_of_and_one_shiftLeft {g k : ℕ}
    (h : g &&& (1 <<< k) = 0) : g.testBit k = false := by
  have h1 : (g &&& (1 <<< k)).testBit k = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_and, testBit_one_shiftLeft, decide_eq_true rfl, Bool.and_true] at h1
  exact h1

private lemma decodeBitboard_or {W H a b : ℕ} :
    Dynamics.decodeBitboard W H (a ||| b) =
      Dynamics.configUnion (Dynamics.decodeBitboard W H a) (Dynamics.decodeBitboard W H b) := by
  funext c
  rw [Dynamics.configUnion_apply]
  by_cases hmem : 0 ≤ c.1 ∧ c.1 < W ∧ 0 ≤ c.2 ∧ c.2 < H
  · simp only [Dynamics.decodeBitboard_apply_of_mem hmem, Nat.testBit_or]
  · simp only [Dynamics.decodeBitboard_apply_of_not_mem hmem, Bool.or_false]

/-! ### Bare Snark still life -/

/-- Packed `25 × 30` bitboard for the `49`-cell bare Snark still life. -/
@[expose] def bareSnarkBitboard : ℕ :=
  (0x600000100000700000200000000000000000000000000000
    ||| (0x80000000000000018001808000c1400000c000000000000000000000000 <<< 256)
    ||| (0x300000280006100009378006aa40005500002b <<< 512))

/-- The bare Snark still life decoded onto `ℤ × ℤ → Bool`. -/
@[expose] def bareSnarkConfig : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 25 30 bareSnarkBitboard

/-- Definitional expansion of `bareSnarkConfig`. -/
theorem bareSnarkConfig_def :
    bareSnarkConfig = Dynamics.decodeBitboard 25 30 bareSnarkBitboard := rfl

private lemma bareSnark_check :
    checkOscillator 25 30 1 bareSnarkBitboard [bareSnarkBitboard] = true := rfl

/-- `bareSnarkConfig` is a still life of `Dynamics.conwayLife`. -/
theorem isStillLife_bareSnark :
    Dynamics.IsStillLife Dynamics.conwayLife bareSnarkConfig := by
  rw [bareSnarkConfig_def, Dynamics.isStillLife_def]
  exact isFiniteOscillator_decodeBitboard_of_check bareSnark_check

/-- `bareSnarkConfig` is fixed by `Dynamics.conwayLife`. -/
theorem conwayLife_bareSnark :
    Dynamics.conwayLife bareSnarkConfig = bareSnarkConfig :=
  (Dynamics.isStillLife_iff.mp isStillLife_bareSnark).2.2

/-- `bareSnarkConfig` has finite support. -/
theorem isFinitePattern_bareSnark :
    Dynamics.IsFinitePattern bareSnarkConfig :=
  Dynamics.decodeBitboard_finite 25 30 bareSnarkBitboard

private lemma bareSnark_bbox_check :
    (bareSnarkBitboard &&& bboxMask25_30 == bareSnarkBitboard) = true := rfl

private lemma bareSnark_ll_check :
    (bareSnarkBitboard &&& llMask25_30 == 0) = true := rfl

/-- Every live cell of `bareSnarkConfig` lies inside `[2, 20] × [4, 26]`. -/
theorem bareSnarkConfig_mem_bbox {c : ℤ × ℤ} (hc : bareSnarkConfig c = true) :
    2 ≤ c.1 ∧ c.1 ≤ 20 ∧ 4 ≤ c.2 ∧ c.2 ≤ 26 :=
  decodeBitboard_bbox_of_and (beq_iff_eq.mp bareSnark_bbox_check) hc

/-- Every live cell of `bareSnarkConfig` lies outside `[0, 9] × [0, 8]`, satisfying
`10 ≤ c.1 ∨ 9 ≤ c.2`. -/
theorem bareSnarkConfig_mem_ur {c : ℤ × ℤ} (hc : bareSnarkConfig c = true) :
    10 ≤ c.1 ∨ 9 ≤ c.2 :=
  decodeBitboard_ur_of_and (beq_iff_eq.mp bareSnark_ll_check) hc

/-- Cell `(17, 11)` is dead in `bareSnarkConfig`. -/
theorem bareSnarkConfig_17_11_eq_false : bareSnarkConfig (17, 11) = false := by
  rw [bareSnarkConfig_def, Dynamics.decodeBitboard_apply_of_mem (by omega)]
  rfl

/-! ### Incoming pre-collision glider and outgoing glider trajectory -/

/-- The `5`-cell incoming glider finset just before colliding with `bareSnarkConfig`. -/
@[expose] def gPreFinset : Finset (ℤ × ℤ) :=
  {(11, 12), (12, 10), (12, 12), (13, 11), (13, 12)}

/-- Incoming glider configuration `gPreConfig` decoded from `gPreFinset`. -/
@[expose] def gPreConfig : ℤ × ℤ → Bool :=
  Dynamics.patternOfFinset gPreFinset

/-- Definitional expansion of `gPreConfig`. -/
theorem gPreConfig_def : gPreConfig = Dynamics.patternOfFinset gPreFinset := rfl

/-- Evaluation of `gPreConfig` at a cell `c`. -/
@[simp] theorem gPreConfig_apply (c : ℤ × ℤ) :
    gPreConfig c = decide (c ∈ gPreFinset) := rfl

/-- `gPreConfig` has finite support. -/
theorem isFinitePattern_gPreConfig : Dynamics.IsFinitePattern gPreConfig :=
  Dynamics.isFinitePattern_patternOfFinset gPreFinset

/-- The four phases of the glider exiting `bareSnarkConfig` to the southeast `(1, -1)`. -/
@[expose] def gExitFinset : ℕ → Finset (ℤ × ℤ)
  | 0 => {(17, 11), (18, 10), (19, 10), (19, 11), (19, 12)}
  | 1 => {(18, 10), (18, 12), (19, 10), (19, 11), (20, 11)}
  | 2 => {(18, 10), (19, 10), (19, 12), (20, 10), (20, 11)}
  | _ => {(18, 11), (19, 9), (19, 10), (20, 10), (20, 11)}

/-- Definitional expansion of `gExitFinset` at `0`. -/
@[simp] theorem gExitFinset_zero :
    gExitFinset 0 = {(17, 11), (18, 10), (19, 10), (19, 11), (19, 12)} := rfl

/-- Definitional expansion of `gExitFinset` at `1`. -/
@[simp] theorem gExitFinset_one :
    gExitFinset 1 = {(18, 10), (18, 12), (19, 10), (19, 11), (20, 11)} := rfl

/-- Definitional expansion of `gExitFinset` at `2`. -/
@[simp] theorem gExitFinset_two :
    gExitFinset 2 = {(18, 10), (19, 10), (19, 12), (20, 10), (20, 11)} := rfl

/-- Definitional expansion of `gExitFinset` at `3`. -/
@[simp] theorem gExitFinset_three :
    gExitFinset 3 = {(18, 11), (19, 9), (19, 10), (20, 10), (20, 11)} := rfl

private lemma step_gExitFinset_zero :
    Dynamics.stepFinset {3} {2, 3} (gExitFinset 0) = gExitFinset 1 := by decide

private lemma step_gExitFinset_one :
    Dynamics.stepFinset {3} {2, 3} (gExitFinset 1) = gExitFinset 2 := by decide

private lemma step_gExitFinset_two :
    Dynamics.stepFinset {3} {2, 3} (gExitFinset 2) = gExitFinset 3 := by decide

private lemma step_gExitFinset_three :
    Dynamics.stepFinset {3} {2, 3} (gExitFinset 3) =
      (gExitFinset 0).image (fun p ↦ p - (-1, 1)) := by decide

private lemma gExitFinset_bounds (r : ℕ) {c : ℤ × ℤ} (hc : c ∈ gExitFinset (r % 4)) :
    17 ≤ c.1 ∧ c.1 ≤ 20 ∧ 9 ≤ c.2 ∧ c.2 ≤ 12 := by
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] at hc
  · exact (by decide : ∀ x ∈ gExitFinset 0, 17 ≤ x.1 ∧ x.1 ≤ 20 ∧ 9 ≤ x.2 ∧ x.2 ≤ 12) c hc
  · exact (by decide : ∀ x ∈ gExitFinset 1, 17 ≤ x.1 ∧ x.1 ≤ 20 ∧ 9 ≤ x.2 ∧ x.2 ≤ 12) c hc
  · exact (by decide : ∀ x ∈ gExitFinset 2, 17 ≤ x.1 ∧ x.1 ≤ 20 ∧ 9 ≤ x.2 ∧ x.2 ≤ 12) c hc
  · exact (by decide : ∀ x ∈ gExitFinset 3, 17 ≤ x.1 ∧ x.1 ≤ 20 ∧ 9 ≤ x.2 ∧ x.2 ≤ 12) c hc

/-- Outgoing glider `gOut s` `s` steps after exiting `reflConfig 30`, traveling southeast by
`(1, -1)` every `4` generations. -/
@[expose] def gOut (s : ℕ) : ℤ × ℤ → Bool :=
  SymbolicDynamics.FullShift.shift (-((s / 4 : ℕ) : ℤ), ((s / 4 : ℕ) : ℤ))
    (Dynamics.patternOfFinset (gExitFinset (s % 4)))

/-- Definitional expansion of `gOut`. -/
theorem gOut_def (s : ℕ) :
    gOut s =
      SymbolicDynamics.FullShift.shift (-((s / 4 : ℕ) : ℤ), ((s / 4 : ℕ) : ℤ))
        (Dynamics.patternOfFinset (gExitFinset (s % 4))) := rfl

/-- Evaluation of `gOut s` at a cell `c`. -/
@[simp] theorem gOut_apply (s : ℕ) (c : ℤ × ℤ) :
    gOut s c = decide ((c.1 - ((s / 4 : ℕ) : ℤ), c.2 + ((s / 4 : ℕ) : ℤ)) ∈
      gExitFinset (s % 4)) := by
  rw [gOut_def, SymbolicDynamics.FullShift.shift_apply, Dynamics.patternOfFinset_apply]
  refine decide_eq_decide.mpr (Iff.of_eq (congrArg (· ∈ gExitFinset (s % 4)) ?_))
  exact Prod.ext (by change -((s / 4 : ℕ) : ℤ) + c.1 = c.1 - ((s / 4 : ℕ) : ℤ); omega)
    (by change ((s / 4 : ℕ) : ℤ) + c.2 = c.2 + ((s / 4 : ℕ) : ℤ); omega)

/-- `gOut s` has finite support. -/
theorem isFinitePattern_gOut (s : ℕ) : Dynamics.IsFinitePattern (gOut s) :=
  (Dynamics.isFinitePattern_patternOfFinset _).shift _

/-- Cell `(17, 11)` is live in `gOut 0`. -/
theorem gOut_zero_17_11 : gOut 0 (17, 11) = true := by
  rw [gOut_apply]
  decide

/-- The exit glider `gOut 0` equals the shifted `90°`-rotated incoming glider `gPreConfig`. -/
theorem gOut_zero_eq_shift_rot90_gPre :
    gOut 0 = SymbolicDynamics.FullShift.shift (-7, -23) (Dynamics.rot90Config gPreConfig) := by
  funext ⟨cx, cy⟩
  rw [gOut_apply, SymbolicDynamics.FullShift.shift_apply, Dynamics.rot90Config_apply,
    gPreConfig_apply]
  have hcheck : ∀ x y : ℤ,
      ((x, y) ∈ gExitFinset 0) ↔ (-(-23 + y), -7 + x) ∈ gPreFinset := by
    intro x y
    simp only [gExitFinset_zero, gPreFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  exact decide_eq_decide.mpr (by simpa [Nat.zero_div, Nat.zero_mod] using hcheck cx cy)

/-- One Conway's Game of Life step advances `gOut s` to `gOut (s + 1)`. -/
theorem conwayLife_gOut (s : ℕ) :
    Dynamics.conwayLife (gOut s) = gOut (s + 1) := by
  rw [gOut_def, Dynamics.conwayLife_def, Dynamics.outerTotalisticCA_shift,
    Dynamics.outerTotalisticCA_patternOfFinset (by decide)]
  have hmod : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hq' : (s + 1) / 4 = s / 4 := by omega
    have hr' : (s + 1) % 4 = 1 := by omega
    rw [h, step_gExitFinset_zero, gOut_def, hq', hr']
  · have hq' : (s + 1) / 4 = s / 4 := by omega
    have hr' : (s + 1) % 4 = 2 := by omega
    rw [h, step_gExitFinset_one, gOut_def, hq', hr']
  · have hq' : (s + 1) / 4 = s / 4 := by omega
    have hr' : (s + 1) % 4 = 3 := by omega
    rw [h, step_gExitFinset_two, gOut_def, hq', hr']
  · have hq' : (s + 1) / 4 = s / 4 + 1 := by omega
    have hr' : (s + 1) % 4 = 0 := by omega
    rw [h, step_gExitFinset_three, ← Dynamics.shift_patternOfFinset]
    funext c
    simp only [SymbolicDynamics.FullShift.shift_apply, gOut_def, hq', hr', Nat.cast_add,
      Nat.cast_one]
    refine congrArg (Dynamics.patternOfFinset (gExitFinset 0)) ?_
    exact Prod.ext
      (by change -1 + (-((s / 4 : ℕ) : ℤ) + c.1) = -(((s / 4 : ℕ) : ℤ) + 1) + c.1; omega)
      (by change 1 + (((s / 4 : ℕ) : ℤ) + c.2) = (((s / 4 : ℕ) : ℤ) + 1) + c.2; omega)

/-- Bounding box of `gOut s` as a function of `s / 4`. -/
theorem gOut_mem_bounds {s : ℕ} {c : ℤ × ℤ} (hc : gOut s c = true) :
    17 + ((s / 4 : ℕ) : ℤ) ≤ c.1 ∧ c.1 ≤ 20 + ((s / 4 : ℕ) : ℤ) ∧
      9 - ((s / 4 : ℕ) : ℤ) ≤ c.2 ∧ c.2 ≤ 12 - ((s / 4 : ℕ) : ℤ) := by
  rw [gOut_apply, decide_eq_true_eq] at hc
  obtain ⟨h1, h2, h3, h4⟩ := gExitFinset_bounds s hc
  omega

/-- Cell `(17, 11)` is dead in `gOut s` for every `s ≥ 1`. -/
theorem gOut_17_11_eq_false {s : ℕ} (hs : 1 ≤ s) : gOut s (17, 11) = false := by
  by_cases hs4 : 4 ≤ s
  · cases h : gOut s (17, 11)
    · rfl
    · obtain ⟨h1, _⟩ := gOut_mem_bounds h
      exfalso
      have : 1 ≤ s / 4 := Nat.div_pos hs4 (by decide)
      omega
  · have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hs_cases with rfl | rfl | rfl <;> rw [gOut_apply] <;> decide

/-! ### 30-step Snark reflection trace -/

private def pack256 : List ℕ → ℕ
  | [] => 0
  | w :: ws => w ||| (pack256 ws <<< 256)

private def snarkReflectStates : List ℕ := [
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c1400000c000000000380000100000040,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c1400000c000200000300000140000000,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c1400060c000600000280000100000000,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800180800121400000c000400000600000080000000,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c1400000c000c00000700000100000000,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c14000c0c000a00000100000380000000,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800180800001400000c000300000580000180000080,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800000800001400000c0007000000000002400000c0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800000800001400040c0002000002800001800000c0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800000800001400000c0007000002800002400000c0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800000800001400040c0005000006c00002400000c0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8000000000000001800000800001400040c000d800006c00002600000c0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018000008000014000e0c0008800008200002200000e0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x200000000000600000100000700000200000000000000000000000000000,
      0x80000000000000018000008000814000e0c000f80000c600003e00000e0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x700000000000600000100000700000200000000000000000000000000000,
      0x80000000000000018000008001c1400110c001040000820000410000110,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x700000700000600000100000700000200000000000000000000000000000,
      0x80000000000000018001008001c14001f0c0018c0001c700006300001f0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x80000880000400000100000700000200000000000000000000000000000,
      0x8000000000000001800380800221400208c002220001290000888000208,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x80000000000600000100000700000200000000000000000000000000000,
      0x80000000000002018003808003e1400208c003260003ab8000c98000008,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x800000000000070180044080022140060cc00421000228800168400001c,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x40000000000600000100000700000200000000000000000000000000000,
      0x800000040000070180054080022140060dc00421800669c000bf400000c,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x60000000000600000100000700000200000000000000000000000000000,
      0x9800000e0000000180054080036340060c400de40007c200016420000e0,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x200000000000600000100000700000200000000000000000000000000000,
      0x800008000000a000000018005408003e1400c2cc0084c00001400030600001f0,
      0x300000280006100009378006aa400055000028
    ],
    pack256 [
      0x200000000000600000100000700000200000000000000000000000000000,
      0x8800000000000701800540800601400904c004220006100000010000090,
      0x300000280006100009378006aa40005180002d
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0xd000000a00000701800d00800601400780c006400006000000000000000,
      0x300000280006100009378006a840005580002f
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000c000000a00000101800980800001400880c008400007000000000000000,
      0x300000280006100009378006a8400051000020
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x8800000400000181800180800081400000c00a000006000001000000000,
      0x300000280006100009378006aa40004a000028
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000004000000818001408000c1400000c008000005000003000000000,
      0x300000280006100009378006a240005e00002a
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001408000c1400000c00400000c000003000000000,
      0x300000280006100009378006a240005600002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001008000c1400000c008000008000007000000000,
      0x300000280006100009378006a240005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c1400000c00000000a000006000001000,
      0x300000280006100009378006aa40005500002b
    ],
    pack256 [
      0x600000100000700000200000000000000000000000000000,
      0x80000000000000018001808000c1400000c000000008000005000003000,
      0x300000280006100009378006aa40005500002b
    ]
  ]

/-- Packed `25 × 30` bitboard at step `k` (`0 ≤ k ≤ 30`) of the Snark reflection orbit. -/
def reflBitboard (k : ℕ) : ℕ :=
  snarkReflectStates.getD k 0

/-- Step `k` (`0 ≤ k ≤ 30`) of the Snark reflection orbit decoded onto `ℤ × ℤ → Bool`. -/
@[expose] def reflConfig (k : ℕ) : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 25 30 (reflBitboard k)

/-- Definitional expansion of `reflConfig`. -/
theorem reflConfig_def (k : ℕ) :
    reflConfig k = Dynamics.decodeBitboard 25 30 (reflBitboard k) := rfl

/-- `reflConfig k` has finite support. -/
theorem isFinitePattern_reflConfig (k : ℕ) : Dynamics.IsFinitePattern (reflConfig k) :=
  Dynamics.decodeBitboard_finite 25 30 (reflBitboard k)

private def gPreBitboard : ℕ :=
  (1 <<< 262) ||| (1 <<< 288) ||| (1 <<< 311) ||| (1 <<< 312) ||| (1 <<< 313)

private def gExitBitboard : ℕ :=
  (1 <<< 268) ||| (1 <<< 269) ||| (1 <<< 292) ||| (1 <<< 294) ||| (1 <<< 319)

private lemma reflBitboard_zero_eq :
    reflBitboard 0 = (bareSnarkBitboard ||| gPreBitboard) := rfl

private lemma reflBitboard_thirty_eq :
    reflBitboard 30 = (bareSnarkBitboard ||| gExitBitboard) := rfl

private lemma decodeBitboard_gPreBitboard :
    Dynamics.decodeBitboard 25 30 gPreBitboard = gPreConfig := by
  funext ⟨cx, cy⟩
  rw [gPreConfig_apply]
  by_cases hmem : 0 ≤ cx ∧ cx < 25 ∧ 0 ≤ cy ∧ cy < 30
  · rw [Dynamics.decodeBitboard_apply_of_mem hmem, gPreBitboard]
    simp only [Nat.testBit_or, testBit_one_shiftLeft]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, gPreFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
    omega
  · rw [Dynamics.decodeBitboard_apply_of_not_mem hmem]
    symm
    rw [decide_eq_false_iff_not]
    simp only [gPreFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega

private lemma decodeBitboard_gExitBitboard :
    Dynamics.decodeBitboard 25 30 gExitBitboard = gOut 0 := by
  funext ⟨cx, cy⟩
  rw [gOut_apply]
  by_cases hmem : 0 ≤ cx ∧ cx < 25 ∧ 0 ≤ cy ∧ cy < 30
  · rw [Dynamics.decodeBitboard_apply_of_mem hmem, gExitBitboard]
    simp only [Nat.testBit_or, testBit_one_shiftLeft]
    rw [Bool.eq_iff_iff]
    simp only [Nat.zero_div, Nat.cast_zero, sub_zero, add_zero, Nat.zero_mod, Bool.or_eq_true,
      decide_eq_true_eq, gExitFinset_zero, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  · rw [Dynamics.decodeBitboard_apply_of_not_mem hmem]
    symm
    rw [decide_eq_false_iff_not]
    simp only [Nat.zero_div, Nat.cast_zero, sub_zero, add_zero, Nat.zero_mod, gExitFinset_zero,
      Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega

/-- At `k = 0`, `reflConfig 0` is the union of `bareSnarkConfig` and `gPreConfig`. -/
theorem reflConfig_zero :
    reflConfig 0 = Dynamics.configUnion bareSnarkConfig gPreConfig := by
  rw [reflConfig_def, reflBitboard_zero_eq, decodeBitboard_or, bareSnarkConfig_def,
    decodeBitboard_gPreBitboard]

/-- At `k = 30`, `reflConfig 30` is the union of `bareSnarkConfig` and `gOut 0`. -/
theorem reflConfig_thirty :
    reflConfig 30 = Dynamics.configUnion bareSnarkConfig (gOut 0) := by
  rw [reflConfig_def, reflBitboard_thirty_eq, decodeBitboard_or, bareSnarkConfig_def,
    decodeBitboard_gExitBitboard]

private lemma length_snarkReflectStates : snarkReflectStates.length = 31 := rfl

private lemma length_snarkReflectStates_tail : snarkReflectStates.tail.length = 30 := rfl

private lemma snarkReflectStates_eq_cons :
    reflBitboard 0 :: snarkReflectStates.tail = snarkReflectStates := rfl

private lemma refl_chain_check :
    checkChain (2 ^ 25) (Dynamics.interiorMask 25 30) (reflBitboard 0)
      snarkReflectStates.tail = true := rfl

private lemma reflBitboard_getElem_cons {k : ℕ} (hk : k ≤ 30) :
    (reflBitboard 0 :: snarkReflectStates.tail)[k]'(by
      rw [List.length_cons, length_snarkReflectStates_tail]; omega) = reflBitboard k := by
  simp only [snarkReflectStates_eq_cons]
  change snarkReflectStates[k]'(by rw [length_snarkReflectStates]; omega) =
    snarkReflectStates.getD k 0
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_snarkReflectStates]; omega), Option.getD_some]

/-- For every `k ≤ 30`, `k` steps of `Dynamics.conwayLife` advance `reflConfig 0` to
`reflConfig k`. -/
theorem conwayLife_iterate_reflConfig {k : ℕ} (hk : k ≤ 30) :
    Dynamics.conwayLife^[k] (reflConfig 0) = reflConfig k := by
  have hsafe := safeBitboardIter_getElem_of_checkChain refl_chain_check (k := k)
    (by rw [length_snarkReflectStates_tail]; exact hk)
  rw [reflBitboard_getElem_cons hk] at hsafe
  rw [reflConfig_def, reflConfig_def]
  exact Dynamics.conwayLife_iterate_of_safeBitboardIter (W := 25) (H := 30)
    (by decide) (by decide) hsafe

/-- Single-step evolution `Dynamics.conwayLife (reflConfig k) = reflConfig (k + 1)` for `k < 30`.
-/
theorem conwayLife_reflConfig {k : ℕ} (hk : k < 30) :
    Dynamics.conwayLife (reflConfig k) = reflConfig (k + 1) := by
  rw [← conwayLife_iterate_reflConfig (Nat.le_of_lt hk),
    ← Function.iterate_succ_apply' Dynamics.conwayLife k (reflConfig 0),
    conwayLife_iterate_reflConfig (Nat.succ_le_of_lt hk)]

private lemma refl_bbox_all :
    (List.range 31).all (fun k ↦ (reflBitboard k &&& bboxMask25_30) == reflBitboard k) = true :=
  rfl

private lemma refl_ll_all :
    (List.range 31).all (fun k ↦ (reflBitboard k &&& llMask25_30) == 0) = true :=
  rfl

private lemma refl_17_11_all :
    (List.range 18).all (fun k ↦ (reflBitboard k &&& (1 <<< 292)) == 0) = true :=
  rfl

/-- For every `k ≤ 30`, every live cell of `reflConfig k` lies in `[2, 20] × [4, 26]`. -/
theorem reflConfig_mem_bbox {k : ℕ} (hk : k ≤ 30) {c : ℤ × ℤ} (hc : reflConfig k c = true) :
    2 ≤ c.1 ∧ c.1 ≤ 20 ∧ 4 ≤ c.2 ∧ c.2 ≤ 26 := by
  have h1 := List.all_eq_true.mp refl_bbox_all k (List.mem_range.mpr (by omega))
  rw [reflConfig_def] at hc
  exact decodeBitboard_bbox_of_and (beq_iff_eq.mp h1) hc

/-- For every `k ≤ 30`, every live cell of `reflConfig k` satisfies `10 ≤ c.1 ∨ 9 ≤ c.2`. -/
theorem reflConfig_mem_ur {k : ℕ} (hk : k ≤ 30) {c : ℤ × ℤ} (hc : reflConfig k c = true) :
    10 ≤ c.1 ∨ 9 ≤ c.2 := by
  have h1 := List.all_eq_true.mp refl_ll_all k (List.mem_range.mpr (by omega))
  rw [reflConfig_def] at hc
  exact decodeBitboard_ur_of_and (beq_iff_eq.mp h1) hc

/-- For every `k ≤ 17`, cell `(17, 11)` is dead in `reflConfig k`. -/
theorem reflConfig_17_11_eq_false {k : ℕ} (hk : k ≤ 17) : reflConfig k (17, 11) = false := by
  have h1 := List.all_eq_true.mp refl_17_11_all k (List.mem_range.mpr (by omega))
  rw [reflConfig_def, Dynamics.decodeBitboard_apply_of_mem (by omega)]
  exact testBit_eq_false_of_and_one_shiftLeft (beq_iff_eq.mp h1)

private lemma refl_17_4_all :
    (List.range 31).all (fun k ↦ (reflBitboard k &&& (1 <<< 117)) != 0) = true := rfl

private lemma testBit_eq_true_of_and_one_shiftLeft_ne_zero {g k : ℕ}
    (h : (g &&& (1 <<< k)) != 0) : g.testBit k = true := by
  have hne : g &&& (1 <<< k) ≠ 0 := by simpa using h
  cases hb : g.testBit k
  · exfalso; apply hne
    apply Nat.eq_of_testBit_eq; intro m
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases hm : k = m
    · subst hm; simp [hb]
    · simp [hm]
  · rfl

/-- Cell `(17, 4)` is live in `bareSnarkConfig`. -/
theorem bareSnarkConfig_17_4_eq_true : bareSnarkConfig (17, 4) = true := by
  rw [bareSnarkConfig_def, Dynamics.decodeBitboard_apply_of_mem (by omega)]
  rfl

/-- For every `k ≤ 30`, cell `(17, 4)` is live in `reflConfig k`. -/
theorem reflConfig_17_4_eq_true {k : ℕ} (hk : k ≤ 30) : reflConfig k (17, 4) = true := by
  have h1 := List.all_eq_true.mp refl_17_4_all k (List.mem_range.mpr (by omega))
  rw [reflConfig_def, Dynamics.decodeBitboard_apply_of_mem (by omega)]
  exact testBit_eq_true_of_and_one_shiftLeft_ne_zero h1

/-! ### Incoming glider trajectory in local Snark coordinates -/

/-- Incoming glider configuration `gInLocal u` positioned `u` generations before `gPreConfig`. -/
@[expose] def gInLocal (u : ℕ) : ℤ × ℤ → Bool :=
  SymbolicDynamics.FullShift.shift ((((u + 3) / 4 : ℕ) : ℤ), (((u + 3) / 4 : ℕ) : ℤ))
    (Dynamics.rot90Config^[3]
      (SymbolicDynamics.FullShift.shift (7, 23)
        (Dynamics.patternOfFinset (gExitFinset ((4 - u % 4) % 4)))))

/-- Definitional expansion of `gInLocal`. -/
theorem gInLocal_def (u : ℕ) :
    gInLocal u =
      SymbolicDynamics.FullShift.shift ((((u + 3) / 4 : ℕ) : ℤ), (((u + 3) / 4 : ℕ) : ℤ))
        (Dynamics.rot90Config^[3]
          (SymbolicDynamics.FullShift.shift (7, 23)
            (Dynamics.patternOfFinset (gExitFinset ((4 - u % 4) % 4))))) := rfl

private lemma rot90_iter_three_apply (x : ℤ × ℤ → Bool) (p : ℤ × ℤ) :
    (Dynamics.rot90Config^[3] x) p = x (p.2, -p.1) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    Dynamics.rot90Config_apply, neg_neg]

/-- Evaluation of `gInLocal u` at a cell `c`. -/
@[simp] theorem gInLocal_apply (u : ℕ) (c : ℤ × ℤ) :
    gInLocal u c =
      decide ((7 + c.2 + (((u + 3) / 4 : ℕ) : ℤ), 23 - c.1 - (((u + 3) / 4 : ℕ) : ℤ)) ∈
        gExitFinset ((4 - u % 4) % 4)) := by
  rw [gInLocal_def, SymbolicDynamics.FullShift.shift_apply, rot90_iter_three_apply,
    SymbolicDynamics.FullShift.shift_apply, Dynamics.patternOfFinset_apply]
  refine decide_eq_decide.mpr (Iff.of_eq (congrArg (· ∈ gExitFinset ((4 - u % 4) % 4)) ?_))
  exact Prod.ext
    (by change 7 + ((((u + 3) / 4 : ℕ) : ℤ) + c.2) = _; omega)
    (by change 23 + -((((u + 3) / 4 : ℕ) : ℤ) + c.1) = _; omega)

/-- `gInLocal u` has finite support. -/
theorem isFinitePattern_gInLocal (u : ℕ) : Dynamics.IsFinitePattern (gInLocal u) := by
  rw [gInLocal_def]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  exact (((((Dynamics.isFinitePattern_patternOfFinset _).shift
    _).rot90Config).rot90Config).rot90Config).shift _

/-- At `u = 0`, `gInLocal 0` coincides with `gPreConfig`. -/
theorem gInLocal_zero : gInLocal 0 = gPreConfig := by
  funext ⟨cx, cy⟩
  rw [gInLocal_apply, gPreConfig_apply]
  simp only [Nat.zero_add, show (3 : ℕ) / 4 = 0 by decide, Nat.cast_zero, add_zero, sub_zero,
    show (4 - 0 : ℕ) % 4 = 0 by decide]
  have hcheck : ∀ x y : ℤ,
      ((7 + y, 23 - x) ∈ gExitFinset 0) ↔ (x, y) ∈ gPreFinset := by
    intro x y
    simp only [gExitFinset_zero, gPreFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  exact decide_eq_decide.mpr (hcheck cx cy)

/-- Transfer identity between incoming local glider coordinates at Snark `1` (spacing parameter `m`)
and outgoing glider coordinates `gOut` from Snark `0`. -/
theorem shift_rot90_gInLocal {m u : ℕ} (hu : u ≤ 56 + 4 * m) :
    SymbolicDynamics.FullShift.shift (-(21 + (m : ℤ)), -(9 - (m : ℤ)))
      (Dynamics.rot90Config (gInLocal u)) = gOut (56 + 4 * m - u) := by
  funext ⟨cx, cy⟩
  rw [SymbolicDynamics.FullShift.shift_apply, Dynamics.rot90Config_apply, gInLocal_apply,
    gOut_apply]
  have hq : (56 + 4 * m - u) / 4 = (14 + m) - (u + 3) / 4 := by omega
  have hr : (56 + 4 * m - u) % 4 = (4 - u % 4) % 4 := by omega
  rw [hq, hr]
  refine decide_eq_decide.mpr (Iff.of_eq (congrArg (· ∈ gExitFinset ((4 - u % 4) % 4)) ?_))
  have hle : (u + 3) / 4 ≤ 14 + m := by omega
  exact Prod.ext
    (by
      change 7 + (-(21 + (m : ℤ)) + cx) + (((u + 3) / 4 : ℕ) : ℤ) =
        cx - (((14 + m - (u + 3) / 4 : ℕ) : ℤ))
      omega)
    (by
      change 23 - (-(-(9 - (m : ℤ)) + cy)) - (((u + 3) / 4 : ℕ) : ℤ) =
        cy + (((14 + m - (u + 3) / 4 : ℕ) : ℤ))
      omega)

/-- One Conway's Game of Life step advances `gInLocal u` (`1 ≤ u`) to `gInLocal (u - 1)`. -/
theorem conwayLife_gInLocal {u : ℕ} (hu : 1 ≤ u) :
    Dynamics.conwayLife (gInLocal u) = gInLocal (u - 1) := by
  have h1 : u ≤ 56 + 4 * u := by omega
  have h2 : u - 1 ≤ 56 + 4 * u := by omega
  have heq1 := shift_rot90_gInLocal (m := u) h1
  have heq2 := shift_rot90_gInLocal (m := u) h2
  have hstep : Dynamics.conwayLife (gOut (56 + 4 * u - u)) = gOut (56 + 4 * u - (u - 1)) := by
    rw [show 56 + 4 * u - (u - 1) = (56 + 4 * u - u) + 1 by omega]
    exact conwayLife_gOut (56 + 4 * u - u)
  rw [← heq1, Dynamics.conwayLife_shift, Dynamics.conwayLife_rot90Config] at hstep
  rw [← heq2] at hstep
  have hsh : ∀ a b : ℤ × ℤ → Bool,
      SymbolicDynamics.FullShift.shift (-(21 + (u : ℤ)), -(9 - (u : ℤ))) a =
      SymbolicDynamics.FullShift.shift (-(21 + (u : ℤ)), -(9 - (u : ℤ))) b → a = b := by
    intro a b hab
    funext c
    have hpt := congrFun hab (c - (-(21 + (u : ℤ)), -(9 - (u : ℤ))))
    simpa only [SymbolicDynamics.FullShift.shift_apply, add_sub_cancel] using hpt
  have hrot := hsh _ _ hstep
  funext c
  have := congrFun hrot (c.2, -c.1)
  simpa only [Dynamics.rot90Config_apply, neg_neg] using this

/-- Bounding box of `gInLocal u` in local Snark coordinates. -/
theorem gInLocal_mem_bounds {u : ℕ} {c : ℤ × ℤ} (hc : gInLocal u c = true) :
    10 - (((u + 3) / 4 : ℕ) : ℤ) ≤ c.1 ∧ c.1 ≤ 13 - ((u / 4 : ℕ) : ℤ) ∧
      9 - (((u + 3) / 4 : ℕ) : ℤ) ≤ c.2 ∧ c.2 ≤ 12 - ((u / 4 : ℕ) : ℤ) := by
  rw [gInLocal_apply, decide_eq_true_eq] at hc
  have hmod : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hr : (4 - u % 4) % 4 = 0 := by omega
    rw [hr] at hc
    have h0 : ∀ x ∈ gExitFinset 0, 17 ≤ x.1 ∧ x.1 ≤ 19 ∧ 10 ≤ x.2 ∧ x.2 ≤ 12 := by decide
    obtain ⟨h1, h2, h3, h4⟩ := h0 _ hc
    omega
  · have hr : (4 - u % 4) % 4 = 3 := by omega
    rw [hr] at hc
    have h3' : ∀ x ∈ gExitFinset 3, 18 ≤ x.1 ∧ x.1 ≤ 20 ∧ 9 ≤ x.2 ∧ x.2 ≤ 11 := by decide
    obtain ⟨h1, h2, h3, h4⟩ := h3' _ hc
    omega
  · have hr : (4 - u % 4) % 4 = 2 := by omega
    rw [hr] at hc
    have h2' : ∀ x ∈ gExitFinset 2, 18 ≤ x.1 ∧ x.1 ≤ 20 ∧ 10 ≤ x.2 ∧ x.2 ≤ 12 := by decide
    obtain ⟨h1, h2, h3, h4⟩ := h2' _ hc
    omega
  · have hr : (4 - u % 4) % 4 = 1 := by omega
    rw [hr] at hc
    have h1' : ∀ x ∈ gExitFinset 1, 18 ≤ x.1 ∧ x.1 ≤ 20 ∧ 10 ≤ x.2 ∧ x.2 ≤ 12 := by decide
    obtain ⟨h1, h2, h3, h4⟩ := h1' _ hc
    omega

/-! ### Finite-window separation checkers and separation theorems -/

private def gExitList : ℕ → List (ℤ × ℤ)
  | 0 => [(17, 11), (18, 10), (19, 10), (19, 11), (19, 12)]
  | 1 => [(18, 10), (18, 12), (19, 10), (19, 11), (20, 11)]
  | 2 => [(18, 10), (19, 10), (19, 12), (20, 10), (20, 11)]
  | _ => [(18, 11), (19, 9), (19, 10), (20, 10), (20, 11)]

private lemma mem_gExitList_iff (r : ℕ) (c : ℤ × ℤ) :
    c ∈ gExitList r ↔ c ∈ gExitFinset r := by
  rcases r with _ | _ | _ | k <;> simp [gExitList, gExitFinset]

private def chebOffsets : List ℤ := [-2, -1, 0, 1, 2]

private lemma mem_chebOffsets_iff (d : ℤ) :
    d ∈ chebOffsets ↔ -2 ≤ d ∧ d ≤ 2 := by
  simp only [chebOffsets, List.mem_cons, List.not_mem_nil, or_false]
  omega

private def checkBitboardSepPoints (g : ℕ) (pts : List (ℤ × ℤ)) : Bool :=
  pts.all fun b ↦
    chebOffsets.all fun dx ↦
      chebOffsets.all fun dy ↦
        let ax := b.1 + dx
        let ay := b.2 + dy
        if 0 ≤ ax ∧ ax < 25 ∧ 0 ≤ ay ∧ ay < 30 then
          !(g.testBit (ay.toNat * 25 + ax.toNat))
        else true

private lemma isSeparated_decodeBitboard_of_check {g : ℕ} {B : ℤ × ℤ → Bool}
    (hg_bbox : g &&& bboxMask25_30 = g) {pts : List (ℤ × ℤ)}
    (hpts : ∀ b : ℤ × ℤ, B b = true → b ∈ pts)
    (hchk : checkBitboardSepPoints g pts = true) :
    Dynamics.IsSeparated {a | Dynamics.decodeBitboard 25 30 g a = true}
      {b | B b = true} 3 := by
  intro a ha b hb
  obtain ⟨ha1, ha2, ha3, ha4⟩ := decodeBitboard_bbox_of_and hg_bbox ha
  rw [Set.mem_ofPred_eq, Dynamics.decodeBitboard_apply_of_mem (by omega)] at ha
  by_contra hlt
  have hdx : -2 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 2 := by omega
  have hdy : -2 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 2 := by omega
  have hb_mem := hpts b hb
  have h1 := List.all_eq_true.mp hchk b hb_mem
  have h2 := List.all_eq_true.mp h1 (a.1 - b.1) ((mem_chebOffsets_iff _).mpr hdx)
  have h3 := List.all_eq_true.mp h2 (a.2 - b.2) ((mem_chebOffsets_iff _).mpr hdy)
  dsimp only at h3
  have hax : b.1 + (a.1 - b.1) = a.1 := by omega
  have hay : b.2 + (a.2 - b.2) = a.2 := by omega
  rw [hax, hay] at h3
  have hbox : 0 ≤ a.1 ∧ a.1 < 25 ∧ 0 ≤ a.2 ∧ a.2 < 30 := by omega
  simp only [hbox, and_self, ↓reduceIte, Bool.not_eq_true'] at h3
  rw [ha] at h3
  exact Bool.false_ne_true h3.symm

private def gOutPts (s : ℕ) : List (ℤ × ℤ) :=
  (gExitList (s % 4)).map fun p ↦ (p.1 + ((s / 4 : ℕ) : ℤ), p.2 - ((s / 4 : ℕ) : ℤ))

private lemma mem_gOutPts_of_eq_true (s : ℕ) (b : ℤ × ℤ) (hb : gOut s b = true) :
    b ∈ gOutPts s := by
  rw [gOut_apply, decide_eq_true_eq] at hb
  rw [gOutPts, List.mem_map]
  refine ⟨(b.1 - ((s / 4 : ℕ) : ℤ), b.2 + ((s / 4 : ℕ) : ℤ)),
    (mem_gExitList_iff (s % 4) _).mpr hb, ?_⟩
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private def gInLocalPts (u : ℕ) : List (ℤ × ℤ) :=
  (gExitList ((4 - u % 4) % 4)).map fun p ↦
    (23 - p.2 - (((u + 3) / 4 : ℕ) : ℤ), p.1 - 7 - (((u + 3) / 4 : ℕ) : ℤ))

private lemma mem_gInLocalPts_of_eq_true (u : ℕ) (b : ℤ × ℤ) (hb : gInLocal u b = true) :
    b ∈ gInLocalPts u := by
  rw [gInLocal_apply, decide_eq_true_eq] at hb
  rw [gInLocalPts, List.mem_map]
  refine ⟨(7 + b.2 + (((u + 3) / 4 : ℕ) : ℤ), 23 - b.1 - (((u + 3) / 4 : ℕ) : ℤ)),
    (mem_gExitList_iff ((4 - u % 4) % 4) _).mpr hb, ?_⟩
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private def checkBareGOutAll : Bool :=
  (List.range 24).all fun s ↦ checkBitboardSepPoints bareSnarkBitboard (gOutPts s)

private lemma checkBareGOutAll_eq_true : checkBareGOutAll = true := rfl

private def checkBareGInAll : Bool :=
  (List.range 24).all fun u ↦ checkBitboardSepPoints bareSnarkBitboard (gInLocalPts u)

private lemma checkBareGInAll_eq_true : checkBareGInAll = true := rfl

private def checkReflGOutAll : Bool :=
  (List.range 31).all fun k ↦
    (List.range 24).all fun s ↦
      if k + 14 ≤ s then checkBitboardSepPoints (reflBitboard k) (gOutPts s) else true

private lemma checkReflGOutAll_eq_true : checkReflGOutAll = true := rfl

private def checkReflGInAll : Bool :=
  (List.range 31).all fun k ↦
    (List.range 24).all fun u ↦
      if 13 ≤ u ∧ 44 ≤ u + k then checkBitboardSepPoints (reflBitboard k) (gInLocalPts u)
      else true

private lemma checkReflGInAll_eq_true : checkReflGInAll = true := rfl

/-- `bareSnarkConfig` is `3`-separated from `gOut s` for every `s : ℕ`. -/
theorem isSeparated_bareSnark_gOut (s : ℕ) :
    Dynamics.IsSeparated {a | bareSnarkConfig a = true} {b | gOut s b = true} 3 := by
  by_cases hs : s < 24
  · have hchk := List.all_eq_true.mp checkBareGOutAll_eq_true s (List.mem_range.mpr hs)
    rw [bareSnarkConfig_def]
    exact isSeparated_decodeBitboard_of_check (beq_iff_eq.mp bareSnark_bbox_check)
      (mem_gOutPts_of_eq_true s) hchk
  · intro a ha b hb
    obtain ⟨_, hax, _, _⟩ := bareSnarkConfig_mem_bbox ha
    obtain ⟨hbx, _, _, _⟩ := gOut_mem_bounds hb
    have hs4 : 6 ≤ s / 4 := by omega
    have hdx : 3 ≤ (a.1 - b.1).natAbs := by omega
    exact le_trans hdx (le_max_left _ _)

/-- `bareSnarkConfig` is `3`-separated from `gInLocal u` for every `u : ℕ`. -/
theorem isSeparated_bareSnark_gInLocal (u : ℕ) :
    Dynamics.IsSeparated {a | bareSnarkConfig a = true} {b | gInLocal u b = true} 3 := by
  by_cases hu : u < 24
  · have hchk := List.all_eq_true.mp checkBareGInAll_eq_true u (List.mem_range.mpr hu)
    rw [bareSnarkConfig_def]
    exact isSeparated_decodeBitboard_of_check (beq_iff_eq.mp bareSnark_bbox_check)
      (mem_gInLocalPts_of_eq_true u) hchk
  · intro a ha b hb
    have hur := bareSnarkConfig_mem_ur ha
    obtain ⟨_, hbx, _, hby⟩ := gInLocal_mem_bounds hb
    have hu4 : 6 ≤ u / 4 := by omega
    omega

/-- For `k ≤ 30` and `k + 14 ≤ s`, `reflConfig k` is `3`-separated from `gOut s`. -/
theorem isSeparated_reflConfig_gOut {k s : ℕ} (hk : k ≤ 30) (hks : k + 14 ≤ s) :
    Dynamics.IsSeparated {a | reflConfig k a = true} {b | gOut s b = true} 3 := by
  by_cases hs : s < 24
  · have h1 := List.all_eq_true.mp checkReflGOutAll_eq_true k (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr hs)
    simp only [hks, ↓reduceIte] at h2
    have hbb := List.all_eq_true.mp refl_bbox_all k (List.mem_range.mpr (by omega))
    rw [reflConfig_def]
    exact isSeparated_decodeBitboard_of_check (beq_iff_eq.mp hbb)
      (mem_gOutPts_of_eq_true s) h2
  · intro a ha b hb
    obtain ⟨_, hax, _, _⟩ := reflConfig_mem_bbox hk ha
    obtain ⟨hbx, _, _, _⟩ := gOut_mem_bounds hb
    have hs4 : 6 ≤ s / 4 := by omega
    omega

/-- For `k ≤ 30`, `13 ≤ u`, and `44 ≤ u + k`, `reflConfig k` is `3`-separated from
`gInLocal u`. -/
theorem isSeparated_reflConfig_gInLocal {k u : ℕ} (hk : k ≤ 30) (hu : 13 ≤ u)
    (huk : 44 ≤ u + k) :
    Dynamics.IsSeparated {a | reflConfig k a = true} {b | gInLocal u b = true} 3 := by
  by_cases hu24 : u < 24
  · have h1 := List.all_eq_true.mp checkReflGInAll_eq_true k (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu24)
    simp only [hu, huk, and_self, ↓reduceIte] at h2
    have hbb := List.all_eq_true.mp refl_bbox_all k (List.mem_range.mpr (by omega))
    rw [reflConfig_def]
    exact isSeparated_decodeBitboard_of_check (beq_iff_eq.mp hbb)
      (mem_gInLocalPts_of_eq_true u) h2
  · intro a ha b hb
    have hur := reflConfig_mem_ur hk ha
    obtain ⟨_, hbx, _, hby⟩ := gInLocal_mem_bounds hb
    have hu4 : 6 ≤ u / 4 := by omega
    omega

/-- For any `u, s : ℕ`, `gInLocal u` and `gOut s` are `3`-separated. -/
theorem isSeparated_gInLocal_gOut (u s : ℕ) :
    Dynamics.IsSeparated {a | gInLocal u a = true} {b | gOut s b = true} 3 := by
  intro a ha b hb
  obtain ⟨_, hax, _, _⟩ := gInLocal_mem_bounds ha
  obtain ⟨hbx, _, _, _⟩ := gOut_mem_bounds hb
  omega

/-- For `s₁ + 24 ≤ s₂`, `gOut s₁` and `gOut s₂` are `3`-separated. -/
theorem isSeparated_gOut_of_add_le {s₁ s₂ : ℕ} (h : s₁ + 24 ≤ s₂) :
    Dynamics.IsSeparated {a | gOut s₁ a = true} {b | gOut s₂ b = true} 3 := by
  intro a ha b hb
  obtain ⟨_, hax, _, _⟩ := gOut_mem_bounds ha
  obtain ⟨hbx, _, _, _⟩ := gOut_mem_bounds hb
  have hq : s₁ / 4 + 6 ≤ s₂ / 4 := by omega
  omega

/-- For `u₁ + 28 ≤ u₂`, `gInLocal u₁` and `gInLocal u₂` are `3`-separated. -/
theorem isSeparated_gInLocal_of_add_le {u₁ u₂ : ℕ} (h : u₁ + 28 ≤ u₂) :
    Dynamics.IsSeparated {a | gInLocal u₁ a = true} {b | gInLocal u₂ b = true} 3 := by
  intro a ha b hb
  obtain ⟨hax, _, _, _⟩ := gInLocal_mem_bounds ha
  obtain ⟨_, hbx, _, _⟩ := gInLocal_mem_bounds hb
  have hq : (u₁ + 3) / 4 + 6 ≤ u₂ / 4 := by omega
  omega

end Papers.arxiv_2312_02799
