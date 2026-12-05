module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11103.ParallelStateMachine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schedule Recurrence and End-to-End Parallel Blockwise Inversion Correctness

This module proves the recursive phase decomposition of the `stepid`/`loopid` schedule and
establishes end-to-end inversion correctness (`(runParallelInversion k sizes M).M_inv = M⁻¹`),
agreement with recursive `invertorByAD`, and end-to-end `{2, 3, 4}`-blocked inversion on
`Matrix (Fin m) (Fin m) R` for Sections 5.1--5.5 of R. Thiru Senthil,
*"Blockwise inversion and algorithms for inverting large partitioned matrices"*
(`arXiv:2305.11103`), under standard Lean axioms.

## Main declarations

- **Recursive schedule decomposition (`Section 5.4`)**:
  `decodeStepOp_lt_stepCount`, `decodeStepOp_mid_step`, `mapSrcTop`, `mapStepSrc`,
  `decodeStepOp_phase2_lt`, and `decodeStepOp_phase2_last`.
- **Half-state projections and end-to-end correctness (`Sections 5.2--5.5`)**:
  `leftBuf`, `rightBuf`, `leftState`, `rightState`,
  `HasDyadicInvertiblePivotsAD.runParallelInversion_eq_inv`, and
  `HasDyadicInvertiblePivotsAD.runParallelInversion_eq_invertorByAD`.
- **End-to-end `{2, 3, 4}`-blocked `Fin m × Fin m` parallel inversion (`Section 5.1--5.5`)**:
  `blockedFinEquiv`, `toBlockedMatrix`, `runBlockedParallelInversion`, and
  `runBlockedParallelInversion_eq_inv`.

## Source correspondence

- `invertorarticleJCAM.tex`, Sections 5.1--5.5 (lines 598--1122):
  bottom-to-top barrier-scheduled execution over `stepid = 1 .. 2 * 2^k - 1` computing `M⁻¹`
  across provisional buffers `T_1, ..., T_k`.

## Formalization Notes

None beyond the schedule and table repairs proved in `ParallelSchedule`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

open Matrix

/-! ### 1. Schedule Recurrence and End-to-End Correctness (`runParallelInversion_eq_inv`) -/

section Correctness

private theorem testBit_add_two_pow_lt {m x b : ℕ} (hb : b < m) :
    (2 ^ m + x).testBit b = x.testBit b := by
  obtain ⟨d, hd⟩ : ∃ d, m = b + (d + 1) := ⟨m - b - 1, by omega⟩
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [hd, Nat.pow_add, Nat.mul_add_div (Nat.two_pow_pos b), Nat.pow_succ]
  have hmod : (2 ^ d * 2 + x / 2 ^ b) % 2 = (x / 2 ^ b) % 2 := by omega
  simp [Nat.one_and_eq_mod_two, hmod]

private theorem bitTrailingZeros_add_two_pow {m x : ℕ} (hx0 : x ≠ 0) (hx : x < 2 ^ m) :
    bitTrailingZeros (2 ^ m + x) = bitTrailingZeros x := by
  have hlt := bitTrailingZeros_lt_of_lt_two_pow hx0 hx
  refine bitTrailingZeros_unique (by positivity) ?_ fun b hb => ?_
  · rw [testBit_add_two_pow_lt hlt, testBit_bitTrailingZeros hx0]
  · rw [testBit_add_two_pow_lt (lt_trans hb hlt), testBit_lt_bitTrailingZeros hb]

/-- Phase-1 schedule stability: for `1 ≤ s ≤ stepCount k`, `decodeStepOp (k + 1) s` coincides
with `decodeStepOp k s`. -/
theorem decodeStepOp_lt_stepCount {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) :
    decodeStepOp (k + 1) s = decodeStepOp k s := by
  have hs1 : s ≤ stepCount (k + 1) := by
    have := stepCount_eq_two_pow_sub_one k; have := stepCount_eq_two_pow_sub_one (k + 1)
    have : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  rcases Nat.mod_two_eq_zero_or_one s with he | ho
  · rw [decodeStepOp_even hs0 hs he, decodeStepOp_even hs0 hs1 he]
  · rw [decodeStepOp_odd hs0 hs ho, decodeStepOp_odd hs0 hs1 ho]

/-- Midpoint step `s = 2^(k+1)` computes `→ ← ~` from the input matrix into `T_{k+1}`. -/
theorem decodeStepOp_mid_step (k : ℕ) :
    decodeStepOp (k + 1) (2 ^ (k + 1)) = .computeLRS .inputMatrix (k + 1) := by
  have hs0 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hs : 2 ^ (k + 1) ≤ stepCount (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one, two_pow_succ_eq_twice]; omega
  have he : (2 ^ (k + 1)) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_mod_right _ _
  rw [decodeStepOp_even hs0 hs he, bitTrailingZeros_two_pow]
  simp

/-- Top-level source remapping for phase 2 (`2^(k+1) + r`), redirecting `.inputMatrix` to
`.provisional (k + 1)`. -/
def mapSrcTop (k : ℕ) : MatrixSource → MatrixSource
  | .inputMatrix => .provisional (k + 1)
  | s => s

/-- Map `MatrixSource` inside a decoded `StepOp`. -/
def mapStepSrc (f : MatrixSource → MatrixSource) : StepOp → StepOp
  | .diagAndUpDown src arrows => .diagAndUpDown (f src) arrows
  | .computeLRS src sid => .computeLRS (f src) sid

/-- Phase-2 schedule recurrence for `1 ≤ r < stepCount k`: steps `2^(k+1) + r` mirror steps `r`
with `.inputMatrix` redirected to `T_{k+1}`. -/
theorem decodeStepOp_phase2_lt {k r : ℕ} (hr0 : 1 ≤ r) (hr : r < stepCount k) :
    decodeStepOp (k + 1) (2 ^ (k + 1) + r) = mapStepSrc (mapSrcTop k) (decodeStepOp k r) := by
  have hk_step := stepCount_eq_two_pow_sub_one k
  have hk1_step := stepCount_eq_two_pow_sub_one (k + 1)
  have hrlt : r < 2 ^ (k + 1) := by omega
  have hs0 : 1 ≤ 2 ^ (k + 1) + r := by omega
  have hs : 2 ^ (k + 1) + r ≤ stepCount (k + 1) := by rw [hk1_step, two_pow_succ_eq_twice]; omega
  have heven_pow : 2 ^ (k + 1) % 2 = 0 := by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_mod_right _ _
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · have he' : (2 ^ (k + 1) + r) % 2 = 0 := by omega
    rw [decodeStepOp_even hr0 hr.le he, decodeStepOp_even hs0 hs he']
    dsimp only [mapStepSrc]; rw [bitTrailingZeros_add_two_pow (by omega) hrlt]
    set sid := bitTrailingZeros r
    have hpow_le : 2 ^ sid ≤ r := Nat.ge_two_pow_of_testBit (testBit_bitTrailingZeros (by omega))
    have hne : 2 ^ (k + 1) + r ≠ 2 ^ sid := by omega
    simp only [hne, ↓reduceIte]; congr 1
    by_cases hpow : r = 2 ^ sid
    · simp only [hpow, ↓reduceIte, mapSrcTop, Nat.add_sub_cancel, bitTrailingZeros_two_pow]
    · simp only [hpow, ↓reduceIte, mapSrcTop]
      have hlt_sub : r - 2 ^ sid < 2 ^ (k + 1) := lt_of_le_of_lt (Nat.sub_le _ _) hrlt
      rw [show 2 ^ (k + 1) + r - 2 ^ sid = 2 ^ (k + 1) + (r - 2 ^ sid) by omega,
        bitTrailingZeros_add_two_pow (by omega) hlt_sub]
  · have ho' : (2 ^ (k + 1) + r) % 2 = 1 := by omega
    rw [decodeStepOp_odd hr0 hr.le ho, decodeStepOp_odd hs0 hs ho']
    dsimp only [mapStepSrc]
    have hne1 : 2 ^ (k + 1) + r ≠ 1 := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
    simp only [hne1, ↓reduceIte]
    have h1 : 2 ^ (k + 1) + r + 1 = 2 ^ (k + 1) + (r + 1) := by omega
    have hr1 : r + 1 < 2 ^ (k + 1) := by omega
    rw [h1, bitTrailingZeros_add_two_pow (by omega) hr1]; congr 1
    by_cases hr1eq : r = 1
    · subst hr1eq; simp [mapSrcTop, bitTrailingZeros_two_pow]
    · simp only [hr1eq, ↓reduceIte, mapSrcTop]
      rw [show 2 ^ (k + 1) + r - 1 = 2 ^ (k + 1) + (r - 1) by omega,
        bitTrailingZeros_add_two_pow (by omega) (by omega)]

/-- Final step `2^(k+1) + stepCount k = stepCount (k + 1)` executes the redirected final step of
level `k` followed by the top-level arrow `k + 1`. -/
theorem decodeStepOp_phase2_last (k : ℕ) :
    ∃ src₀ arrows₀,
      decodeStepOp k (stepCount k) = .diagAndUpDown src₀ arrows₀ ∧
      (∀ cid, src₀ = .provisional cid → 1 ≤ cid ∧ cid ≤ k) ∧
      (∀ m ∈ arrows₀, 1 ≤ m ∧ m ≤ k) ∧
      decodeStepOp (k + 1) (2 ^ (k + 1) + stepCount k) =
        .diagAndUpDown (mapSrcTop k src₀) (arrows₀ ++ [k + 1]) := by
  have hk_step := stepCount_eq_two_pow_sub_one k
  have hk1_step := stepCount_eq_two_pow_sub_one (k + 1)
  have hs0 : 1 ≤ stepCount k := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
  have hs0' : 1 ≤ 2 ^ (k + 1) + stepCount k := by omega
  have hs' : 2 ^ (k + 1) + stepCount k = stepCount (k + 1) := by
    rw [hk_step, hk1_step, two_pow_succ_eq_twice]; omega
  have heven_pow : 2 ^ (k + 1) % 2 = 0 := by
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_mod_right _ _
  have hodd : stepCount k % 2 = 1 := by
    rw [hk_step]; have := Nat.two_pow_pos (k + 1); omega
  have hodd' : (2 ^ (k + 1) + stepCount k) % 2 = 1 := by omega
  have hbnd := decodeStepOp_provisional_bounds hs0 le_rfl
  rw [decodeStepOp_odd hs0 le_rfl hodd] at hbnd ⊢
  refine ⟨_, _, rfl, hbnd.1, hbnd.2, ?_⟩
  rw [decodeStepOp_odd hs0' hs'.le hodd']
  have hne1 : 2 ^ (k + 1) + stepCount k ≠ 1 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [two_pow_succ_eq_twice]; omega
    omega
  have hlast1 : stepCount k + 1 = 2 ^ (k + 1) := by
    rw [hk_step]; have := Nat.one_le_two_pow (n := k + 1); omega
  have hlast2 : 2 ^ (k + 1) + stepCount k + 1 = 2 ^ (k + 2) := by
    rw [hk_step, two_pow_succ_eq_twice (k + 1), two_pow_succ_eq_twice k]
    have := Nat.one_le_two_pow (n := k); omega
  simp only [hne1, ↓reduceIte, hlast1, hlast2, bitTrailingZeros_two_pow]
  rw [show k + 2 - 1 = k + 1 by omega, List.range'_concat]; congr 1
  · by_cases hk0 : k = 0
    · subst hk0
      have hbt2 : bitTrailingZeros 2 = 1 := by simpa using bitTrailingZeros_two_pow 1
      simp [mapSrcTop, hbt2]
    · have hsc_ne1 : stepCount k ≠ 1 := by
        rw [hk_step]; have : 4 ≤ 2 ^ (k + 1) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ k + 1 by omega)
          simpa using this
        omega
      simp only [hsc_ne1, ↓reduceIte, mapSrcTop]
      rw [show 2 ^ (k + 1) + stepCount k - 1 = 2 ^ (k + 1) + (stepCount k - 1) by omega,
        bitTrailingZeros_add_two_pow (by omega) (by omega)]
  · simp [show k + 1 - 1 = k by omega, Nat.add_comm 1 k]

/-- Lower-half projection of a level-`j` provisional buffer from `k + 1` to `k`. -/
def leftBuf {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {j : Fin k} {R : Type*}
    (buf : ProvisionalBuffer (k + 1) sizes ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ R) :
    ProvisionalBuffer k (leftHalf sizes) j R where
  L l := (buf.L (leftSubIdx l)).reindex
    (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)
    (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)
  Rblk l := (buf.Rblk (leftSubIdx l)).reindex
    (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)
    (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)
  SD l := (buf.SD (leftSubIdx l)).reindex
    (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)
    (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)
  SA l := (buf.SA (leftSubIdx l)).reindex
    (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)
    (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)

/-- Upper-half projection of a level-`j` provisional buffer from `k + 1` to `k`. -/
def rightBuf {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {j : Fin k} {R : Type*}
    (buf : ProvisionalBuffer (k + 1) sizes ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ R) :
    ProvisionalBuffer k (rightHalf sizes) j R where
  L l := (buf.L (rightSubIdx j.isLt l)).reindex
    (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)
    (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)
  Rblk l := (buf.Rblk (rightSubIdx j.isLt l)).reindex
    (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)
    (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)
  SD l := (buf.SD (rightSubIdx j.isLt l)).reindex
    (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)
    (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)
  SA l := (buf.SA (rightSubIdx j.isLt l)).reindex
    (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)
    (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)

/-- Lower-half projection of `ParallelState (k + 1) sizes R`. -/
def leftState {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (st : ParallelState (k + 1) sizes R) : ParallelState k (leftHalf sizes) R where
  M_inv := quadA st.M_inv
  T_buf j := leftBuf (st.T_buf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

/-- Upper-half projection of `ParallelState (k + 1) sizes R`. -/
def rightState {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (st : ParallelState (k + 1) sizes R) : ParallelState k (rightHalf sizes) R where
  M_inv := quadD st.M_inv
  T_buf j := rightBuf (st.T_buf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

private theorem qpe_symm_leftIdx {k : ℕ} (j : Fin k) (i : Fin (2 ^ k)) :
    let p := (quadrantPartitionEquiv k j.val j.isLt).symm i
    (quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm (leftIdx i) =
      (leftSubIdx p.1, p.2.1, p.2.2) := by
  intro p; apply (quadrantPartitionEquiv (k + 1) j.val _).symm_apply_eq.mpr
  have hi : quadrantPartitionEquiv k j.val j.isLt p = i :=
    (quadrantPartitionEquiv k j.val j.isLt).apply_symm_apply i
  apply Fin.ext; rw [← hi]; rcases p with ⟨l, b, r⟩
  fin_cases b <;> simp [leftIdx_def]

private theorem qpe_symm_rightIdx {k : ℕ} (j : Fin k) (i : Fin (2 ^ k)) :
    let p := (quadrantPartitionEquiv k j.val j.isLt).symm i
    (quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm (rightIdx i) =
      (rightSubIdx j.isLt p.1, p.2.1, p.2.2) := by
  intro p; apply (quadrantPartitionEquiv (k + 1) j.val _).symm_apply_eq.mpr
  have hi : quadrantPartitionEquiv k j.val j.isLt p = i :=
    (quadrantPartitionEquiv k j.val j.isLt).apply_symm_apply i
  have hpowj : 2 * 2 ^ (k - j.val - 1) * 2 ^ j.val = 2 ^ k := by
    rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  apply Fin.ext; rw [← hi]; rcases p with ⟨l, b, r⟩
  fin_cases b <;> simp [rightIdx_def, mul_add, add_mul, hpowj] <;> omega

private theorem leftSubIdx_ne_rightSubIdx {k : ℕ} (j : Fin k)
    (l₁ l₂ : Fin (2 ^ (k - j.val - 1))) : leftSubIdx l₁ ≠ rightSubIdx j.isLt l₂ := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private theorem quad_toBlockMatrixS {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {j : Fin k}
    {R : Type*} [Zero R]
    (buf : ProvisionalBuffer (k + 1) sizes ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ R) :
    quadA buf.toBlockMatrixS = (leftBuf buf).toBlockMatrixS ∧
    quadD buf.toBlockMatrixS = (rightBuf buf).toBlockMatrixS := by
  constructor <;> ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  · have hp₁ := qpe_symm_leftIdx j i₁; have hp₂ := qpe_symm_leftIdx j i₂
    set q₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i₁
    set q₂ := (quadrantPartitionEquiv k j.val j.isLt).symm i₂
    simp only [quadA_apply, ProvisionalBuffer.toBlockMatrixS_apply]
    by_cases h1 : q₁.1 = q₂.1 ∧ q₁.2.1 = q₂.2.1
    · have h1' :
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).2.1 := by
        rw [hp₁, hp₂]; exact ⟨congrArg leftSubIdx h1.1, h1.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
      by_cases hb : q₁.2.1.val = 0
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1.val = 0 := by rw [hp₁]; exact hb
        rw [dite_eq_left_of_eq_true (eq_true hb'), dite_eq_left_of_eq_true (eq_true hb)]
        have hs1 := congrArg Prod.fst hp₁
        rw [show (leftBuf buf).SD q₁.1 = (buf.SD (leftSubIdx q₁.1)).reindex _ _ from rfl]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr buf.SD hs1 (by rw [hp₁]) (by rw [hp₂]) rfl rfl
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1.val ≠ 0 := by rw [hp₁]; exact hb
        rw [dite_eq_right_of_eq_false (eq_false hb'), dite_eq_right_of_eq_false (eq_false hb)]
        have hs1 := congrArg Prod.fst hp₁
        rw [show (leftBuf buf).SA q₁.1 = (buf.SA (leftSubIdx q₁.1)).reindex _ _ from rfl]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr buf.SA hs1 (by rw [hp₁]) (by rw [hp₂]) rfl rfl
    · have h1' : ¬(((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).2.1) := fun h => by
        rw [hp₁, hp₂] at h; apply h1
        exact ⟨Fin.ext (by
          have hval := congrArg Fin.val h.1
          simp only [leftSubIdx_val] at hval; exact hval), h.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]
  · have hp₁ := qpe_symm_rightIdx j i₁; have hp₂ := qpe_symm_rightIdx j i₂
    set q₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i₁
    set q₂ := (quadrantPartitionEquiv k j.val j.isLt).symm i₂
    simp only [quadD_apply, ProvisionalBuffer.toBlockMatrixS_apply]
    by_cases h1 : q₁.1 = q₂.1 ∧ q₁.2.1 = q₂.2.1
    · have h1' :
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).2.1 := by
        rw [hp₁, hp₂]; exact ⟨congrArg (rightSubIdx j.isLt) h1.1, h1.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
      by_cases hb : q₁.2.1.val = 0
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1.val = 0 := by rw [hp₁]; exact hb
        rw [dite_eq_left_of_eq_true (eq_true hb'), dite_eq_left_of_eq_true (eq_true hb)]
        have hs1 := congrArg Prod.fst hp₁
        rw [show (rightBuf buf).SD q₁.1 = (buf.SD (rightSubIdx j.isLt q₁.1)).reindex _ _ from rfl]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr buf.SD hs1 (by rw [hp₁]) (by rw [hp₂]) rfl rfl
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1.val ≠ 0 := by rw [hp₁]; exact hb
        rw [dite_eq_right_of_eq_false (eq_false hb'), dite_eq_right_of_eq_false (eq_false hb)]
        have hs1 := congrArg Prod.fst hp₁
        rw [show (rightBuf buf).SA q₁.1 = (buf.SA (rightSubIdx j.isLt q₁.1)).reindex _ _ from rfl]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr buf.SA hs1 (by rw [hp₁]) (by rw [hp₂]) rfl rfl
    · have h1' : ¬(((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).2.1) := fun h => by
        rw [hp₁, hp₂] at h; apply h1
        exact ⟨Fin.ext (by
          have hval := congrArg Fin.val h.1
          simp only [rightSubIdx_val] at hval; omega), h.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]

private theorem diagInv1x1_quads {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [CommRing R]
    (src M_inv : BlockMatrix sizes sizes R) :
    quadA (diagInv1x1 src M_inv) = diagInv1x1 (quadA src) (quadA M_inv) ∧
    quadD (diagInv1x1 src M_inv) = diagInv1x1 (quadD src) (quadD M_inv) ∧
    quadB (diagInv1x1 src M_inv) = quadB M_inv ∧
    quadC (diagInv1x1 src M_inv) = quadC M_inv := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ <;>
    simp only [quadA_apply, quadB_apply, quadC_apply, quadD_apply, diagInv1x1_apply]
  · by_cases h : i₁ = i₂
    · subst h; simp only [↓reduceDIte]; rfl
    · have hne : leftIdx i₁ ≠ leftIdx i₂ :=
        fun he => h (Fin.ext (by simpa [leftIdx_def] using congrArg Fin.val he))
      simp [h, hne]
  · by_cases h : i₁ = i₂
    · subst h; simp only [↓reduceDIte]; rfl
    · have hne : rightIdx i₁ ≠ rightIdx i₂ :=
        fun he => h (Fin.ext (by simpa [rightIdx_def] using congrArg Fin.val he))
      simp [h, hne]
  · rw [dite_eq_right_of_eq_false (eq_false fun h => by
      have := congrArg Fin.val h; simp [leftIdx_def, rightIdx_def] at this; omega)]
  · rw [dite_eq_right_of_eq_false (eq_false fun h => by
      have := congrArg Fin.val h; simp [leftIdx_def, rightIdx_def] at this; omega)]

private theorem subblockA_quadA_eq {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    subblockA (quadA M) j.val j.isLt l =
      (subblockA M j.val (Nat.lt_succ_of_lt j.isLt) (leftSubIdx l)).reindex
        (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)
        (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm) := by
  ext ⟨r, hr⟩ ⟨c, hc⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockA_apply, quadA_apply,
    blockIndexCongr_symm_apply]
  exact congrArg₂ M (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
    (blockIndex_ext_val (by simp [leftIdx_def]) rfl)

private theorem subblockD_quadA_eq {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    subblockD (quadA M) j.val j.isLt l =
      (subblockD M j.val (Nat.lt_succ_of_lt j.isLt) (leftSubIdx l)).reindex
        (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)
        (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm) := by
  ext ⟨r, hr⟩ ⟨c, hc⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockD_apply, quadA_apply,
    blockIndexCongr_symm_apply]
  exact congrArg₂ M (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
    (blockIndex_ext_val (by simp [leftIdx_def]) rfl)

private theorem subblockA_quadD_eq {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    subblockA (quadD M) j.val j.isLt l =
      (subblockA M j.val (Nat.lt_succ_of_lt j.isLt) (rightSubIdx j.isLt l)).reindex
        (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)
        (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm) := by
  have hpowj : 2 * 2 ^ (k - j.val - 1) * 2 ^ j.val = 2 ^ k := by
    rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  ext ⟨r, hr⟩ ⟨c, hc⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockA_apply, quadD_apply,
    blockIndexCongr_symm_apply]
  exact congrArg₂ M
    (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)
    (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)

private theorem subblockD_quadD_eq {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (j : Fin k) (l : Fin (2 ^ (k - j.val - 1))) :
    subblockD (quadD M) j.val j.isLt l =
      (subblockD M j.val (Nat.lt_succ_of_lt j.isLt) (rightSubIdx j.isLt l)).reindex
        (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)
        (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm) := by
  have hpowj : 2 * 2 ^ (k - j.val - 1) * 2 ^ j.val = 2 ^ k := by
    rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  ext ⟨r, hr⟩ ⟨c, hc⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockD_apply, quadD_apply,
    blockIndexCongr_symm_apply]
  exact congrArg₂ M
    (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)
    (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)

private theorem submatrix_mul_submatrix {l m n l' m' n' R : Type*}
    [Fintype m] [Fintype m'] [NonUnitalNonAssocSemiring R]
    (A : Matrix l m R) (B : Matrix m n R)
    (f : l' → l) (g : n' → n) (e : m ≃ m') :
    (A * B).submatrix f g = A.submatrix f e.symm * B.submatrix e.symm g := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun x => A (f i) x * B x (g j))).symm

private theorem submatrix_add_app {l n l' n' R : Type*} [Add R]
    (A B : Matrix l n R) (f : l' → l) (g : n' → n) :
    (A + B).submatrix f g = A.submatrix f g + B.submatrix f g := rfl

private theorem submatrix_neg_app {l n l' n' R : Type*} [Neg R]
    (A : Matrix l n R) (f : l' → l) (g : n' → n) :
    (-A).submatrix f g = -A.submatrix f g := rfl

private theorem upDownLevel_quads {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    [CommRing R] (j : Fin k)
    (buf : ProvisionalBuffer (k + 1) sizes ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ R)
    (M_inv : BlockMatrix sizes sizes R) :
    quadA (upDownLevel ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ buf M_inv) =
      upDownLevel j (leftBuf buf) (quadA M_inv) ∧
    quadD (upDownLevel ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ buf M_inv) =
      upDownLevel j (rightBuf buf) (quadD M_inv) ∧
    quadB (upDownLevel ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ buf M_inv) = quadB M_inv ∧
    quadC (upDownLevel ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ buf M_inv) = quadC M_inv := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
  · have hp₁ := qpe_symm_leftIdx j i₁; have hp₂ := qpe_symm_leftIdx j i₂
    set q₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i₁
    set q₂ := (quadrantPartitionEquiv k j.val j.isLt).symm i₂
    simp only [quadA_apply, upDownLevel_apply]
    by_cases h1 : q₁.1 = q₂.1 ∧ q₁.2.1 ≠ q₂.2.1
    · have h1' :
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1 ≠
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).2.1 := by
        rw [hp₁, hp₂]; exact ⟨congrArg leftSubIdx h1.1, h1.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
      by_cases hb : q₁.2.1.val = 0
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1.val = 0 := by rw [hp₁]; exact hb
        rw [dite_eq_left_of_eq_true (eq_true hb'), dite_eq_left_of_eq_true (eq_true hb)]
        have hmul : (leftBuf buf).Rblk q₁.1 * subblockD (quadA M_inv) j.val j.isLt q₁.1 =
            (buf.Rblk (leftSubIdx q₁.1) *
              subblockD M_inv j.val (Nat.lt_succ_of_lt j.isLt) (leftSubIdx q₁.1)).reindex
              (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes q₁.1).symm)
              (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes q₁.1).symm) := by
          simp only [leftBuf, subblockD_quadA_eq, Matrix.reindex_apply]
          rw [← submatrix_mul_submatrix _ _ _ _
              (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes q₁.1).symm)]
        rw [hmul]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr (fun l => buf.Rblk l * subblockD M_inv j.val _ l)
          (congrArg Prod.fst hp₁) (by rw [hp₁]) (by rw [hp₂]) rfl rfl
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1.val ≠ 0 := by rw [hp₁]; exact hb
        rw [dite_eq_right_of_eq_false (eq_false hb'), dite_eq_right_of_eq_false (eq_false hb)]
        have hmul : (leftBuf buf).L q₁.1 * subblockA (quadA M_inv) j.val j.isLt q₁.1 =
            (buf.L (leftSubIdx q₁.1) *
              subblockA M_inv j.val (Nat.lt_succ_of_lt j.isLt) (leftSubIdx q₁.1)).reindex
              (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes q₁.1).symm)
              (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes q₁.1).symm) := by
          simp only [leftBuf, subblockA_quadA_eq, Matrix.reindex_apply]
          rw [← submatrix_mul_submatrix _ _ _ _
              (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes q₁.1).symm)]
        rw [hmul]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr (fun l => buf.L l * subblockA M_inv j.val _ l)
          (congrArg Prod.fst hp₁) (by rw [hp₁]) (by rw [hp₂]) rfl rfl
    · have h1' : ¬(((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₁)).2.1 ≠
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (leftIdx i₂)).2.1) := fun h => by
        rw [hp₁, hp₂] at h; apply h1
        exact ⟨Fin.ext (by
          have hval := congrArg Fin.val h.1
          simp only [leftSubIdx_val] at hval; exact hval), h.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]
  · have hp₁ := qpe_symm_rightIdx j i₁; have hp₂ := qpe_symm_rightIdx j i₂
    set q₁ := (quadrantPartitionEquiv k j.val j.isLt).symm i₁
    set q₂ := (quadrantPartitionEquiv k j.val j.isLt).symm i₂
    simp only [quadD_apply, upDownLevel_apply]
    by_cases h1 : q₁.1 = q₂.1 ∧ q₁.2.1 ≠ q₂.2.1
    · have h1' :
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1 ≠
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).2.1 := by
        rw [hp₁, hp₂]; exact ⟨congrArg (rightSubIdx j.isLt) h1.1, h1.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
      by_cases hb : q₁.2.1.val = 0
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1.val = 0 := by rw [hp₁]; exact hb
        rw [dite_eq_left_of_eq_true (eq_true hb'), dite_eq_left_of_eq_true (eq_true hb)]
        have hmul : (rightBuf buf).Rblk q₁.1 * subblockD (quadD M_inv) j.val j.isLt q₁.1 =
            (buf.Rblk (rightSubIdx j.isLt q₁.1) *
              subblockD M_inv j.val (Nat.lt_succ_of_lt j.isLt) (rightSubIdx j.isLt q₁.1)).reindex
              (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes q₁.1).symm)
              (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes q₁.1).symm) := by
          simp only [rightBuf, subblockD_quadD_eq, Matrix.reindex_apply]
          rw [← submatrix_mul_submatrix _ _ _ _
              (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes q₁.1).symm)]
        rw [hmul]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr (fun l => buf.Rblk l * subblockD M_inv j.val _ l)
          (congrArg Prod.fst hp₁) (by rw [hp₁]) (by rw [hp₂]) rfl rfl
      · have hb' : ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1.val ≠ 0 := by rw [hp₁]; exact hb
        rw [dite_eq_right_of_eq_false (eq_false hb'), dite_eq_right_of_eq_false (eq_false hb)]
        have hmul : (rightBuf buf).L q₁.1 * subblockA (quadD M_inv) j.val j.isLt q₁.1 =
            (buf.L (rightSubIdx j.isLt q₁.1) *
              subblockA M_inv j.val (Nat.lt_succ_of_lt j.isLt) (rightSubIdx j.isLt q₁.1)).reindex
              (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes q₁.1).symm)
              (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes q₁.1).symm) := by
          simp only [rightBuf, subblockA_quadD_eq, Matrix.reindex_apply]
          rw [← submatrix_mul_submatrix _ _ _ _
              (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes q₁.1).symm)]
        rw [hmul]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockIndexCongr_symm_apply]
        exact blockEntry_congr (fun l => buf.L l * subblockA M_inv j.val _ l)
          (congrArg Prod.fst hp₁) (by rw [hp₁]) (by rw [hp₂]) rfl rfl
    · have h1' : ¬(((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).1 =
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).1 ∧
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₁)).2.1 ≠
          ((quadrantPartitionEquiv (k + 1) j.val (Nat.lt_succ_of_lt j.isLt)).symm
            (rightIdx i₂)).2.1) := fun h => by
        rw [hp₁, hp₂] at h; apply h1
        exact ⟨Fin.ext (by
          have hval := congrArg Fin.val h.1
          simp only [rightSubIdx_val] at hval; omega), h.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]
  · have hp₁ := qpe_symm_leftIdx j i₁; have hp₂ := qpe_symm_rightIdx j i₂
    simp only [quadB_apply, upDownLevel_apply]
    rw [dite_eq_right_of_eq_false (eq_false fun h => by
      rw [hp₁, hp₂] at h; exact leftSubIdx_ne_rightSubIdx j _ _ h.1)]
  · have hp₁ := qpe_symm_rightIdx j i₁; have hp₂ := qpe_symm_leftIdx j i₂
    simp only [quadC_apply, upDownLevel_apply]
    rw [dite_eq_right_of_eq_false (eq_false fun h => by
      rw [hp₁, hp₂] at h; exact (leftSubIdx_ne_rightSubIdx j _ _).symm h.1)]

private theorem computeLRSLevel_quads {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    [CommRing R] (j : Fin k) (src M_inv : BlockMatrix sizes sizes R) :
    leftBuf (computeLRSLevel ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ src M_inv) =
      computeLRSLevel j (quadA src) (quadA M_inv) ∧
    rightBuf (computeLRSLevel ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ src M_inv) =
      computeLRSLevel j (quadD src) (quadD M_inv) := by
  have hL : ∀ l, subblockB (quadA src) j.val j.isLt l =
      (subblockB src j.val (Nat.lt_succ_of_lt j.isLt) (leftSubIdx l)).reindex
        (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)
        (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm) := fun l => by
    ext ⟨r, _⟩ ⟨c, _⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockB_apply, quadA_apply,
      blockIndexCongr_symm_apply]
    exact congrArg₂ src (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
      (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
  have hC : ∀ l, subblockC (quadA src) j.val j.isLt l =
      (subblockC src j.val (Nat.lt_succ_of_lt j.isLt) (leftSubIdx l)).reindex
        (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)
        (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm) := fun l => by
    ext ⟨r, _⟩ ⟨c, _⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockC_apply, quadA_apply,
      blockIndexCongr_symm_apply]
    exact congrArg₂ src (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
      (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
  have hpowj : 2 * 2 ^ (k - j.val - 1) * 2 ^ j.val = 2 ^ k := by
    rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  have hR_B : ∀ l, subblockB (quadD src) j.val j.isLt l =
      (subblockB src j.val (Nat.lt_succ_of_lt j.isLt) (rightSubIdx j.isLt l)).reindex
        (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)
        (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm) := fun l => by
    ext ⟨r, _⟩ ⟨c, _⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockB_apply, quadD_apply,
      blockIndexCongr_symm_apply]
    exact congrArg₂ src
      (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)
      (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)
  have hR_C : ∀ l, subblockC (quadD src) j.val j.isLt l =
      (subblockC src j.val (Nat.lt_succ_of_lt j.isLt) (rightSubIdx j.isLt l)).reindex
        (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)
        (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm) := fun l => by
    ext ⟨r, _⟩ ⟨c, _⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockC_apply, quadD_apply,
      blockIndexCongr_symm_apply]
    exact congrArg₂ src
      (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)
      (blockIndex_ext_val (by simp [rightIdx_def]; linarith) rfl)
  constructor <;> refine ProvisionalBuffer.ext ?_ ?_ ?_ ?_ <;> funext l <;>
    dsimp [leftBuf, rightBuf] <;>
    simp only [subblockA_quadA_eq, subblockD_quadA_eq, subblockA_quadD_eq, subblockD_quadD_eq,
      hL, hC, hR_B, hR_C, Matrix.reindex_apply]
  · rw [submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
      (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)]
  · rw [submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
      (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)]
  · rw [submatrix_add_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm),
      submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (leftSubIdx_sizesD j.isLt sizes l).symm)]
  · rw [submatrix_add_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm),
      submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (leftSubIdx_sizesA j.isLt sizes l).symm)]
  · rw [submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
      (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)]
  · rw [submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
      (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)]
  · rw [submatrix_add_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm),
      submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (rightSubIdx_sizesD j.isLt sizes l).symm)]
  · rw [submatrix_add_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm),
      submatrix_neg_app, submatrix_mul_submatrix _ _ _ _
        (blockIndexCongr (rightSubIdx_sizesA j.isLt sizes l).symm)]

private theorem computeLRSLevel_top {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    [CommRing R] (M M_inv : BlockMatrix sizes sizes R) :
    let buf := computeLRSLevel ⟨k, Nat.lt_succ_self k⟩ M M_inv
    let eA := blockIndexCongr (topSizesA_eq_leftHalf sizes)
    let eD := blockIndexCongr (topSizesD_eq_rightHalf sizes)
    (buf.L 0).reindex eD eA = -(quadD M_inv * quadC M) ∧
    (buf.Rblk 0).reindex eA eD = -(quadA M_inv * quadB M) ∧
    buf.toBlockMatrixS = fromQuadBlocks
      (quadA M + quadB M * (-(quadD M_inv * quadC M))) 0 0
      (quadD M + quadC M * (-(quadA M_inv * quadB M))) := by
  intro buf eA eD
  have h := subblockX_top_eq M; have hi := subblockX_top_eq M_inv
  have hs := subblockX_top_eq buf.toBlockMatrixS
  have hA : (subblockA M k (Nat.lt_succ_self k) 0).reindex eA eA = quadA M := by
    ext p q; exact congrFun₂ h (.inl p) (.inl q)
  have hB : (subblockB M k (Nat.lt_succ_self k) 0).reindex eA eD = quadB M := by
    ext p q; exact congrFun₂ h (.inl p) (.inr q)
  have hC : (subblockC M k (Nat.lt_succ_self k) 0).reindex eD eA = quadC M := by
    ext p q; exact congrFun₂ h (.inr p) (.inl q)
  have hD : (subblockD M k (Nat.lt_succ_self k) 0).reindex eD eD = quadD M := by
    ext p q; exact congrFun₂ h (.inr p) (.inr q)
  have hAi : (subblockA M_inv k (Nat.lt_succ_self k) 0).reindex eA eA = quadA M_inv := by
    ext p q; exact congrFun₂ hi (.inl p) (.inl q)
  have hDi : (subblockD M_inv k (Nat.lt_succ_self k) 0).reindex eD eD = quadD M_inv := by
    ext p q; exact congrFun₂ hi (.inr p) (.inr q)
  have hsA : (subblockA buf.toBlockMatrixS k (Nat.lt_succ_self k) 0).reindex eA eA =
      quadA buf.toBlockMatrixS := by
    ext p q; exact congrFun₂ hs (.inl p) (.inl q)
  have hsD : (subblockD buf.toBlockMatrixS k (Nat.lt_succ_self k) 0).reindex eD eD =
      quadD buf.toBlockMatrixS := by
    ext p q; exact congrFun₂ hs (.inr p) (.inr q)
  have hL : (buf.L 0).reindex eD eA = -(quadD M_inv * quadC M) := by
    rw [← hDi, ← hC]; dsimp only [buf]; rw [computeLRSLevel_L]
    dsimp only [Matrix.reindex_apply]
    rw [submatrix_neg_app, submatrix_mul_submatrix _ _ _ _ eD]
  have hR : (buf.Rblk 0).reindex eA eD = -(quadA M_inv * quadB M) := by
    rw [← hAi, ← hB]; dsimp only [buf]; rw [computeLRSLevel_Rblk]
    dsimp only [Matrix.reindex_apply]
    rw [submatrix_neg_app, submatrix_mul_submatrix _ _ _ _ eA]
  have hSD : (buf.SD 0).reindex eA eA = quadA M + quadB M * (-(quadD M_inv * quadC M)) := by
    rw [← hA, ← hB, ← hDi, ← hC]; dsimp only [buf]; rw [computeLRSLevel_SD]
    dsimp only [Matrix.reindex_apply]
    rw [submatrix_add_app, submatrix_mul_submatrix _ _ _ _ eD, submatrix_neg_app,
      submatrix_mul_submatrix _ _ _ _ eD]
  have hSA : (buf.SA 0).reindex eD eD = quadD M + quadC M * (-(quadA M_inv * quadB M)) := by
    rw [← hD, ← hC, ← hAi, ← hB]; dsimp only [buf]; rw [computeLRSLevel_SA]
    dsimp only [Matrix.reindex_apply]
    rw [submatrix_add_app, submatrix_mul_submatrix _ _ _ _ eA, submatrix_neg_app,
      submatrix_mul_submatrix _ _ _ _ eA]
  refine ⟨hL, hR, ?_⟩
  rw [← fromQuadBlocks_quad buf.toBlockMatrixS]; congr 1
  · rw [← hsA, buf.toBlockMatrixS_subblockA 0, hSD]
  · ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hp1 : (quadrantPartitionEquiv (k + 1) k (Nat.lt_succ_self k)).symm (leftIdx i₁) =
        (0, 0, i₁) := (quadrantPartitionEquiv (k + 1) k _).symm_apply_eq.mpr
      (Fin.ext (by simp [leftIdx_def]))
    have hp2 : (quadrantPartitionEquiv (k + 1) k (Nat.lt_succ_self k)).symm (rightIdx i₂) =
        (0, 1, i₂) := (quadrantPartitionEquiv (k + 1) k _).symm_apply_eq.mpr
      (Fin.ext (by simp [rightIdx_def]))
    simp only [quadB_apply, ProvisionalBuffer.toBlockMatrixS_apply, Matrix.zero_apply]
    rw [dite_eq_right_of_eq_false (eq_false fun h => by
      rw [hp1, hp2] at h; exact one_ne_zero (congrArg Fin.val h.2).symm)]
  · ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hp1 : (quadrantPartitionEquiv (k + 1) k (Nat.lt_succ_self k)).symm (rightIdx i₁) =
        (0, 1, i₁) := (quadrantPartitionEquiv (k + 1) k _).symm_apply_eq.mpr
      (Fin.ext (by simp [rightIdx_def]))
    have hp2 : (quadrantPartitionEquiv (k + 1) k (Nat.lt_succ_self k)).symm (leftIdx i₂) =
        (0, 0, i₂) := (quadrantPartitionEquiv (k + 1) k _).symm_apply_eq.mpr
      (Fin.ext (by simp [leftIdx_def]))
    simp only [quadC_apply, ProvisionalBuffer.toBlockMatrixS_apply, Matrix.zero_apply]
    rw [dite_eq_right_of_eq_false (eq_false fun h => by
      rw [hp1, hp2] at h; exact one_ne_zero (congrArg Fin.val h.2))]
  · rw [← hsD, buf.toBlockMatrixS_subblockD 0, hSA]

private theorem upDownLevel_top {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [CommRing R]
    (buf : ProvisionalBuffer (k + 1) sizes ⟨k, Nat.lt_succ_self k⟩ R)
    (M_inv : BlockMatrix sizes sizes R) :
    let eA := blockIndexCongr (topSizesA_eq_leftHalf sizes)
    let eD := blockIndexCongr (topSizesD_eq_rightHalf sizes)
    upDownLevel ⟨k, Nat.lt_succ_self k⟩ buf M_inv =
      fromQuadBlocks (quadA M_inv) ((buf.Rblk 0).reindex eA eD * quadD M_inv)
        ((buf.L 0).reindex eD eA * quadA M_inv) (quadD M_inv) := by
  intro eA eD
  have hi := subblockX_top_eq M_inv
  have hAi : (subblockA M_inv k (Nat.lt_succ_self k) 0).reindex eA eA = quadA M_inv := by
    ext p q; exact congrFun₂ hi (.inl p) (.inl q)
  have hDi : (subblockD M_inv k (Nat.lt_succ_self k) 0).reindex eD eD = quadD M_inv := by
    ext p q; exact congrFun₂ hi (.inr p) (.inr q)
  have hqpL : ∀ i : Fin (2 ^ k),
      (quadrantPartitionEquiv (k + 1) k (Nat.lt_succ_self k)).symm (leftIdx i) = (0, 0, i) :=
    fun i => (quadrantPartitionEquiv (k + 1) k _).symm_apply_eq.mpr
      (Fin.ext (by simp [leftIdx_def]))
  have hqpR : ∀ i : Fin (2 ^ k),
      (quadrantPartitionEquiv (k + 1) k (Nat.lt_succ_self k)).symm (rightIdx i) = (0, 1, i) :=
    fun i => (quadrantPartitionEquiv (k + 1) k _).symm_apply_eq.mpr
      (Fin.ext (by simp [rightIdx_def]))
  rw [← fromQuadBlocks_quad (upDownLevel ⟨k, Nat.lt_succ_self k⟩ buf M_inv)]; congr 1
  · ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hp1 := hqpL i₁; have hp2 := hqpL i₂
    simp only [quadA_apply, upDownLevel_apply]
    rw [dite_eq_right_of_eq_false (eq_false fun h => by rw [hp1, hp2] at h; exact h.2 rfl)]
  · ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hp1 := hqpL i₁; have hp2 := hqpR i₂
    simp only [quadB_apply, upDownLevel_apply]
    split_ifs with h1 h2
    · rw [← hDi]; dsimp only [Matrix.reindex_apply]
      rw [← submatrix_mul_submatrix _ _ _ _ eD]
      dsimp only [Matrix.submatrix_apply, eA, eD]
      rw [blockIndexCongr_symm_apply, blockIndexCongr_symm_apply]; dsimp only
      exact blockEntry_congr (fun l => buf.Rblk l * subblockD M_inv k (Nat.lt_succ_self k) l)
        (congrArg Prod.fst hp1) (congrArg (Prod.snd ∘ Prod.snd) hp1)
        (congrArg (Prod.snd ∘ Prod.snd) hp2) rfl rfl
    · exfalso; rw [hp1] at h2; exact h2 rfl
    · exfalso; rw [hp1, hp2] at h1; exact h1 ⟨rfl, Fin.zero_ne_one⟩
  · ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hp1 := hqpR i₁; have hp2 := hqpL i₂
    simp only [quadC_apply, upDownLevel_apply]
    split_ifs with h1 h2
    · exfalso; rw [hp1] at h2; simp at h2
    · rw [← hAi]; dsimp only [Matrix.reindex_apply]
      rw [← submatrix_mul_submatrix _ _ _ _ eA]
      dsimp only [Matrix.submatrix_apply, eD, eA]
      rw [blockIndexCongr_symm_apply, blockIndexCongr_symm_apply]; dsimp only
      exact blockEntry_congr (fun l => buf.L l * subblockA M_inv k (Nat.lt_succ_self k) l)
        (congrArg Prod.fst hp1) (congrArg (Prod.snd ∘ Prod.snd) hp1)
        (congrArg (Prod.snd ∘ Prod.snd) hp2) rfl rfl
    · exfalso; rw [hp1, hp2] at h1; have hne : (1 : Fin 2) ≠ 0 := by decide
      exact h1 ⟨rfl, hne⟩
  · ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hp1 := hqpR i₁; have hp2 := hqpR i₂
    simp only [quadD_apply, upDownLevel_apply]
    rw [dite_eq_right_of_eq_false (eq_false fun h => by rw [hp1, hp2] at h; exact h.2 rfl)]

private theorem applyArrows_quads {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [CommRing R]
    (st : ParallelState (k + 1) sizes R) (arrows : List ℕ)
    (hb : ∀ m ∈ arrows, 1 ≤ m ∧ m ≤ k) (M_inv : BlockMatrix sizes sizes R) :
    quadA (applyArrows st.T_buf arrows M_inv) =
      applyArrows (leftState st).T_buf arrows (quadA M_inv) ∧
    quadD (applyArrows st.T_buf arrows M_inv) =
      applyArrows (rightState st).T_buf arrows (quadD M_inv) ∧
    quadB (applyArrows st.T_buf arrows M_inv) = quadB M_inv ∧
    quadC (applyArrows st.T_buf arrows M_inv) = quadC M_inv := by
  induction arrows generalizing M_inv with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a as ih =>
    have ha := hb a List.mem_cons_self
    have has : ∀ m ∈ as, 1 ≤ m ∧ m ≤ k := fun m hm => hb m (List.mem_cons_of_mem a hm)
    simp only [applyArrows_cons]
    rw [dite_eq_left_of_eq_true (eq_true ⟨ha.1, Nat.le_succ_of_le ha.2⟩),
      dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha)]
    have hq := upDownLevel_quads ⟨a - 1, by omega⟩ (st.T_buf ⟨a - 1, by omega⟩) M_inv
    have hih := ih has (upDownLevel ⟨a - 1, by omega⟩ (st.T_buf ⟨a - 1, by omega⟩) M_inv)
    refine ⟨?_, ?_, hih.2.2.1.trans hq.2.2.1, hih.2.2.2.trans hq.2.2.2⟩
    · simpa [leftState] using hih.1.trans (congrArg (applyArrows _ as) hq.1)
    · simpa [rightState] using hih.2.1.trans (congrArg (applyArrows _ as) hq.2.1)

private theorem execOp_quads {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [CommRing R]
    (M : BlockMatrix sizes sizes R) (M_L : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (M_R : BlockMatrix (rightHalf sizes) (rightHalf sizes) R)
    (st : ParallelState (k + 1) sizes R) (op op' : StepOp)
    (hop : match op, op' with
      | .diagAndUpDown src arrows, .diagAndUpDown src' arrows' =>
          arrows' = arrows ∧ (∀ m ∈ arrows, 1 ≤ m ∧ m ≤ k) ∧
          quadA (readSourceMatrix st M src') = readSourceMatrix (leftState st) M_L src ∧
          quadD (readSourceMatrix st M src') = readSourceMatrix (rightState st) M_R src
      | .computeLRS src sid, .computeLRS src' sid' =>
          sid' = sid ∧ 1 ≤ sid ∧ sid ≤ k ∧
          quadA (readSourceMatrix st M src') = readSourceMatrix (leftState st) M_L src ∧
          quadD (readSourceMatrix st M src') = readSourceMatrix (rightState st) M_R src
      | _, _ => False) :
    leftState (execOp M op' st) = execOp M_L op (leftState st) ∧
    rightState (execOp M op' st) = execOp M_R op (rightState st) ∧
    (execOp M op' st).T_buf ⟨k, Nat.lt_succ_self k⟩ = st.T_buf ⟨k, Nat.lt_succ_self k⟩ ∧
    (match op with
      | .diagAndUpDown _ _ =>
          quadB (execOp M op' st).M_inv = quadB st.M_inv ∧
          quadC (execOp M op' st).M_inv = quadC st.M_inv
      | .computeLRS _ _ => (execOp M op' st).M_inv = st.M_inv) := by
  cases op with
  | diagAndUpDown src arrows =>
    cases op' with
    | computeLRS _ _ => exact False.elim hop
    | diagAndUpDown src' arrows' =>
      rcases hop with ⟨rfl, har, hA, hD⟩
      simp only [execOp_diagAndUpDown]
      have hdi := diagInv1x1_quads (readSourceMatrix st M src') st.M_inv
      have harrows := applyArrows_quads st arrows' har
        (diagInv1x1 (readSourceMatrix st M src') st.M_inv)
      refine ⟨?_, ?_, trivial, harrows.2.2.1.trans hdi.2.2.1, harrows.2.2.2.trans hdi.2.2.2⟩
      · refine ParallelState.ext ?_ rfl
        change quadA _ = _; rw [harrows.1, hdi.1, hA]; rfl
      · refine ParallelState.ext ?_ rfl
        change quadD _ = _; rw [harrows.2.1, hdi.2.1, hD]; rfl
  | computeLRS src sid =>
    cases op' with
    | diagAndUpDown _ _ => exact False.elim hop
    | computeLRS src' sid' =>
      rcases hop with ⟨rfl, hs1, hsk, hA, hD⟩
      simp only [execOp_computeLRS]
      have h1 : 1 ≤ sid' ∧ sid' ≤ k + 1 := ⟨hs1, Nat.le_succ_of_le hsk⟩
      have h2 : 1 ≤ sid' ∧ sid' ≤ k := ⟨hs1, hsk⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
        dite_eq_left_of_eq_true (eq_true h2)]
      have hcl := computeLRSLevel_quads ⟨sid' - 1, by omega⟩ (readSourceMatrix st M src') st.M_inv
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨sid' - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      refine ⟨ParallelState.ext rfl (funext fun i => ?_),
        ParallelState.ext rfl (funext fun i => ?_), ?_, rfl⟩
      · dsimp only [leftState]; by_cases hi : i = ⟨sid' - 1, by omega⟩
        · subst hi
          rw [dite_eq_left_of_eq_true
              (eq_true (rfl : (⟨sid' - 1, _⟩ : Fin (k + 1)) = ⟨sid' - 1, _⟩)),
            dite_eq_left_of_eq_true (eq_true (rfl : (⟨sid' - 1, _⟩ : Fin k) = ⟨sid' - 1, _⟩)),
            hcl.1, hA]
          rfl
        · have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨sid' - 1, by omega⟩ :=
            fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
          rw [dite_eq_right_of_eq_false (eq_false hi'), dite_eq_right_of_eq_false (eq_false hi)]
      · dsimp only [rightState]; by_cases hi : i = ⟨sid' - 1, by omega⟩
        · subst hi
          rw [dite_eq_left_of_eq_true
              (eq_true (rfl : (⟨sid' - 1, _⟩ : Fin (k + 1)) = ⟨sid' - 1, _⟩)),
            dite_eq_left_of_eq_true (eq_true (rfl : (⟨sid' - 1, _⟩ : Fin k) = ⟨sid' - 1, _⟩)),
            hcl.2, hD]
          rfl
        · have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨sid' - 1, by omega⟩ :=
            fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
          rw [dite_eq_right_of_eq_false (eq_false hi'), dite_eq_right_of_eq_false (eq_false hi)]
      · dsimp only; rw [dite_eq_right_of_eq_false (eq_false hne)]

private theorem readSource_quads_id {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [Zero R]
    (st : ParallelState (k + 1) sizes R) (M : BlockMatrix sizes sizes R) (src : MatrixSource)
    (hsrc : ∀ cid, src = .provisional cid → 1 ≤ cid ∧ cid ≤ k) :
    quadA (readSourceMatrix st M src) = readSourceMatrix (leftState st) (quadA M) src ∧
    quadD (readSourceMatrix st M src) = readSourceMatrix (rightState st) (quadD M) src := by
  cases src with
  | inputMatrix => exact ⟨rfl, rfl⟩
  | provisional cid =>
    have hc := hsrc cid rfl
    rw [readSourceMatrix_provisional st M hc.1 (Nat.le_succ_of_le hc.2),
      readSourceMatrix_provisional (leftState st) (quadA M) hc.1 hc.2,
      readSourceMatrix_provisional (rightState st) (quadD M) hc.1 hc.2]
    let j : Fin k := ⟨cid - 1, by omega⟩
    exact quad_toBlockMatrixS (st.T_buf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

private theorem readSource_quads_top {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [Zero R]
    (st : ParallelState (k + 1) sizes R) (M : BlockMatrix sizes sizes R)
    (SD : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (SA : BlockMatrix (rightHalf sizes) (rightHalf sizes) R)
    (htop : (st.T_buf ⟨k, Nat.lt_succ_self k⟩).toBlockMatrixS = fromQuadBlocks SD 0 0 SA)
    (src : MatrixSource) (hsrc : ∀ cid, src = .provisional cid → 1 ≤ cid ∧ cid ≤ k) :
    quadA (readSourceMatrix st M (mapSrcTop k src)) = readSourceMatrix (leftState st) SD src ∧
    quadD (readSourceMatrix st M (mapSrcTop k src)) = readSourceMatrix (rightState st) SA src := by
  cases src with
  | inputMatrix =>
    dsimp only [mapSrcTop]
    rw [readSourceMatrix_provisional st M (Nat.le_add_left 1 k) le_rfl,
      readSourceMatrix_input, readSourceMatrix_input]
    have hidx : (⟨(k + 1) - 1, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := rfl
    rw [hidx, htop]; exact ⟨quadA_fromQuadBlocks _ _ _ _, quadD_fromQuadBlocks _ _ _ _⟩
  | provisional cid =>
    have hc := hsrc cid rfl; dsimp only [mapSrcTop]
    rw [readSourceMatrix_provisional st M hc.1 (Nat.le_succ_of_le hc.2),
      readSourceMatrix_provisional (leftState st) SD hc.1 hc.2,
      readSourceMatrix_provisional (rightState st) SA hc.1 hc.2]
    let j : Fin k := ⟨cid - 1, by omega⟩
    exact quad_toBlockMatrixS (st.T_buf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)

private theorem execStepsFrom_phase1 {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    [CommRing R] (M : BlockMatrix sizes sizes R) :
    ∀ n start, 1 ≤ start → start + n ≤ stepCount k + 1 →
      ∀ (st : ParallelState (k + 1) sizes R),
      let st' := execStepsFrom (k + 1) sizes M start n st
      leftState st' = execStepsFrom k (leftHalf sizes) (quadA M) start n (leftState st) ∧
      rightState st' = execStepsFrom k (rightHalf sizes) (quadD M) start n (rightState st) ∧
      st'.T_buf ⟨k, Nat.lt_succ_self k⟩ = st.T_buf ⟨k, Nat.lt_succ_self k⟩ ∧
      quadB st'.M_inv = quadB st.M_inv ∧ quadC st'.M_inv = quadC st.M_inv
  | 0, _, _, _, st => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, start, hst, hend, st => by
    have hs : start ≤ stepCount k := by omega
    have hbnd := decodeStepOp_provisional_bounds hst hs
    have hstep :
        leftState (execStep (k + 1) sizes M start st) =
          execStep k (leftHalf sizes) (quadA M) start (leftState st) ∧
        rightState (execStep (k + 1) sizes M start st) =
          execStep k (rightHalf sizes) (quadD M) start (rightState st) ∧
        (execStep (k + 1) sizes M start st).T_buf ⟨k, Nat.lt_succ_self k⟩ =
          st.T_buf ⟨k, Nat.lt_succ_self k⟩ ∧
        quadB (execStep (k + 1) sizes M start st).M_inv = quadB st.M_inv ∧
        quadC (execStep (k + 1) sizes M start st).M_inv = quadC st.M_inv := by
      rw [execStep_def, execStep_def, execStep_def, decodeStepOp_lt_stepCount hst hs]
      cases hop : decodeStepOp k start with
      | diagAndUpDown src arrows =>
        rw [hop] at hbnd; have hr := readSource_quads_id st M src hbnd.1
        exact execOp_quads M (quadA M) (quadD M) st (.diagAndUpDown src arrows)
          (.diagAndUpDown src arrows) ⟨rfl, hbnd.2, hr.1, hr.2⟩
      | computeLRS src sid =>
        rw [hop] at hbnd; have hr := readSource_quads_id st M src hbnd.1
        have hq := execOp_quads M (quadA M) (quadD M) st (.computeLRS src sid)
          (.computeLRS src sid) ⟨rfl, hbnd.2.1, hbnd.2.2, hr.1, hr.2⟩
        exact ⟨hq.1, hq.2.1, hq.2.2.1, congrArg quadB hq.2.2.2, congrArg quadC hq.2.2.2⟩
    have hih := execStepsFrom_phase1 M n (start + 1) (by omega) (by omega)
      (execStep (k + 1) sizes M start st)
    rw [execStepsFrom_succ, execStepsFrom_succ, execStepsFrom_succ]
    exact ⟨hih.1.trans (by rw [hstep.1]), hih.2.1.trans (by rw [hstep.2.1]),
      hih.2.2.1.trans hstep.2.2.1, hih.2.2.2.1.trans hstep.2.2.2.1,
      hih.2.2.2.2.trans hstep.2.2.2.2⟩

private theorem execStepsFrom_phase2 {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    [CommRing R] (M : BlockMatrix sizes sizes R)
    (SD : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (SA : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) :
    ∀ n start, 1 ≤ start → start + n ≤ stepCount k →
      ∀ (st : ParallelState (k + 1) sizes R),
      (st.T_buf ⟨k, Nat.lt_succ_self k⟩).toBlockMatrixS = fromQuadBlocks SD 0 0 SA →
      let st' := execStepsFrom (k + 1) sizes M (2 ^ (k + 1) + start) n st
      leftState st' = execStepsFrom k (leftHalf sizes) SD start n (leftState st) ∧
      rightState st' = execStepsFrom k (rightHalf sizes) SA start n (rightState st) ∧
      st'.T_buf ⟨k, Nat.lt_succ_self k⟩ = st.T_buf ⟨k, Nat.lt_succ_self k⟩
  | 0, _, _, _, st, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, start, hst, hend, st, htop => by
    have hlt : start < stepCount k := by omega
    have hbnd := decodeStepOp_provisional_bounds hst hlt.le
    have hstep :
        leftState (execStep (k + 1) sizes M (2 ^ (k + 1) + start) st) =
          execStep k (leftHalf sizes) SD start (leftState st) ∧
        rightState (execStep (k + 1) sizes M (2 ^ (k + 1) + start) st) =
          execStep k (rightHalf sizes) SA start (rightState st) ∧
        (execStep (k + 1) sizes M (2 ^ (k + 1) + start) st).T_buf ⟨k, Nat.lt_succ_self k⟩ =
          st.T_buf ⟨k, Nat.lt_succ_self k⟩ := by
      rw [execStep_def, execStep_def, execStep_def, decodeStepOp_phase2_lt hst hlt]
      cases hop : decodeStepOp k start with
      | diagAndUpDown src arrows =>
        rw [hop] at hbnd; dsimp only [mapStepSrc]
        have hr := readSource_quads_top st M SD SA htop src hbnd.1
        have hq := execOp_quads M SD SA st (.diagAndUpDown src arrows)
          (.diagAndUpDown (mapSrcTop k src) arrows) ⟨rfl, hbnd.2, hr.1, hr.2⟩
        exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
      | computeLRS src sid =>
        rw [hop] at hbnd; dsimp only [mapStepSrc]
        have hr := readSource_quads_top st M SD SA htop src hbnd.1
        have hq := execOp_quads M SD SA st (.computeLRS src sid)
          (.computeLRS (mapSrcTop k src) sid) ⟨rfl, hbnd.2.1, hbnd.2.2, hr.1, hr.2⟩
        exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
    have htop' : ((execStep (k + 1) sizes M (2 ^ (k + 1) + start) st).T_buf
        ⟨k, Nat.lt_succ_self k⟩).toBlockMatrixS = fromQuadBlocks SD 0 0 SA := by
      rw [hstep.2.2, htop]
    have hih := execStepsFrom_phase2 M SD SA n (start + 1) (by omega) (by omega)
      (execStep (k + 1) sizes M (2 ^ (k + 1) + start) st) htop'
    rw [execStepsFrom_succ, execStepsFrom_succ, execStepsFrom_succ,
      show 2 ^ (k + 1) + start + 1 = 2 ^ (k + 1) + (start + 1) by omega]
    exact ⟨hih.1.trans (by rw [hstep.1]), hih.2.1.trans (by rw [hstep.2.1]),
      hih.2.2.trans hstep.2.2⟩

private theorem execStepsFrom_correct :
    ∀ {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
      (M : BlockMatrix sizes sizes R), HasDyadicInvertiblePivotsAD M →
      ∀ (st₀ : ParallelState k sizes R),
        (execStepsFrom k sizes M 1 (stepCount k) st₀).M_inv = M⁻¹
  | 0, sizes, R, _, M, hM, _st₀ => by
    rw [hasDyadicInvertiblePivotsAD_zero] at hM
    have hs : stepCount 0 = 1 := rfl
    have hd : decodeStepOp 0 1 = .diagAndUpDown .inputMatrix [] := by decide
    rw [hs, execStepsFrom_succ, execStepsFrom_zero, execStep_def, hd]
    simp only [execOp_diagAndUpDown, readSourceMatrix_input, applyArrows_nil]
    ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    have hi1 : i₁ = 0 := Fin.ext (by have := i₁.isLt; simp at this; omega)
    have hi2 : i₂ = 0 := Fin.ext (by have := i₂.isLt; simp at this; omega)
    subst hi1 hi2; simp only [diagInv1x1_apply, ↓reduceDIte]
    let e : BlockIndex sizes ≃ Fin (sizes 0) := (sizesBlockTreeEquiv 0 sizes).symm
    have hmeq : blockGridEquiv.symm M 0 0 = M.reindex e e := by ext p q; rfl
    rw [hmeq, Matrix.inv_reindex]; rfl
  | k + 1, sizes, R, _, M, hM, st₀ => by
    rw [hasDyadicInvertiblePivotsAD_succ] at hM
    rcases hM with ⟨hA, hD, hSA, hSD⟩
    set SD := schurComplementD (quadA M) (quadB M) (quadC M) (quadD M)
    set SA := schurComplementA (quadA M) (quadB M) (quadC M) (quadD M)
    have hsplit_count : stepCount (k + 1) = stepCount k + 1 + stepCount k := by
      rw [stepCount_eq_two_pow_sub_one, stepCount_eq_two_pow_sub_one, two_pow_succ_eq_twice]
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
    have hmid_eq : 1 + stepCount k = 2 ^ (k + 1) := by
      rw [stepCount_eq_two_pow_sub_one]; have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
    rw [hsplit_count, execStepsFrom_add, execStepsFrom_add]
    set st₁ := execStepsFrom (k + 1) sizes M 1 (stepCount k) st₀
    have hp1 := execStepsFrom_phase1 M (stepCount k) 1 le_rfl (by omega) st₀
    have hst1_A : quadA st₁.M_inv = (quadA M)⁻¹ := by
      change (leftState st₁).M_inv = _; rw [hp1.1]; exact execStepsFrom_correct (quadA M) hA _
    have hst1_D : quadD st₁.M_inv = (quadD M)⁻¹ := by
      change (rightState st₁).M_inv = _; rw [hp1.2.1]; exact execStepsFrom_correct (quadD M) hD _
    rw [execStepsFrom_succ, execStepsFrom_zero, execStep_def, hmid_eq,
      show 1 + (stepCount k + 1) = 2 ^ (k + 1) + 1 by omega, decodeStepOp_mid_step]
    set st₂ := execOp M (.computeLRS .inputMatrix (k + 1)) st₁
    have hst2_top : st₂.T_buf ⟨k, Nat.lt_succ_self k⟩ =
        computeLRSLevel ⟨k, Nat.lt_succ_self k⟩ M st₁.M_inv := by
      simp [st₂, execOp_computeLRS]
    have htop_props := computeLRSLevel_top M st₁.M_inv
    rw [hst1_A, hst1_D] at htop_props
    have hSD_def : quadA M + quadB M * (-((quadD M)⁻¹ * quadC M)) = SD := by
      dsimp only [SD]; rw [schurComplementD_def, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
    have hSA_def : quadD M + quadC M * (-((quadA M)⁻¹ * quadB M)) = SA := by
      dsimp only [SA]; rw [schurComplementA_def, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
    rw [hSD_def, hSA_def] at htop_props
    have hst2_S : (st₂.T_buf ⟨k, Nat.lt_succ_self k⟩).toBlockMatrixS =
        fromQuadBlocks SD 0 0 SA := by rw [hst2_top]; exact htop_props.2.2
    have hsc_pos : 1 ≤ stepCount k := by
      rw [stepCount_eq_two_pow_sub_one]; have : 2 ≤ 2 ^ (k + 1) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [two_pow_succ_eq_twice]; omega
      omega
    rw [show stepCount k = (stepCount k - 1) + 1 from (Nat.sub_add_cancel hsc_pos).symm,
      execStepsFrom_add]
    set st₃ := execStepsFrom (k + 1) sizes M (2 ^ (k + 1) + 1) (stepCount k - 1) st₂
    have hp2 := execStepsFrom_phase2 M SD SA (stepCount k - 1) 1 le_rfl (by omega) st₂ hst2_S
    have hst3_S : (st₃.T_buf ⟨k, Nat.lt_succ_self k⟩).toBlockMatrixS =
        fromQuadBlocks SD 0 0 SA := by rw [hp2.2.2]; exact hst2_S
    rw [show 2 ^ (k + 1) + 1 + (stepCount k - 1) = 2 ^ (k + 1) + stepCount k by omega,
      execStepsFrom_succ, execStepsFrom_zero, execStep_def]
    obtain ⟨src₀, arrows₀, hlast_k, hsrc0_bnd, har_bnd, hlast_k1⟩ := decodeStepOp_phase2_last k
    rw [hlast_k1, execOp_diagAndUpDown]; dsimp only
    rw [applyArrows_append, applyArrows_singleton_of_mem _ (by omega) le_rfl]
    have hr := readSource_quads_top st₃ M SD SA hst3_S src₀ hsrc0_bnd
    have hq := execOp_quads M SD SA st₃ (.diagAndUpDown src₀ arrows₀)
      (.diagAndUpDown (mapSrcTop k src₀) arrows₀) ⟨rfl, har_bnd, hr.1, hr.2⟩
    have hpreA : quadA (applyArrows st₃.T_buf arrows₀
        (diagInv1x1 (readSourceMatrix st₃ M (mapSrcTop k src₀)) st₃.M_inv)) = SD⁻¹ := by
      change (leftState (execOp M (.diagAndUpDown (mapSrcTop k src₀) arrows₀) st₃)).M_inv = _
      rw [hq.1, ← hlast_k, ← execStep_def, hp2.1]
      have hfull : execStep k (leftHalf sizes) SD (stepCount k)
          (execStepsFrom k (leftHalf sizes) SD 1 (stepCount k - 1) (leftState st₂)) =
          execStepsFrom k (leftHalf sizes) SD 1 (stepCount k) (leftState st₂) := by
        conv_rhs => rw [show stepCount k = (stepCount k - 1) + 1 by omega,
          execStepsFrom_add, execStepsFrom_succ, execStepsFrom_zero]
        rw [Nat.add_sub_cancel' hsc_pos]
      rw [hfull]; exact execStepsFrom_correct SD hSD (leftState st₂)
    have hpreD : quadD (applyArrows st₃.T_buf arrows₀
        (diagInv1x1 (readSourceMatrix st₃ M (mapSrcTop k src₀)) st₃.M_inv)) = SA⁻¹ := by
      change (rightState (execOp M (.diagAndUpDown (mapSrcTop k src₀) arrows₀) st₃)).M_inv = _
      rw [hq.2.1, ← hlast_k, ← execStep_def, hp2.2.1]
      have hfull : execStep k (rightHalf sizes) SA (stepCount k)
          (execStepsFrom k (rightHalf sizes) SA 1 (stepCount k - 1) (rightState st₂)) =
          execStepsFrom k (rightHalf sizes) SA 1 (stepCount k) (rightState st₂) := by
        conv_rhs => rw [show stepCount k = (stepCount k - 1) + 1 by omega,
          execStepsFrom_add, execStepsFrom_succ, execStepsFrom_zero]
        rw [Nat.add_sub_cancel' hsc_pos]
      rw [hfull]; exact execStepsFrom_correct SA hSA (rightState st₂)
    change upDownLevel ⟨k, Nat.lt_succ_self k⟩ (st₃.T_buf ⟨k, Nat.lt_succ_self k⟩) _ = M⁻¹
    rw [hp2.2.2, hst2_top, upDownLevel_top, hpreA, hpreD, htop_props.1, htop_props.2.1]
    have hM_inv := inv_fromQuadBlocks_by_ad hA.isUnit hD.isUnit hSA.isUnit hSD.isUnit
    rw [fromQuadBlocks_quad] at hM_inv
    rw [hM_inv]; simp [SD, SA, Matrix.neg_mul, Matrix.mul_assoc]

/-- End-to-end correctness theorem for `runParallelInversion`: under `HasDyadicInvertiblePivotsAD`,
executing steps `1 .. stepCount k` computes the exact inverse `M⁻¹`. -/
theorem HasDyadicInvertiblePivotsAD.runParallelInversion_eq_inv {k : ℕ}
    {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R] {M : BlockMatrix sizes sizes R}
    (hM : HasDyadicInvertiblePivotsAD M) : (runParallelInversion k sizes M).M_inv = M⁻¹ :=
  execStepsFrom_correct M hM (initParallelState k sizes R)

/-- Exact equivalence between the multi-buffer parallel algorithm `runParallelInversion` and the
recursive symmetric procedure `invertorByAD`. -/
theorem HasDyadicInvertiblePivotsAD.runParallelInversion_eq_invertorByAD {k : ℕ}
    {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R] {M : BlockMatrix sizes sizes R}
    (hM : HasDyadicInvertiblePivotsAD M) :
    (runParallelInversion k sizes M).M_inv =
      (invertorByAD (sizesBlockTree k sizes)
        (M.reindex (sizesBlockTreeEquiv k sizes).symm
          (sizesBlockTreeEquiv k sizes).symm)).reindex
        (sizesBlockTreeEquiv k sizes) (sizesBlockTreeEquiv k sizes) := by
  have hinv := (hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD M).mp hM
  rw [hM.runParallelInversion_eq_inv,
    (HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv _ _ hinv).2, Matrix.inv_reindex]
  ext p q; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

end Correctness

/-! ### 2. End-to-End `{2, 3, 4}`-Blocked `Fin m × Fin m` Parallel Inversion -/

section BlockedFinMatrix

/-- Dyadic `{2, 3, 4}` block-size profile typed directly over `Fin (2 ^ numProvisionalSets m)`. -/
abbrev dyadicBlockSizes (m : ℕ) : Fin (2 ^ numProvisionalSets m) → ℕ :=
  blockSizes m

/-- Canonical equivalence between `BlockIndex (dyadicBlockSizes m)` and `Fin m`. -/
def blockedFinEquiv (m : ℕ) : BlockIndex (dyadicBlockSizes m) ≃ Fin m :=
  (blockIndexEquiv (blockSizes m)).trans (finCongr (sum_blockSizes_eq m))

/-- Partition a square `m × m` matrix `A : Matrix (Fin m) (Fin m) R` into a `2^k × 2^k`
heterogeneous `BlockMatrix` according to `dyadicBlockSizes m` (`k = numProvisionalSets m`). -/
def toBlockedMatrix (m : ℕ) {R : Type*} (A : Matrix (Fin m) (Fin m) R) :
    BlockMatrix (dyadicBlockSizes m) (dyadicBlockSizes m) R :=
  A.reindex (blockedFinEquiv m).symm (blockedFinEquiv m).symm

/-- Definitional formula for `toBlockedMatrix`. -/
theorem toBlockedMatrix_def (m : ℕ) {R : Type*} (A : Matrix (Fin m) (Fin m) R) :
    toBlockedMatrix m A = A.reindex (blockedFinEquiv m).symm (blockedFinEquiv m).symm := rfl

/-- Execute the complete multi-buffer parallel blockwise inversion algorithm on `A : Matrix (Fin m)
(Fin m) R` using the `{2, 3, 4}` blocking scheme `blockSizes m` and reassemble the `m × m` result.
-/
noncomputable def runBlockedParallelInversion (m : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  ((runParallelInversion (numProvisionalSets m) (dyadicBlockSizes m)
      (toBlockedMatrix m A)).M_inv).reindex
    (blockedFinEquiv m) (blockedFinEquiv m)

/-- End-to-end correctness of `runBlockedParallelInversion` on `Matrix (Fin m) (Fin m) R`: whenever
the `{2, 3, 4}`-partitioned matrix `toBlockedMatrix m A` satisfies `HasDyadicInvertiblePivotsAD`,
the parallel schedule produces the exact inverse `A⁻¹` with diagonal blocks of order `{2, 3, 4}`
for all `m ≥ 2`. -/
theorem runBlockedParallelInversion_eq_inv {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin m) R} (hA : HasDyadicInvertiblePivotsAD (toBlockedMatrix m A)) :
    runBlockedParallelInversion m A = A⁻¹ := by
  rw [runBlockedParallelInversion,
    HasDyadicInvertiblePivotsAD.runParallelInversion_eq_inv (k := numProvisionalSets m)
      (sizes := dyadicBlockSizes m) hA,
    toBlockedMatrix, Matrix.inv_reindex]
  ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

end BlockedFinMatrix

end Papers.arxiv_2305_11103
