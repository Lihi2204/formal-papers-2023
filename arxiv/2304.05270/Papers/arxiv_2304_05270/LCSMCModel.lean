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

public import CslibFrontier.Computability.WordRAM.Function
public import Papers.arxiv_2304_05270.Defs
public import Papers.arxiv_2304_05270.RAMUtil
import CslibFrontier.Computability.WordRAM.InputArray
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming Model and Sliding-Window Sums for LCS-MC

Defines `LCSMCInstance`, its Word-RAM encoding, the 2D sliding-window sums `rowWinSum` (`A`) and
`boxWinSum` (`B`), and the binary DP tables `mcMat` (`M_p`) from Section 3 (`lem:specc`,
`main.tex:277-307`) of Adamson, Kosche, Koß, Manea, and Siemer (`arXiv:2304.05270`).

## Main definitions

* `LCSMCInstance`, `LCSMCInstance.encode`, `LCSMCInstance.FitsWidth`: input representation and
  Word-RAM width sufficiency for `LCS-MC` (reused by `LCS-MC-INC`, `LCS-1C`, and `LCS-O(1)C-SYNC`).
* `rowWinSum`, `boxWinSum`, `mcMat`: the sliding-sum matrices `A`, `B` and DP tables `M_p`.
* `HasMatchingCommonGCSubseq`: existence of a common `gc[1:p-1]`-subsequence with matching
  embeddings ending at `(i, j)`.

## Main results

* `rowWinSum_succ`, `boxWinSum_succ`, `boxWinSum_pos_iff`: sliding-window recurrences and box
  positivity characterization (`main.tex:296-306`).
* `mcMat_eq_one_iff`, `exists_mcMat_eq_one_iff`, `hasCommonGCSubseqOfLen_mono`: exact
  correctness of the `LCS-MC` dynamic program.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Word-RAM instance and encoding for `LCS-MC` -/

/-- An instance of `LCS-MC` (`main.tex:234-236`) over integer-encoded words `v, w : List ℕ`
with `|v| ≤ |w|` and a valid `(|v| - 1)`-tuple of gap-length constraints `gc`. -/
@[ext]
public structure LCSMCInstance where
  /-- First input string `v` of length `m`. -/
  v : List ℕ
  /-- Second input string `w` of length `n`. -/
  w : List ℕ
  /-- Tuple of `m - 1` gap-length constraints. -/
  gc : List GapConstraint
  /-- Length convention `m ≤ n` (`main.tex:217`). -/
  hmn : v.length ≤ w.length
  /-- Tuple length `|gc| = m - 1` (`main.tex:235`). -/
  hgc_len : gc.length = v.length - 1
  /-- Validity `0 ≤ ℓ ≤ u ≤ n` for every constraint (`main.tex:217`). -/
  hgc_valid : ∀ c ∈ gc, c.Valid w.length

namespace LCSMCInstance

/-- Flat word-list encoding `[m, n] ++ v ++ w ++ flatMap (fun c ↦ [c.lower, c.upper]) gc`. -/
@[expose] public def encode (I : LCSMCInstance) : List ℕ :=
  [I.v.length, I.w.length] ++ I.v ++ I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper])

/-- Explicit formula for `LCSMCInstance.encode`. -/
public theorem encode_eq (I : LCSMCInstance) :
    I.encode = [I.v.length, I.w.length] ++ I.v ++ I.w ++
      (I.gc.flatMap fun c ↦ [c.lower, c.upper]) := rfl

/-- Word-width sufficiency condition ensuring the input, working matrices, and intermediate
counters fit in `w`-bit words. -/
@[expose] public def FitsWidth (I : LCSMCInstance) (w : ℕ) : Prop :=
  Fits w (8 * I.v.length * I.w.length + 4 * I.v.length + 4 * I.w.length + 32) ∧
  (∀ a ∈ I.v, Fits w a) ∧ (∀ b ∈ I.w, Fits w b)

/-- Length of the encoded `LCS-MC` instance. -/
public theorem length_encode (I : LCSMCInstance) :
    I.encode.length = 2 + I.v.length + I.w.length + 2 * (I.v.length - 1) := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil,
    length_flatMap_gc, I.hgc_len]

/-- `FitsWidth` guarantees `InputFits` for `I.encode`. -/
public theorem FitsWidth.inputFits {I : LCSMCInstance} {w : ℕ} (hw : I.FitsWidth w) :
    InputFits w I.encode := by
  refine ⟨?_, ?_⟩
  · rw [I.length_encode]
    exact hw.1.of_le (by omega)
  · intro u hu
    simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hu
    rcases hu with (((rfl | rfl) | hv) | hw') | ⟨c, hc, rfl | rfl⟩
    · exact hw.1.of_le (by omega)
    · exact hw.1.of_le (by omega)
    · exact hw.2.1 u hv
    · exact hw.2.2 u hw'
    · have hcv := I.hgc_valid c hc
      exact hw.1.of_le (by have := hcv.1; have := hcv.2; omega)
    · have hcv := I.hgc_valid c hc
      exact hw.1.of_le (by have := hcv.2; omega)

/-- Every `LCS-MC` instance admits a fitting word width. -/
public theorem inputAdmissible :
    InputAdmissible (fun _ ↦ LCSMCInstance.encode) LCSMCInstance.FitsWidth := by
  intro I
  let B := 8 * I.v.length * I.w.length + 4 * I.v.length + 4 * I.w.length + 32
  let M := max B (max (I.v.foldr max 0) (I.w.foldr max 0))
  have hF : I.FitsWidth (M + 1) := by
    refine ⟨((fits_self M).of_le (le_max_left _ _)).mono (Nat.le_succ _),
      fun a ha ↦ ((fits_self M).of_le
        ((le_foldr_max I.v ha).trans ((le_max_left _ _).trans (le_max_right _ _)))).mono
        (Nat.le_succ _),
      fun b hb ↦ ((fits_self M).of_le
        ((le_foldr_max I.w hb).trans ((le_max_right _ _).trans (le_max_right _ _)))).mono
        (Nat.le_succ _)⟩
  exact ⟨M + 1, hF, hF.inputFits⟩

/-- Reading `m = |v|` from initial memory cell `1`. -/
public theorem init_mem_m {r : ℕ} (I : LCSMCInstance) :
    (Data.init I.encode : Data r).mem 1 = I.v.length := by
  simp [encode]

/-- Reading `n = |w|` from initial memory cell `2`. -/
public theorem init_mem_n {r : ℕ} (I : LCSMCInstance) :
    (Data.init I.encode : Data r).mem 2 = I.w.length := by
  simp [encode]

/-- Reading `v[i]` from initial memory cell `3 + i`. -/
public theorem init_mem_v {r : ℕ} (I : LCSMCInstance) {i : ℕ} (hi : i < I.v.length) :
    (Data.init I.encode : Data r).mem (3 + i) = I.v[i] := by
  have hsplit : I.encode = [I.v.length, I.w.length] ++
      (I.v ++ (I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper]))) := by
    simp [encode, List.append_assoc]
  rw [hsplit]
  have hlt : i < (I.v ++ (I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper]))).length := by
    simp; omega
  have hread := init_mem_append_getElem (r := r) [I.v.length, I.w.length]
    (I.v ++ (I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper]))) hlt
  simp only [List.length_cons, List.length_nil] at hread
  rw [hread, List.getElem_append_left hi]

/-- Reading `w[j]` from initial memory cell `3 + |v| + j`. -/
public theorem init_mem_w {r : ℕ} (I : LCSMCInstance) {j : ℕ} (hj : j < I.w.length) :
    (Data.init I.encode : Data r).mem (3 + I.v.length + j) = I.w[j] := by
  have hsplit : I.encode = ([I.v.length, I.w.length] ++ I.v) ++
      (I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper])) := by
    simp [encode, List.append_assoc]
  rw [hsplit]
  have hlt : j < (I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper])).length := by simp; omega
  have hread := init_mem_append_getElem (r := r) ([I.v.length, I.w.length] ++ I.v)
    (I.w ++ (I.gc.flatMap fun c ↦ [c.lower, c.upper])) hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hread
  have haddr : 2 + I.v.length + 1 + j = 3 + I.v.length + j := by omega
  rw [← haddr, hread, List.getElem_append_left hj]

/-- Reading `gc[r].lower` from initial memory cell `3 + |v| + |w| + 2 * r`. -/
public theorem init_mem_gc_lower {reg : ℕ} (I : LCSMCInstance) {r : ℕ} (hr : r < I.gc.length) :
    (Data.init I.encode : Data reg).mem (3 + I.v.length + I.w.length + 2 * r) =
      I.gc[r].lower := by
  have hsplit : I.encode = ([I.v.length, I.w.length] ++ I.v ++ I.w) ++
      (I.gc.flatMap fun c ↦ [c.lower, c.upper]) := rfl
  rw [hsplit]
  have hlt : 2 * r < (I.gc.flatMap fun c ↦ [c.lower, c.upper]).length := by
    rw [length_flatMap_gc]; omega
  have hread := init_mem_append_getElem (r := reg) ([I.v.length, I.w.length] ++ I.v ++ I.w)
    (I.gc.flatMap fun c ↦ [c.lower, c.upper]) hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hread
  have haddr : 2 + I.v.length + I.w.length + 1 + 2 * r = 3 + I.v.length + I.w.length + 2 * r := by
    omega
  rw [← haddr, hread]
  exact flatMap_gc_getElem_even I.gc hr

/-- Reading `gc[r].upper` from initial memory cell `3 + |v| + |w| + 2 * r + 1`. -/
public theorem init_mem_gc_upper {reg : ℕ} (I : LCSMCInstance) {r : ℕ} (hr : r < I.gc.length) :
    (Data.init I.encode : Data reg).mem (3 + I.v.length + I.w.length + 2 * r + 1) =
      I.gc[r].upper := by
  have hsplit : I.encode = ([I.v.length, I.w.length] ++ I.v ++ I.w) ++
      (I.gc.flatMap fun c ↦ [c.lower, c.upper]) := rfl
  rw [hsplit]
  have hlt : 2 * r + 1 < (I.gc.flatMap fun c ↦ [c.lower, c.upper]).length := by
    rw [length_flatMap_gc]; omega
  have hread := init_mem_append_getElem (r := reg) ([I.v.length, I.w.length] ++ I.v ++ I.w)
    (I.gc.flatMap fun c ↦ [c.lower, c.upper]) hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hread
  have haddr : 2 + I.v.length + I.w.length + 1 + (2 * r + 1) =
      3 + I.v.length + I.w.length + 2 * r + 1 := by omega
  rw [← haddr, hread]
  exact flatMap_gc_getElem_odd I.gc hr

end LCSMCInstance

/-! ## Sliding-window prefix sums and DP correctness (`main.tex:279-307`) -/

/-- Horizontal sliding-window sum `A[i, j] = ∑_{j - d < j' ≤ j} M(i, j')` (`main.tex:296`). -/
public def rowWinSum (M : ℕ → ℕ → ℕ) (d i j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (min d (j + 1)), M i (j - t)

/-- 2D sliding-window sum `B[i, j] = ∑_{i - d < i' ≤ i} A[i', j]` (`main.tex:297`). -/
public def boxWinSum (M : ℕ → ℕ → ℕ) (d i j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (min d (i + 1)), rowWinSum M d (i - s) j

/-- Recurrence for `rowWinSum` when `j = 0` and `1 ≤ d`. -/
public theorem rowWinSum_zero (M : ℕ → ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    rowWinSum M d i 0 = M i 0 := by
  simp only [rowWinSum, show min d 1 = 1 by omega, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero]

/-- Recurrence for `boxWinSum` when `i = 0` and `1 ≤ d`. -/
public theorem boxWinSum_zero (M : ℕ → ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    boxWinSum M d 0 j = rowWinSum M d 0 j := by
  simp only [boxWinSum, show min d 1 = 1 by omega, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero]

/-- Sliding-window update recurrence for `rowWinSum` (`main.tex:297`). -/
public theorem rowWinSum_succ (M : ℕ → ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d) (i j : ℕ) :
    rowWinSum M d i (j + 1) + (if d ≤ j + 1 then M i (j + 1 - d) else 0) =
      rowWinSum M d i j + M i (j + 1) := by
  simp only [rowWinSum]
  by_cases h : d ≤ j + 1
  · have h1 : min d (j + 2) = d := by omega
    have h2 : min d (j + 1) = d := by omega
    rw [ite_eq_left h, h1, h2]
    have hsplitL : ∑ t ∈ Finset.range d, M i (j + 1 - t) =
        M i (j + 1) + ∑ t ∈ Finset.range (d - 1), M i (j - t) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_comm (M i (j + 1))]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1; omega
    have hsplitR : ∑ t ∈ Finset.range d, M i (j - t) =
        (∑ t ∈ Finset.range (d - 1), M i (j - t)) + M i (j + 1 - d) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, Finset.sum_range_succ]
      congr 2; omega
    rw [hsplitL, hsplitR]; omega
  · have h1 : min d (j + 2) = j + 2 := by omega
    have h2 : min d (j + 1) = j + 1 := by omega
    rw [ite_eq_right h, Nat.add_zero, h1, h2, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1; omega

/-- Sliding-window update recurrence for `boxWinSum` (`main.tex:298`). -/
public theorem boxWinSum_succ (M : ℕ → ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d) (i j : ℕ) :
    boxWinSum M d (i + 1) j + (if d ≤ i + 1 then rowWinSum M d (i + 1 - d) j else 0) =
      boxWinSum M d i j + rowWinSum M d (i + 1) j := by
  simpa only [boxWinSum, rowWinSum] using
    rowWinSum_succ (fun _ r ↦ rowWinSum M d r j) hd 0 i

/-- Upper bound on `rowWinSum` for 0/1 matrices. -/
public theorem rowWinSum_le_of_le_one {M : ℕ → ℕ → ℕ} (hM : ∀ i j, M i j ≤ 1) (d i j : ℕ) :
    rowWinSum M d i j ≤ j + 1 := by
  calc rowWinSum M d i j
      ≤ ∑ _t ∈ Finset.range (min d (j + 1)), 1 := Finset.sum_le_sum fun t _ ↦ hM i (j - t)
    _ = min d (j + 1) := by simp
    _ ≤ j + 1 := Nat.min_le_right _ _

/-- Upper bound on `boxWinSum` for 0/1 matrices. -/
public theorem boxWinSum_le_of_le_one {M : ℕ → ℕ → ℕ} (hM : ∀ i j, M i j ≤ 1) (d i j : ℕ) :
    boxWinSum M d i j ≤ (i + 1) * (j + 1) := by
  calc boxWinSum M d i j
      ≤ ∑ _s ∈ Finset.range (min d (i + 1)), (j + 1) :=
        Finset.sum_le_sum fun s _ ↦ rowWinSum_le_of_le_one hM d (i - s) j
    _ = min d (i + 1) * (j + 1) := by simp
    _ ≤ (i + 1) * (j + 1) := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)

/-- Positivity characterization of `rowWinSum`. -/
public theorem rowWinSum_pos_iff (M : ℕ → ℕ → ℕ) (d i j : ℕ) :
    0 < rowWinSum M d i j ↔ ∃ j', j' ≤ j ∧ j < j' + d ∧ 0 < M i j' := by
  simp only [rowWinSum, Finset.sum_pos_iff, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, hpos⟩
    exact ⟨j - t, Nat.sub_le _ _, by omega, hpos⟩
  · rintro ⟨j', hj'le, hj'd, hpos⟩
    refine ⟨j - j', by omega, ?_⟩
    simpa [show j - (j - j') = j' by omega] using hpos

/-- Positivity characterization of `boxWinSum`: `B[i, j] > 0` iff some `(i', j')` in the
`d × d` box ending at `(i, j)` has `M[i', j'] > 0` (`main.tex:306`). -/
public theorem boxWinSum_pos_iff (M : ℕ → ℕ → ℕ) (d i j : ℕ) :
    0 < boxWinSum M d i j ↔
      ∃ i' j', i' ≤ i ∧ i < i' + d ∧ j' ≤ j ∧ j < j' + d ∧ 0 < M i' j' := by
  simp only [boxWinSum, Finset.sum_pos_iff, Finset.mem_range, rowWinSum_pos_iff]
  constructor
  · rintro ⟨s, hs, j', hj'le, hj'd, hpos⟩
    exact ⟨i - s, j', Nat.sub_le _ _, by omega, hj'le, hj'd, hpos⟩
  · rintro ⟨i', j', hi'le, hi'd, hj'le, hj'd, hpos⟩
    refine ⟨i - i', by omega, j', hj'le, hj'd, ?_⟩
    simpa [show i - (i - i') = i' by omega] using hpos

/-- Existence of a common `gc[1:p-1]`-subsequence of length `p ≥ 1` with matching embeddings
ending at `(i, j)` (`main.tex:279-283`). -/
@[expose] public def HasMatchingCommonGCSubseq (v w : List ℕ) (gc : List GapConstraint)
    (p i j : ℕ) : Prop :=
  ∃ (hp : 0 < p) (ev : Fin p ↪o Fin v.length) (ew : Fin p ↪o Fin w.length),
    subseqOf v ev = subseqOf w ew ∧
    SatisfiesGC gc ev ∧ SatisfiesGC gc ew ∧
    (ev ⟨p - 1, by omega⟩).1 = i ∧ (ew ⟨p - 1, by omega⟩).1 = j

/-- Executable binary DP matrices `M_p` (`main.tex:279-306`) for an `LCSMCInstance`. -/
public def mcMat (I : LCSMCInstance) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, i, j =>
    if hi : i < I.v.length then
      if hj : j < I.w.length then
        if I.v[i] = I.w[j] then 1 else 0
      else 0
    else 0
  | p + 2, i, j =>
    if hi : i < I.v.length then
      if hj : j < I.w.length then
        if hp : p < I.gc.length then
          let c := I.gc[p]
          let d := c.upper - c.lower + 1
          if I.v[i] = I.w[j] ∧ c.lower < i ∧ c.lower < j ∧
              0 < boxWinSum (mcMat I (p + 1)) d (i - c.lower - 1) (j - c.lower - 1) then
            1
          else 0
        else 0
      else 0
    else 0

/-- Every entry of `mcMat I p` is `0` or `1`. -/
public theorem mcMat_le_one (I : LCSMCInstance) (p i j : ℕ) : mcMat I p i j ≤ 1 := by
  cases p with
  | zero => simp [mcMat]
  | succ p' =>
    cases p' with
    | zero =>
      simp only [mcMat]
      split_ifs <;> omega
    | succ p'' =>
      simp only [mcMat]
      split_ifs <;> omega

/-- Value of `mcMat I 1 i j` at in-bounds indices `(i, j)`. -/
public theorem mcMat_one (I : LCSMCInstance) {i j : ℕ}
    (hi : i < I.v.length) (hj : j < I.w.length) :
    mcMat I 1 i j = if I.v[i] = I.w[j] then 1 else 0 := by
  simp [mcMat, hi, hj]

/-- Value of `mcMat I (q + 2) i j` at in-bounds indices `(i, j)` and constraint index `q`. -/
public theorem mcMat_succ_succ (I : LCSMCInstance) {q i j : ℕ}
    (hq : q < I.gc.length) (hi : i < I.v.length) (hj : j < I.w.length) :
    mcMat I (q + 2) i j =
      if I.v[i] = I.w[j] ∧ I.gc[q].lower < i ∧ I.gc[q].lower < j ∧
          0 < boxWinSum (mcMat I (q + 1)) (I.gc[q].upper - I.gc[q].lower + 1)
            (i - I.gc[q].lower - 1) (j - I.gc[q].lower - 1) then
        1
      else 0 := by
  simp [mcMat, hq, hi, hj]

/-- DP correctness (`main.tex:279-288`): for `1 ≤ p ≤ |v|`, `mcMat I p i j = 1` iff there exists
a common `gc[1:p-1]`-subsequence of length `p` with matching embeddings ending at `(i, j)`. -/
public theorem mcMat_eq_one_iff (I : LCSMCInstance) :
    ∀ p, 1 ≤ p → p ≤ I.v.length → ∀ i j,
      mcMat I p i j = 1 ↔ HasMatchingCommonGCSubseq I.v I.w I.gc p i j := by
  intro p hp hpm
  induction p with
  | zero => omega
  | succ p' ih =>
    cases p' with
    | zero =>
      intro i j
      simp only [mcMat, HasMatchingCommonGCSubseq]
      constructor
      · intro h
        by_cases hi : i < I.v.length
        · by_cases hj : j < I.w.length
          · by_cases heq : I.v[i] = I.w[j]
            · refine ⟨Nat.one_pos,
                ⟨⟨fun _ ↦ ⟨i, hi⟩, fun a b _ ↦ Fin.ext (by omega)⟩, fun {a b} ↦ by
                  change (⟨i, hi⟩ : Fin I.v.length) ≤ ⟨i, hi⟩ ↔ a ≤ b
                  exact ⟨fun _ ↦ Fin.le_def.mpr (by omega), fun _ ↦ le_rfl⟩⟩,
                ⟨⟨fun _ ↦ ⟨j, hj⟩, fun a b _ ↦ Fin.ext (by omega)⟩, fun {a b} ↦ by
                  change (⟨j, hj⟩ : Fin I.w.length) ≤ ⟨j, hj⟩ ↔ a ≤ b
                  exact ⟨fun _ ↦ Fin.le_def.mpr (by omega), fun _ ↦ le_rfl⟩⟩,
                ?_, ⟨Nat.zero_le _, fun _ hj' _ ↦ by omega⟩,
                ⟨Nat.zero_le _, fun _ hj' _ ↦ by omega⟩, rfl, rfl⟩
              apply List.ext_getElem
              · simp
              · intro r hr1 _
                have hr0 : r = 0 := by simp at hr1; omega
                subst hr0
                exact heq
            · simp [hi, hj, heq] at h
          · simp [hi, hj] at h
        · simp [hi] at h
      · rintro ⟨-, ev, ew, hsub, -, -, rfl, rfl⟩
        have hi := (ev ⟨0, by omega⟩).2
        have hj := (ew ⟨0, by omega⟩).2
        have heq : I.v[(ev ⟨0, by omega⟩).1] = I.w[(ew ⟨0, by omega⟩).1] := by
          have h0 := congrArg (fun l ↦ l[0]?) hsub
          simpa [length_subseqOf, getElem_subseqOf] using h0
        simp only [hi, hj, heq, ↓reduceDIte, ↓reduceIte]
    | succ q =>
      intro i j
      have hqgc : q < I.gc.length := by have := I.hgc_len; omega
      have hqval := I.hgc_valid (I.gc[q]'hqgc) (List.getElem_mem hqgc)
      have hqle : (I.gc[q]'hqgc).lower ≤ (I.gc[q]'hqgc).upper := hqval.1
      simp only [mcMat]
      constructor
      · intro h
        by_cases hi : i < I.v.length
        · by_cases hj : j < I.w.length
          · simp only [hi, hj, hqgc, ↓reduceDIte] at h
            by_cases cond : I.v[i] = I.w[j] ∧ (I.gc[q]'hqgc).lower < i ∧
                (I.gc[q]'hqgc).lower < j ∧
                0 < boxWinSum (mcMat I (q + 1))
                  ((I.gc[q]'hqgc).upper - (I.gc[q]'hqgc).lower + 1)
                  (i - (I.gc[q]'hqgc).lower - 1) (j - (I.gc[q]'hqgc).lower - 1)
            · obtain ⟨heq, hli, hlj, hbox⟩ := cond
              rw [boxWinSum_pos_iff] at hbox
              obtain ⟨i', j', hi'le, hi'd, hj'le, hj'd, hpos⟩ := hbox
              have hM1 : mcMat I (q + 1) i' j' = 1 := by
                have hle1 := mcMat_le_one I (q + 1) i' j'
                omega
              obtain ⟨_, ev, ew, hsub, hsatv, hsatw, hlastv, hlastw⟩ :=
                (ih (by omega) (by omega) i' j').mp hM1
              have hlastv' : (ev ⟨q, by omega⟩).1 = i' := hlastv
              have hlastw' : (ew ⟨q, by omega⟩).1 = j' := hlastw
              have hvi : ∀ r : Fin (q + 1), ev r < ⟨i, hi⟩ := fun r ↦ by
                have hle := Fin.le_def.mp ((ev.map_rel_iff (a := r) (b := ⟨q, by omega⟩)).mpr
                  (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2)))
                exact Fin.lt_def.mpr (show (ev r).1 < i by omega)
              have hwj : ∀ r : Fin (q + 1), ew r < ⟨j, hj⟩ := fun r ↦ by
                have hle := Fin.le_def.mp ((ew.map_rel_iff (a := r) (b := ⟨q, by omega⟩)).mpr
                  (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2)))
                exact Fin.lt_def.mpr (show (ew r).1 < j by omega)
              let ev' := snocEmbedding ev ⟨i, hi⟩ hvi
              let ew' := snocEmbedding ew ⟨j, hj⟩ hwj
              refine ⟨by omega, ev', ew', ?_, ?_, ?_, ?_, ?_⟩
              · rw [subseqOf_snocEmbedding, subseqOf_snocEmbedding, hsub, heq]
              · refine ⟨by omega, fun r hr hrgc ↦ ?_⟩
                by_cases hrq : r + 1 < q + 1
                · have h1 : ev' ⟨r + 1, hr⟩ = ev ⟨r + 1, hrq⟩ :=
                    snocEmbedding_castSucc ev ⟨i, hi⟩ hvi ⟨r + 1, hrq⟩
                  have h2 : ev' ⟨r, by omega⟩ = ev ⟨r, by omega⟩ :=
                    snocEmbedding_castSucc ev ⟨i, hi⟩ hvi ⟨r, by omega⟩
                  simpa only [gapLen_eq, h1, h2] using hsatv.2 r hrq hrgc
                · have hrEq : r = q := by omega
                  have h1 : ev' ⟨r + 1, hr⟩ = ⟨i, hi⟩ := by
                    have hfin : (⟨r + 1, hr⟩ : Fin (q + 2)) = Fin.last (q + 1) :=
                      Fin.ext (by simp; omega)
                    rw [hfin]; exact snocEmbedding_last ev ⟨i, hi⟩ hvi
                  have h2 : ev' ⟨r, by omega⟩ = ev ⟨q, by omega⟩ := by
                    have hfin : (⟨r, by omega⟩ : Fin (q + 2)) =
                        (⟨q, by omega⟩ : Fin (q + 1)).castSucc := Fin.ext (by simp [hrEq])
                    rw [hfin]; exact snocEmbedding_castSucc ev ⟨i, hi⟩ hvi ⟨q, by omega⟩
                  have hgap_val : gapLen ev' r hr = i - i' - 1 := by
                    simp only [gapLen_eq, h1, h2, hlastv']
                  rw [GapConstraint.contains_iff, hgap_val]
                  simp only [hrEq]
                  omega
              · refine ⟨by omega, fun r hr hrgc ↦ ?_⟩
                by_cases hrq : r + 1 < q + 1
                · have h1 : ew' ⟨r + 1, hr⟩ = ew ⟨r + 1, hrq⟩ :=
                    snocEmbedding_castSucc ew ⟨j, hj⟩ hwj ⟨r + 1, hrq⟩
                  have h2 : ew' ⟨r, by omega⟩ = ew ⟨r, by omega⟩ :=
                    snocEmbedding_castSucc ew ⟨j, hj⟩ hwj ⟨r, by omega⟩
                  simpa only [gapLen_eq, h1, h2] using hsatw.2 r hrq hrgc
                · have hrEq : r = q := by omega
                  have h1 : ew' ⟨r + 1, hr⟩ = ⟨j, hj⟩ := by
                    have hfin : (⟨r + 1, hr⟩ : Fin (q + 2)) = Fin.last (q + 1) :=
                      Fin.ext (by simp; omega)
                    rw [hfin]; exact snocEmbedding_last ew ⟨j, hj⟩ hwj
                  have h2 : ew' ⟨r, by omega⟩ = ew ⟨q, by omega⟩ := by
                    have hfin : (⟨r, by omega⟩ : Fin (q + 2)) =
                        (⟨q, by omega⟩ : Fin (q + 1)).castSucc := Fin.ext (by simp [hrEq])
                    rw [hfin]; exact snocEmbedding_castSucc ew ⟨j, hj⟩ hwj ⟨q, by omega⟩
                  have hgap_val : gapLen ew' r hr = j - j' - 1 := by
                    simp only [gapLen_eq, h1, h2, hlastw']
                  rw [GapConstraint.contains_iff, hgap_val]
                  simp only [hrEq]
                  omega
              · have hfin : (⟨q + 2 - 1, by omega⟩ : Fin (q + 2)) = Fin.last (q + 1) :=
                  Fin.ext (by simp)
                rw [hfin, snocEmbedding_last]
              · have hfin : (⟨q + 2 - 1, by omega⟩ : Fin (q + 2)) = Fin.last (q + 1) :=
                  Fin.ext (by simp)
                rw [hfin, snocEmbedding_last]
            · simp only [cond, ↓reduceIte] at h
              omega
          · simp [hi, hj] at h
        · simp [hi] at h
      · rintro ⟨_, ev, ew, hsub, hsatv, hsatw, hlastv, hlastw⟩
        have hv_eq : (ev ⟨q + 1, by omega⟩).1 = i := hlastv
        have hw_eq : (ew ⟨q + 1, by omega⟩).1 = j := hlastw
        have hi : i < I.v.length := hv_eq ▸ (ev ⟨q + 1, by omega⟩).2
        have hj : j < I.w.length := hw_eq ▸ (ew ⟨q + 1, by omega⟩).2
        have heq : I.v[i] = I.w[j] := by
          have hlast := congrArg (fun l ↦ l[q + 1]?) hsub
          have h1 : q + 1 < (subseqOf I.v ev).length := by simp
          have h2 : q + 1 < (subseqOf I.w ew).length := by simp
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq,
            getElem_subseqOf, getElem_subseqOf] at hlast
          simpa only [hv_eq, hw_eq] using hlast
        have hgapv := hsatv.2 q (by omega) hqgc
        have hgapw := hsatw.2 q (by omega) hqgc
        have hvlt := gapLen_add_eq ev q (by omega)
        have hwlt := gapLen_add_eq ew q (by omega)
        simp only [GapConstraint.contains_iff, gapLen_eq] at hgapv hgapw
        simp only [gapLen_eq] at hvlt hwlt
        have hli : (I.gc[q]'hqgc).lower < i := by omega
        have hlj : (I.gc[q]'hqgc).lower < j := by omega
        have hM1 : mcMat I (q + 1) (ev ⟨q, by omega⟩).1 (ew ⟨q, by omega⟩).1 = 1 := by
          rw [ih (by omega) (by omega)]
          refine ⟨by omega, restrictEmbedding ev (by omega), restrictEmbedding ew (by omega),
            ?_, ?_, ?_, ?_, ?_⟩
          · apply List.ext_getElem
            · simp
            · intro r hr1 hr2
              have hrq : r < q + 1 := by simpa using hr1
              simp only [getElem_subseqOf, restrictEmbedding_apply]
              have hr := congrArg (fun l ↦ l[r]?) hsub
              have h1 : r < (subseqOf I.v ev).length := by simp; omega
              have h2 : r < (subseqOf I.w ew).length := by simp; omega
              rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq,
                getElem_subseqOf, getElem_subseqOf] at hr
              exact hr
          · exact ⟨by omega, fun r hr hrgc ↦ by
              have h := hsatv.2 r (by omega) hrgc
              simpa [gapLen_eq, restrictEmbedding_apply] using h⟩
          · exact ⟨by omega, fun r hr hrgc ↦ by
              have h := hsatw.2 r (by omega) hrgc
              simpa [gapLen_eq, restrictEmbedding_apply] using h⟩
          · simp [restrictEmbedding_apply]
          · simp [restrictEmbedding_apply]
        have hbox : 0 < boxWinSum (mcMat I (q + 1))
            ((I.gc[q]'hqgc).upper - (I.gc[q]'hqgc).lower + 1)
            (i - (I.gc[q]'hqgc).lower - 1) (j - (I.gc[q]'hqgc).lower - 1) := by
          rw [boxWinSum_pos_iff]
          exact ⟨(ev ⟨q, by omega⟩).1, (ew ⟨q, by omega⟩).1, by omega, by omega, by omega,
            by omega, by omega⟩
        simp [hi, hj, hqgc, heq, hli, hlj, hbox]

/-- Existence of a `1` in `mcMat I p` is equivalent to `HasCommonGCSubseqOfLen I.v I.w I.gc p`
for `1 ≤ p ≤ |v|`. -/
public theorem exists_mcMat_eq_one_iff (I : LCSMCInstance) {p : ℕ}
    (hp : 1 ≤ p) (hpm : p ≤ I.v.length) :
    (∃ i < I.v.length, ∃ j < I.w.length, mcMat I p i j = 1) ↔
      HasCommonGCSubseqOfLen I.v I.w I.gc p := by
  constructor
  · rintro ⟨i, -, j, -, hij⟩
    obtain ⟨-, ev, ew, hsub, hsatv, hsatw, -, -⟩ := (mcMat_eq_one_iff I p hp hpm i j).mp hij
    let ev' : Fin (subseqOf I.v ev).length ↪o Fin I.v.length := {
      toFun := fun r ↦ ev ⟨r.1, by simpa using r.2⟩
      inj' := fun a b hab ↦ by
        have h := ev.injective hab
        ext; simpa [Fin.ext_iff] using h
      map_rel_iff' := fun {a b} ↦ by
        change ev ⟨a.1, _⟩ ≤ ev ⟨b.1, _⟩ ↔ a ≤ b
        rw [ev.le_iff_le]; exact Iff.rfl
    }
    let ew' : Fin (subseqOf I.v ev).length ↪o Fin I.w.length := {
      toFun := fun r ↦ ew ⟨r.1, by simpa using r.2⟩
      inj' := fun a b hab ↦ by
        have h := ew.injective hab
        ext; simpa [Fin.ext_iff] using h
      map_rel_iff' := fun {a b} ↦ by
        change ew ⟨a.1, _⟩ ≤ ew ⟨b.1, _⟩ ↔ a ≤ b
        rw [ew.le_iff_le]; exact Iff.rfl
    }
    refine ⟨subseqOf I.v ev, by simp, ⟨ev', ?_, ?_⟩, ⟨ew', ?_, ?_⟩⟩
    · apply List.ext_getElem
      · simp
      · intro r hr1 hr2
        rw [getElem_subseqOf, getElem_subseqOf]
        rfl
    · exact ⟨by simpa using hsatv.1, fun r hr hrgc ↦ hsatv.2 r (by simpa using hr) hrgc⟩
    · apply List.ext_getElem
      · simp
      · intro r hr1 hr2
        rw [getElem_subseqOf]
        have hr := congrArg (fun l ↦ l[r]?) hsub.symm
        have h1 : r < (subseqOf I.w ew).length := by simpa using hr2
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hr2, Option.some.injEq,
          getElem_subseqOf] at hr
        exact hr
    · exact ⟨by simpa using hsatw.1, fun r hr hrgc ↦ hsatw.2 r (by simpa using hr) hrgc⟩
  · rintro ⟨s, rfl, ⟨ev, hev, hsatv⟩, ⟨ew, hew, hsatw⟩⟩
    refine ⟨(ev ⟨s.length - 1, by omega⟩).1, (ev _).2,
      (ew ⟨s.length - 1, by omega⟩).1, (ew _).2, ?_⟩
    rw [mcMat_eq_one_iff I s.length hp hpm]
    exact ⟨by omega, ev, ew, hev.trans hew.symm, hsatv, hsatw, rfl, rfl⟩

/-- Monotonicity: if there is a common `gc`-subsequence of length `q` and `p ≤ q`, there is
one of length `p`. -/
public theorem hasCommonGCSubseqOfLen_mono {v w : List ℕ} {gc : List GapConstraint} {p q : ℕ}
    (hpq : p ≤ q) (hq : HasCommonGCSubseqOfLen v w gc q) :
    HasCommonGCSubseqOfLen v w gc p := by
  obtain ⟨s, rfl, ⟨ev, hev, hsatv⟩, ⟨ew, hew, hsatw⟩⟩ := hq
  let ev' : Fin (subseqOf v (restrictEmbedding ev hpq)).length ↪o Fin v.length := {
    toFun := fun r ↦ ev ⟨r.1, by have := r.2; simp at this; omega⟩
    inj' := fun a b hab ↦ by have h := ev.injective hab; ext; simpa [Fin.ext_iff] using h
    map_rel_iff' := fun {a b} ↦ by
      change ev ⟨a.1, _⟩ ≤ ev ⟨b.1, _⟩ ↔ a ≤ b; rw [ev.le_iff_le]; exact Iff.rfl
  }
  let ew' : Fin (subseqOf v (restrictEmbedding ev hpq)).length ↪o Fin w.length := {
    toFun := fun r ↦ ew ⟨r.1, by have := r.2; simp at this; omega⟩
    inj' := fun a b hab ↦ by have h := ew.injective hab; ext; simpa [Fin.ext_iff] using h
    map_rel_iff' := fun {a b} ↦ by
      change ew ⟨a.1, _⟩ ≤ ew ⟨b.1, _⟩ ↔ a ≤ b; rw [ew.le_iff_le]; exact Iff.rfl
  }
  refine ⟨subseqOf v (restrictEmbedding ev hpq), by simp, ⟨ev', ?_, ?_⟩, ⟨ew', ?_, ?_⟩⟩
  · apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      simp only [getElem_subseqOf, restrictEmbedding_apply]
      rfl
  · exact ⟨by simp; have := hsatv.1; omega, fun r hr hrgc ↦ hsatv.2 r (by simp at hr; omega) hrgc⟩
  · apply List.ext_getElem
    · simp
    · intro r hr1 hr2
      have hrp : r < p := by simpa using hr2
      have hr := congrArg (fun l ↦ l[r]?) (hev.trans hew.symm)
      have h1 : r < (subseqOf v ev).length := by simp; omega
      have h2 : r < (subseqOf w ew).length := by simp; omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq,
        getElem_subseqOf, getElem_subseqOf] at hr
      simp only [getElem_subseqOf, restrictEmbedding_apply]
      exact hr.symm
  · exact ⟨by simp; have := hsatw.1; omega, fun r hr hrgc ↦ hsatw.2 r (by simp at hr; omega) hrgc⟩

end Papers.arxiv_2304_05270
