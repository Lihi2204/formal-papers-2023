module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakikat Singh, "Adaptive Search
   Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance",
   arXiv:2311.07826, https://arxiv.org/abs/2311.07826, DOI:
   https://doi.org/10.13140/RG.2.2.34751.69281. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Algorithms.WordRAM.BinarySearch
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Binary Search: Correctness, `O(log n)` Time Complexity, and `O(1)` Space Complexity

This module formalizes the binary search algorithm and theoretical complexity analysis from
Sections 2, 3, and 4 of Hakikat Singh, *Adaptive Search Optimization: Dynamic Algorithm Selection
and Caching for Enhanced Database Performance* (`arXiv:2311.07826`, `paper.md` lines 29–68,
112–123, 160–181, and 282–289).

## Main definitions

* `Papers.arxiv_2311_07826.IsSorted`: monotonicity predicate on `Array ℤ`.
* `Papers.arxiv_2311_07826.binarySearchLoop`, `binarySearchWithSteps`, `binarySearch`,
  `binarySearchSteps`: step-instrumented binary search (`mid = left + (right - left) / 2`)
  from Sections 2 and 3.
* `Papers.arxiv_2311_07826.wordRAMBinarySearchProgram`: upstream 10-register Word-RAM binary
  search program (`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram`).

## Main results

* `binarySearch_some_spec`, `binarySearch_none_iff`, `binarySearch_isSome_iff`: total correctness
  of binary search on sorted arrays.
* `binarySearchSteps_le`: exact worst-case probe bound `≤ Nat.log 2 arr.size + 1`.
* `binarySearchSteps_isBigO`: asymptotic `T(n) = O(log n)` time complexity (Section 4, Item 2).
* `binarySearch_avgSteps_le`: average-case `≤ Nat.log 2 arr.size + 1` (`O(log n)`) bound over any
  nonempty finite query set.
* `queryModel_binarySearch_correct`, `queryModel_binarySearch_queries_le`,
  `wordRAM_binarySearch_computesInLogTime`, `wordRAM_binarySearch_time_isBigO`: upstream
  `CslibFrontier` query-complexity and 10-register (`O(1)` space) Word-RAM certifications.
-/

public section

namespace Papers.arxiv_2311_07826

open Asymptotics Filter

/-! ### Sorted array predicate -/

/-- An integer array is sorted in non-decreasing order (`paper.md`, Sections 2–3). -/
@[expose] def IsSorted (arr : Array ℤ) : Prop :=
  Monotone (fun i : Fin arr.size ↦ arr[i])

/-- Index-level characterization of `IsSorted`. -/
theorem isSorted_iff (arr : Array ℤ) :
    IsSorted arr ↔ ∀ (i j : ℕ) (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j] :=
  ⟨fun h i j hi hj hij ↦ h (show (⟨i, hi⟩ : Fin arr.size) ≤ ⟨j, hj⟩ from hij),
   fun h i j hij ↦ h i.1 j.1 i.2 j.2 hij⟩

/-- Converting a `List ℕ` sorted via `List.Pairwise (· ≤ ·)` to `Array ℤ` preserves sortedness. -/
theorem isSorted_of_list_pairwise (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    IsSorted (l.map Int.ofNat).toArray := by
  rw [isSorted_iff]
  intro i j hi hj hij
  simp only [List.size_toArray, List.length_map] at hi hj
  simp only [List.getElem_toArray, List.getElem_map]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact Int.ofNat_le.mpr (List.pairwise_iff_getElem.mp hl i j hi hj hlt)

/-! ### Step-instrumented binary search (Sections 2 & 3) -/

/-- Recursive/iterative binary search loop over `[left, right]` inside `arr`, computing
`mid = left + (right - left) / 2` and returning `(resultIndex, probeCount)`.
Matches Section 2 (`paper.md:39-53`) and Section 3 (`paper.md:165-180`). -/
@[expose] def binarySearchLoop (arr : Array ℤ) (target : ℤ) (left right : ℕ)
    (hright : right < arr.size) : Option ℕ × ℕ :=
  if h : left ≤ right then
    let mid := left + (right - left) / 2
    let v := arr[mid]'(by omega)
    if v = target then
      (some mid, 1)
    else if v < target then
      let res := binarySearchLoop arr target (mid + 1) right hright
      (res.1, res.2 + 1)
    else if hm : mid = 0 then
      (none, 1)
    else
      let res := binarySearchLoop arr target left (mid - 1) (by omega)
      (res.1, res.2 + 1)
  else
    (none, 0)
termination_by right + 1 - left
decreasing_by all_goals omega

/-- Step-instrumented binary search on `arr` for `target` (`paper.md:160-181`). -/
@[expose] def binarySearchWithSteps (arr : Array ℤ) (target : ℤ) : Option ℕ × ℕ :=
  if h : arr.size = 0 then
    (none, 0)
  else
    binarySearchLoop arr target 0 (arr.size - 1) (by omega)

/-- Index returned by binary search (`none` corresponds to `-1` in `paper.md:179-180`). -/
@[expose] def binarySearch (arr : Array ℤ) (target : ℤ) : Option ℕ :=
  (binarySearchWithSteps arr target).1

/-- Number of midpoint probes performed by binary search. -/
@[expose] def binarySearchSteps (arr : Array ℤ) (target : ℤ) : ℕ :=
  (binarySearchWithSteps arr target).2

@[simp] theorem binarySearchWithSteps_empty (target : ℤ) :
    binarySearchWithSteps #[] target = (none, 0) := rfl

@[simp] theorem binarySearch_empty (target : ℤ) :
    binarySearch #[] target = none := rfl

@[simp] theorem binarySearchSteps_empty (target : ℤ) :
    binarySearchSteps #[] target = 0 := rfl

/-! ### Total correctness of binary search -/

private theorem binarySearchLoop_some_spec (arr : Array ℤ) (target : ℤ) (left right : ℕ)
    (hright : right < arr.size) {idx : ℕ}
    (hres : (binarySearchLoop arr target left right hright).1 = some idx) :
    left ≤ idx ∧ idx ≤ right ∧ ∃ hi : idx < arr.size, arr[idx] = target := by
  fun_induction binarySearchLoop arr target left right hright with
  | case1 left right hright hlr mid v heq =>
    simp only [Option.some.injEq] at hres
    subst hres
    exact ⟨by omega, by omega, by omega, heq⟩
  | case2 left right hright hlr mid v hne hlt res ih =>
    have h := ih hres
    exact ⟨by omega, h.2.1, h.2.2⟩
  | case3 left right hright hlr mid v hne hlt hm0 =>
    simp at hres
  | case4 left right hright hlr mid v hne hlt hm0 res ih =>
    have h := ih hres
    exact ⟨h.1, by omega, h.2.2⟩
  | case5 left right hright hlr =>
    simp at hres

private theorem binarySearchLoop_none_spec (arr : Array ℤ) (hsort : IsSorted arr) (target : ℤ)
    (left right : ℕ) (hright : right < arr.size)
    (hres : (binarySearchLoop arr target left right hright).1 = none) :
    ∀ (i : ℕ) (hi : i < arr.size), left ≤ i → i ≤ right → arr[i] ≠ target := by
  have hmono := (isSorted_iff arr).mp hsort
  fun_induction binarySearchLoop arr target left right hright with
  | case1 => simp at hres
  | case2 left right hright hlr mid v hne hlt res ih =>
    intro i hi hli hir hEq
    by_cases him : i ≤ mid
    · have hle : arr[i] ≤ v := hmono i mid hi (by omega) him
      omega
    · exact ih hres i hi (by omega) hir hEq
  | case3 left right hright hlr mid v hne hlt hm0 =>
    intro i hi hli hir hEq
    have hle : v ≤ arr[i] := hmono mid i (by omega) hi (by omega)
    omega
  | case4 left right hright hlr mid v hne hlt hm0 res ih =>
    intro i hi hli hir hEq
    by_cases him : mid ≤ i
    · have hle : v ≤ arr[i] := hmono mid i (by omega) hi him
      omega
    · exact ih hres i hi hli (by omega) hEq
  | case5 left right hright hlr =>
    intro i _ hli hir
    omega

/-- Soundness of binary search: whenever `binarySearch arr target = some idx`, `idx` is a valid
index whose entry equals `target`. -/
theorem binarySearch_some_spec (arr : Array ℤ) (target : ℤ) {idx : ℕ}
    (hres : binarySearch arr target = some idx) :
    ∃ hi : idx < arr.size, arr[idx] = target := by
  unfold binarySearch binarySearchWithSteps at hres
  by_cases h0 : arr.size = 0
  · simp [h0] at hres
  · simp only [h0, ↓reduceDIte] at hres
    exact (binarySearchLoop_some_spec arr target 0 (arr.size - 1) (by omega) hres).2.2

/-- Completeness of binary search on sorted arrays: `binarySearch arr target = none` iff `target`
does not occur in `arr`. -/
theorem binarySearch_none_iff (arr : Array ℤ) (hsort : IsSorted arr) (target : ℤ) :
    binarySearch arr target = none ↔ ∀ (i : ℕ) (hi : i < arr.size), arr[i] ≠ target := by
  constructor
  · intro hnone i hi
    unfold binarySearch binarySearchWithSteps at hnone
    by_cases h0 : arr.size = 0
    · omega
    · simp only [h0, ↓reduceDIte] at hnone
      exact binarySearchLoop_none_spec arr hsort target 0 (arr.size - 1) (by omega) hnone
        i hi (Nat.zero_le i) (by omega)
  · intro hall
    cases h : binarySearch arr target with
    | none => rfl
    | some idx =>
      obtain ⟨hi, hEq⟩ := binarySearch_some_spec arr target h
      exact absurd hEq (hall idx hi)

/-- Decision correctness of binary search on sorted arrays: it succeeds iff `target` occurs in
`arr`. -/
theorem binarySearch_isSome_iff (arr : Array ℤ) (hsort : IsSorted arr) (target : ℤ) :
    (binarySearch arr target).isSome ↔ ∃ (i : ℕ) (hi : i < arr.size), arr[i] = target := by
  cases h : binarySearch arr target with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro i hi
    exact (binarySearch_none_iff arr hsort target).mp h i hi
  | some idx =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨idx, binarySearch_some_spec arr target h⟩

/-! ### Worst-case and average-case `O(log n)` time complexity (Section 4, Item 2) -/

private theorem log_half_add_one_le {len sublen : ℕ} (hpos : 0 < sublen) (h2 : 2 * sublen ≤ len) :
    Nat.log 2 sublen + 1 ≤ Nat.log 2 len := by
  rw [← Nat.log_mul_base (by decide) hpos.ne', Nat.mul_comm]
  exact Nat.log_mono_right h2

private theorem binarySearchLoop_steps_le (arr : Array ℤ) (target : ℤ) (left right : ℕ)
    (hright : right < arr.size) :
    (binarySearchLoop arr target left right hright).2 ≤ Nat.log 2 (right + 1 - left) + 1 := by
  fun_induction binarySearchLoop arr target left right hright with
  | case1 => exact Nat.le_add_left 1 _
  | case2 left right hright hlr mid v hne hlt res ih =>
    dsimp only [res]
    by_cases hsub : mid + 1 ≤ right
    · have hlog := log_half_add_one_le (len := right + 1 - left) (sublen := right + 1 - (mid + 1))
        (by omega) (by omega)
      omega
    · have h0 : (binarySearchLoop arr target (mid + 1) right hright).2 = 0 := by
        rw [binarySearchLoop, dite_eq_right hsub]
      omega
  | case3 => exact Nat.le_add_left 1 _
  | case4 left right hright hlr mid v hne hlt hm0 res ih =>
    dsimp only [res]
    by_cases hsub : left ≤ mid - 1
    · have hlog := log_half_add_one_le (len := right + 1 - left) (sublen := mid - 1 + 1 - left)
        (by omega) (by omega)
      omega
    · have h0 : (binarySearchLoop arr target left (mid - 1) (by omega)).2 = 0 := by
        rw [binarySearchLoop, dite_eq_right hsub]
      omega
  | case5 => exact Nat.zero_le _

/-- **Exact worst-case probe bound for binary search**: on any array of size `n`, binary search
performs at most `⌊log₂ n⌋ + 1` midpoint comparisons (Section 4, Item 2, `paper.md:282-284`). -/
theorem binarySearchSteps_le (arr : Array ℤ) (target : ℤ) :
    binarySearchSteps arr target ≤ Nat.log 2 arr.size + 1 := by
  unfold binarySearchSteps binarySearchWithSteps
  split_ifs with h0
  · omega
  · have h := binarySearchLoop_steps_le arr target 0 (arr.size - 1) (by omega)
    have hlen : arr.size - 1 + 1 - 0 = arr.size := by omega
    rw [hlen] at h
    exact h

/-- `Nat.log 2 n` is bounded above by `Real.log n / Real.log 2` for `n ≥ 1`. -/
theorem nat_log_two_le_div_real_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at h1

/-- **Asymptotic `O(log n)` upper bound for `⌊log₂ n⌋ + 1`** (`paper.md:283`). -/
theorem natLogTwo_add_one_isBigO_realLog :
    (fun n : ℕ ↦ ((Nat.log 2 n + 1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / Real.log 2 + 1 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn
  have h1 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    nat_log_two_le_div_real_log hn1
  have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlogn_pos.le]
  push_cast
  have hcomb : (Nat.log 2 n : ℝ) + 1 ≤
      (1 / Real.log 2 + 1 / Real.log 2) * Real.log (n : ℝ) := by
    have hmul : (1 / Real.log 2 + 1 / Real.log 2) * Real.log (n : ℝ) =
        Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2 := by ring
    linarith
  exact hcomb

/-- **Worst-case `T(n) = O(log n)` time complexity of binary search** across any family of arrays
of size `n` and arbitrary target queries (Section 4, Item 2, `paper.md:282-284`). -/
theorem binarySearchSteps_isBigO (arrs : ℕ → Array ℤ) (hsize : ∀ n, (arrs n).size = n)
    (targets : ℕ → ℤ) :
    (fun n : ℕ ↦ (binarySearchSteps (arrs n) (targets n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ natLogTwo_add_one_isBigO_realLog
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle := binarySearchSteps_le (arrs n) (targets n)
  rw [hsize n] at hle
  exact_mod_cast hle

/-- **Average-case `O(log n)` probe bound for binary search**: over any nonempty finite set of
queries `Q`, the average number of probes is at most `⌊log₂ |arr|⌋ + 1` (Section 4, Item 2,
`paper.md:283`). -/
theorem binarySearch_avgSteps_le (arr : Array ℤ) {Q : Finset ℤ} (hQ : Q.Nonempty) :
    (∑ q ∈ Q, (binarySearchSteps arr q : ℝ)) / (Q.card : ℝ) ≤
      ((Nat.log 2 arr.size + 1 : ℕ) : ℝ) := by
  have hcard : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ q ∈ Q, (binarySearchSteps arr q : ℝ)
        ≤ ∑ _q ∈ Q, ((Nat.log 2 arr.size + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          exact_mod_cast binarySearchSteps_le arr q
    _ = ((Nat.log 2 arr.size + 1 : ℕ) : ℝ) * (Q.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Upstream `CslibFrontier` query-model and Word-RAM certifications -/

/-- Threshold-probe predicate `arr[i] < target` used by `Cslib.Algorithms.Lean.lowerBound`. -/
@[expose] def arrayLtPredicate (arr : Array ℤ) (target : ℤ) (i : ℕ) : Bool :=
  if h : i < arr.size then decide (arr[i] < target) else false

/-- In the upstream `Cslib.Query` threshold-probe model
(`CslibFrontier.Algorithms.Lean.Query.BinarySearch`), `lowerBoundQ 0 arr.size` locates `target` in
any sorted array `arr`. -/
theorem queryModel_binarySearch_correct (arr : Array ℤ) (hsort : IsSorted arr) (target : ℤ) :
    let idx := (Cslib.Query.lowerBoundQ 0 arr.size).eval
      (Cslib.Query.ProbeQuery.oracleOf (arrayLtPredicate arr target))
    idx ≤ arr.size ∧
      ((∃ hi : idx < arr.size, arr[idx] = target) ↔
        ∃ (i : ℕ) (hi : i < arr.size), arr[i] = target) := by
  have hmono_arr := (isSorted_iff arr).mp hsort
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size →
      arrayLtPredicate arr target m' = true → arrayLtPredicate arr target m = true := by
    intro m m' _ hmm' hm' ht
    simp only [arrayLtPredicate, hm', ↓reduceDIte, decide_eq_true_eq] at ht
    have hm : m < arr.size := by omega
    simp only [arrayLtPredicate, hm, ↓reduceDIte, decide_eq_true_eq]
    exact lt_of_le_of_lt (hmono_arr m m' hm hm' hmm') ht
  obtain ⟨_, hle, hlt_seg, hge_seg⟩ :=
    Cslib.Algorithms.Lean.lowerBound_spec (arrayLtPredicate arr target) hmono
  simp only [Cslib.Query.eval_lowerBoundQ, Cslib.Query.ProbeQuery.oracleOf_probe]
  have hle' : Cslib.Algorithms.Lean.lowerBound (arrayLtPredicate arr target) 0 arr.size ≤
      arr.size := by simpa using hle
  change Cslib.Algorithms.Lean.lowerBound (arrayLtPredicate arr target) 0 arr.size ≤ arr.size ∧ _
  refine ⟨hle', ⟨fun ⟨hi, heq⟩ ↦ ⟨_, hi, heq⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩⟩
  set idx := Cslib.Algorithms.Lean.lowerBound (arrayLtPredicate arr target) 0 arr.size
  have hi_ge : idx ≤ i := by
    by_contra hlt
    have hlt' : i < idx := by omega
    have ht := hlt_seg i (Nat.zero_le i) hlt'
    simp only [arrayLtPredicate, hi, ↓reduceDIte, decide_eq_true_eq] at ht
    omega
  have hidx_lt : idx < arr.size := lt_of_le_of_lt hi_ge hi
  have hf := hge_seg idx le_rfl hidx_lt
  simp only [arrayLtPredicate, hidx_lt, ↓reduceDIte, decide_eq_false_iff_not, not_lt] at hf
  have hle_i : arr[idx] ≤ arr[i] := hmono_arr idx i hidx_lt hi hi_ge
  refine ⟨hidx_lt, ?_⟩
  change arr[idx] = target
  omega

/-- Upstream `Cslib.Query` probe-count upper bound: `lowerBoundQ 0 arr.size` uses at most
`⌊log₂ |arr|⌋ + 1` probes. -/
theorem queryModel_binarySearch_queries_le (arr : Array ℤ) (target : ℤ) :
    (Cslib.Query.lowerBoundQ 0 arr.size).countQueries
        (Cslib.Query.ProbeQuery.oracleOf (arrayLtPredicate arr target)) ≤
      Nat.log 2 arr.size + 1 := by
  simpa using Cslib.Query.countQueries_lowerBoundQ_le
    (Cslib.Query.ProbeQuery.oracleOf (arrayLtPredicate arr target)) 0 arr.size

/-- Upstream 10-register standard Word-RAM binary search program
(`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram`), certifying constant (`10`-register,
`O(1)`) working space alongside `O(log n)` instruction time (Section 4, `paper.md:282-289`). -/
public abbrev wordRAMBinarySearchProgram : Cslib.WordRAM.Program .standard 10 :=
  Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram

/-- Upstream Word-RAM sorted-array correctness and `13 * (⌊log₂ n⌋ + 1) + 14` instruction-time
certification (`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram_computesListInTime`). -/
theorem wordRAM_binarySearch_computesInLogTime :
    wordRAMBinarySearchProgram.ComputesListInTime
      (fun _ (I : Cslib.Algorithms.WordRAM.BinarySearch.LowerBoundInput) ↦ I.encode)
      (fun I _ ↦ 13 * (Nat.log 2 I.arr.length + 1) + 14)
      (fun I w ↦ Cslib.WordRAM.Fits w (I.arr.length + 3))
      (fun I ↦ [I.result]) :=
  Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram_computesListInTime

/-- Asymptotic `O(log n)` Word-RAM instruction bound for `wordRAMBinarySearchProgram`. -/
theorem wordRAM_binarySearch_time_isBigO :
    (fun n : ℕ ↦ ((13 * (Nat.log 2 n + 1) + 14 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ (13 : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    natLogTwo_add_one_isBigO_realLog.const_mul_left 13
  have h2 : (fun _ : ℕ ↦ (14 : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨14 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (lt_of_lt_of_le hlog2 hlogn).le]
    calc
      (14 : ℝ) = (14 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (14 / Real.log 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogn (by positivity)
  have hsum := h1.add h2
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  push_cast
  ring

/-! ### Section 2 example and joint non-vacuity witness -/

/-- Section 2 Java example (`paper.md:57-60`): searching `{2, 3, 4, 10, 40}` for `10` returns index
`3` within `⌊log₂ 5⌋ + 1 = 3` probes. -/
theorem section2_binarySearch_example :
    IsSorted #[2, 3, 4, 10, 40] ∧
      binarySearch #[2, 3, 4, 10, 40] 10 = some 3 ∧
      binarySearchSteps #[2, 3, 4, 10, 40] 10 ≤ Nat.log 2 5 + 1 := by
  have hrun : binarySearchWithSteps #[2, 3, 4, 10, 40] 10 = (some 3, 2) := by
    unfold binarySearchWithSteps
    simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceEqDiff, ↓reduceDIte, Nat.add_one_sub_one]
    rw [binarySearchLoop]
    simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Nat.reduceDiv, Nat.zero_add,
      List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, Int.reduceEq,
      ↓reduceIte, Int.reduceLT, Nat.reduceAdd]
    rw [binarySearchLoop]
    simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
      List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · exact isSorted_of_list_pairwise [2, 3, 4, 10, 40] (by decide)
  · simp [binarySearch, hrun]
  · have hsteps : binarySearchSteps #[2, 3, 4, 10, 40] 10 = 2 := by
      simp [binarySearchSteps, hrun]
    rw [hsteps]
    exact le_trans (by decide : 2 ≤ 2 + 1) (Nat.add_le_add_right (Nat.le_log_of_pow_le
      (by decide) (by decide : 2 ^ 2 ≤ 5)) 1)

end Papers.arxiv_2311_07826
