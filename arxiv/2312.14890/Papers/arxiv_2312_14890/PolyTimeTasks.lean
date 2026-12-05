module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhou Fan, Wenyue Hua, Lingyao Li, Haoyang
   Ling, Yongfeng Zhang, "NPHardEval: Dynamic Benchmark on Reasoning Ability of Large Language
   Models via Complexity Classes", arXiv:2312.14890, https://arxiv.org/abs/2312.14890. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14890.Defs
public import CslibFrontier.Algorithms.Dijkstra.Defs
public import CslibFrontier.Algorithms.Dijkstra.ListInstance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time (`P`) Benchmark Tasks: `SAS`, `EDP`, and `SPP` (`arXiv:2312.14890`, §3.1.1)

Formalizes the three polynomial-time (`P`) benchmark tasks of Section 3.1.1 (`paper.tex:251-277`)
and Appendix A.1 (`paper.tex:650-676`) under standard Lean axioms:

* **Sorted Array Search (`SAS`, `paper.tex:264-267, 343, 630`)**: polynomial-time multi-tape
  Turing-machine computability of sorting and target-index lookup
  (`computableInPolyTime_sasSearch`), `P` membership of `SASDecision` (`sasDecision_mem_p`), and
  `O(log n)` query complexity of binary search on pre-sorted arrays (`sasBinarySearch_spec`,
  `sasBinarySearch_query_bound`).
* **Edit Distance Problem (`EDP`, `paper.tex:269-273, 650-676`)**: optimality over single-character
  insertions, deletions, and substitutions (`isLeast_edpDistance`, `edpCost_eq_nonIdOpCount`),
  polynomial-time Wagner–Fischer dynamic programming on multi-tape Turing machines
  (`computableInPolyTime_edpDistance`), `P` membership of `EDPDecision` (`edpDecision_mem_p`), and
  verification of the Appendix A.1 worked example (`"cef"` to `"ccb"` requires `2` operations).
* **Shortest Path Problem (`SPP`, `paper.tex:275-277`)**: non-negative cycle-removal optimality,
  polynomial-time Bellman–Ford relaxation (`computableInPolyTime_sppSolveDist`,
  `sppSolveDist_eq_sppDist`), `P` membership of `SPPDecision` (`sppDecision_mem_p`), and exact
  equivalence with upstream `Cslib.Algorithms.Dijkstra.Instance.dist`.
-/

public section

namespace Papers.arxiv_2312_14890

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Task 1: Sorted Array Search (`SAS`, `paper.tex:264-267, 343, 630`) -/

/-- `sasSortedArray x` is sorted in nondecreasing order (`paper.tex:265`). -/
public theorem sasSortedArray_pairwise (x : SASInstance) :
    (sasSortedArray x).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (r := (· ≤ ·)) x.array

/-- `sasSortedArray x` is a permutation of `x.array` (`paper.tex:265`). -/
public theorem sasSortedArray_perm (x : SASInstance) :
    (sasSortedArray x).Perm x.array :=
  List.perm_insertionSort (· ≤ ·) x.array

/-- Sorting the input array of `SASInstance` is computable in polynomial time on a deterministic
multi-tape Turing machine. -/
@[fun_prop]
public theorem computableInPolyTime_sasSortedArray :
    ComputableInPolyTime sasSortedArray encSAS (encList encNat) := by
  refine insertionSortWithInput (r := fun _ a b => a ≤ b)
    (computableInPolyTime_sasArray id') ?_
  exact binary_le' ((snd encSAS encNat).comp (fst (encPair encSAS encNat) encNat))
    (snd (encPair encSAS encNat) encNat)

/-- **Sorted Array Search (`sasSearch`) is computable in polynomial time** on a deterministic
multi-tape Turing machine (`paper.tex:259, 265-267`). -/
@[fun_prop]
public theorem computableInPolyTime_sasSearch :
    ComputableInPolyTime sasSearch encSAS (encOption encNat) := by
  have hSorted := computableInPolyTime_sasSortedArray
  have hIdx : ComputableInPolyTime (fun x : SASInstance => (sasSortedArray x).idxOf x.target)
      encSAS encUnary :=
    idxOfWithInput hSorted (computableInPolyTime_sasTarget id')
  have hLen : ComputableInPolyTime (fun x : SASInstance => (sasSortedArray x).length)
      encSAS encUnary :=
    (length_list encNat).comp hSorted
  have hCond : ComputableInPolyTime
      (fun x : SASInstance =>
        decide ((sasSortedArray x).idxOf x.target < (sasSortedArray x).length))
      encSAS encBool :=
    unary_lt' hIdx hLen
  have hSome : ComputableInPolyTime
      (fun x : SASInstance => some ((sasSortedArray x).idxOf x.target))
      encSAS (encOption encNat) :=
    (optionSome encNat).comp (unary_to_binary.comp hIdx)
  have hIte := ite hCond hSome (const none)
  refine hIte.of_enc_eq fun x => ?_
  by_cases hlt : (sasSortedArray x).idxOf x.target < (sasSortedArray x).length
  · simp [hlt, sasSearch_eq_some_of_lt hlt]
  · simp [hlt, sasSearch_eq_none_of_le (Nat.le_of_not_lt hlt)]

/-- Exactness of `sasSearch` (`paper.tex:267`): returns `some i` with `(sasSortedArray x)[i] = T`
when `T ∈ x.array`, and `none` when `T ∉ x.array`. -/
public theorem sasSearch_spec (x : SASInstance) :
    (∀ i, sasSearch x = some i →
      ∃ hi : i < (sasSortedArray x).length, (sasSortedArray x)[i]'hi = x.target) ∧
    (sasSearch x = none ↔ x.target ∉ x.array) := by
  refine ⟨fun i hSome => ?_, ?_⟩
  · by_cases hlt : (sasSortedArray x).idxOf x.target < (sasSortedArray x).length
    · rw [sasSearch_eq_some_of_lt hlt] at hSome
      injection hSome with hEq
      subst hEq
      exact ⟨hlt, List.getElem_idxOf hlt⟩
    · rw [sasSearch_eq_none_of_le (Nat.le_of_not_lt hlt)] at hSome
      simp at hSome
  · constructor
    · intro hNone hMem
      have hMemSorted : x.target ∈ sasSortedArray x := (sasSortedArray_perm x).mem_iff.mpr hMem
      have hlt : (sasSortedArray x).idxOf x.target < (sasSortedArray x).length :=
        List.idxOf_lt_length_iff.mpr hMemSorted
      rw [sasSearch_eq_some_of_lt hlt] at hNone
      simp at hNone
    · intro hNotMem
      have hNotSorted : x.target ∉ sasSortedArray x :=
        fun h => hNotMem ((sasSortedArray_perm x).mem_iff.mp h)
      exact sasSearch_eq_none_of_le (Nat.le_of_not_lt (mt List.idxOf_lt_length_iff.mp hNotSorted))

/-- **`SAS` Decision belongs to `P` (`paper.tex:259, 264-267`)**. -/
public theorem sasDecision_mem_p : SASDecision ∈ PClass encSAS := by
  rw [mem_P]
  exact ⟨fun x => (sasSearch x).isSome, optionIsSome computableInPolyTime_sasSearch,
    mem_SASDecision_iff_isSome⟩

private theorem pairwise_le_getElem_of_le {arr : List ℕ} (hSort : arr.Pairwise (· ≤ ·))
    {m m' : ℕ} (hle : m ≤ m') (hm' : m' < arr.length) :
    arr[m]'(Nat.lt_of_le_of_lt hle hm') ≤ arr[m']'hm' := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hSort m m' (Nat.lt_of_lt_of_le hlt hm'.le) hm' hlt

/-- **Binary Search Correctness on Sorted Arrays (`paper.tex:265, 343`)**: on any nondecreasingly
sorted array `arr`, `sasBinarySearchIndex arr target` locates `target` whenever `target ∈ arr`. -/
public theorem sasBinarySearch_spec {arr : List ℕ} (hSort : arr.Pairwise (· ≤ ·)) (target : ℕ) :
    arr[sasBinarySearchIndex arr target]? = some target ↔ target ∈ arr := by
  have hMono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.length →
      decide (arr.getD m' 0 < target) = true → decide (arr.getD m 0 < target) = true := by
    intro m m' _ hle hm' hlt'
    have hm : m < arr.length := Nat.lt_of_le_of_lt hle hm'
    rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hm'] at hlt'
    rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hm]
    exact (pairwise_le_getElem_of_le hSort hle hm').trans_lt hlt'
  obtain ⟨_, hUpper, hBelow, hAt⟩ :=
    Cslib.Algorithms.Lean.lowerBound_spec
      (fun i => decide (arr.getD i 0 < target)) hMono
  change _ at hUpper hBelow hAt
  set idx := sasBinarySearchIndex arr target
  constructor
  · intro hGet
    exact List.mem_of_getElem? hGet
  · intro hMem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hMem
    have hIdxLeJ : idx ≤ j := by
      by_contra hGt
      have hjLtIdx : j < idx := Nat.lt_of_not_ge hGt
      have hFalse := hBelow j (Nat.zero_le j) hjLtIdx
      rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hj] at hFalse
      exact Nat.lt_irrefl _ hFalse
    have hIdxLtLen : idx < arr.length := Nat.lt_of_le_of_lt hIdxLeJ hj
    have hGe : arr[j] ≤ arr[idx]'hIdxLtLen := by
      have hNotLt := hAt idx le_rfl hIdxLtLen
      rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq, not_lt,
        List.getD_eq_getElem _ _ hIdxLtLen] at hNotLt
      exact hNotLt
    have hLe : arr[idx]'hIdxLtLen ≤ arr[j] :=
      pairwise_le_getElem_of_le hSort hIdxLeJ hj
    rw [List.getElem?_eq_getElem hIdxLtLen]
    exact congrArg some (le_antisymm hLe hGe)

/-- **`O(log n)` Query Complexity of Binary Search (`paper.tex:265, 630`)**: `lowerBoundQ` computes
`sasBinarySearchIndex arr target` using at most `⌊log₂ |arr|⌋ + 1` comparison queries. -/
public theorem sasBinarySearch_query_bound (arr : List ℕ) (target : ℕ) :
    (Cslib.Query.lowerBoundQ 0 arr.length).eval (sasBinarySearchOracle arr target) =
      sasBinarySearchIndex arr target ∧
    (Cslib.Query.lowerBoundQ 0 arr.length).countQueries (sasBinarySearchOracle arr target) ≤
      Nat.log 2 arr.length + 1 := by
  refine ⟨?_, ?_⟩
  · rw [Cslib.Query.eval_lowerBoundQ]
    rfl
  · simpa using Cslib.Query.countQueries_lowerBoundQ_le
      (sasBinarySearchOracle arr target) 0 arr.length

/-! ### Task 2: Edit Distance Problem (`EDP`, `paper.tex:269-273, 650-676`) -/

/-- `edpDistance A B` is the minimum unit-cost edit script cost over all scripts of insertions,
deletions, and substitutions transforming `A` into `B` (`paper.tex:270`), recalling
`Cslib.Algorithms.Lean.EditDistance.isLeast_editDist`. -/
public theorem isLeast_edpDistance {α : Type*} [DecidableEq α] (A B : List α) :
    IsLeast {c : ℕ | ∃ s : Cslib.Algorithms.Lean.EditDistance.EditScript α,
      s.src = A ∧ s.tgt = B ∧
      s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit = c} (edpDistance A B) :=
  Cslib.Algorithms.Lean.EditDistance.isLeast_editDist
    Cslib.Algorithms.Lean.EditDistance.Costs.unit A B

/-- Under `Costs.unit`, the cost of an `EditScript` equals the exact number of non-identity
single-character insertions, deletions, and character-changing substitutions (`paper.tex:270`). -/
public theorem edpScriptCost_eq_nonIdOpCount {α : Type*} [DecidableEq α]
    (s : Cslib.Algorithms.Lean.EditDistance.EditScript α) :
    s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit =
      s.countP fun o => match o with
        | .del _ => true
        | .ins _ => true
        | .sub a b => decide (a ≠ b) := by
  induction s with
  | nil => simp
  | cons o rest ih =>
    rw [Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons, List.countP_cons, ih]
    cases o with
    | del a =>
      simp [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
        Cslib.Algorithms.Lean.EditDistance.Costs.unit, Nat.add_comm]
    | ins b =>
      simp [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
        Cslib.Algorithms.Lean.EditDistance.Costs.unit, Nat.add_comm]
    | sub a b =>
      by_cases hab : a = b <;>
        simp [Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
          Cslib.Algorithms.Lean.EditDistance.Costs.unit, hab, Nat.add_comm]

/-- Verification of the worked `EDP` prompt in Appendix A.1 (`paper.tex:653-675`): transforming
`"cef"` into `"ccb"` requires `2` edit operations. -/
public theorem appendix_a1_edp_cef_ccb :
    edpDistance ['c', 'e', 'f'] ['c', 'c', 'b'] = 2 := by
  decide

private def wfUnit : Cslib.Algorithms.Lean.EditDistance.GridDP ℕ ℕ :=
  Cslib.Algorithms.Lean.EditDistance.wagnerFischer Cslib.Algorithms.Lean.EditDistance.Costs.unit

private theorem wfNilRow_eq_reverse_range (y : List ℕ) :
    wfUnit.nilRow y = (List.range (y.length + 1)).reverse := by
  induction y with
  | nil => rfl
  | cons b ys ih =>
    have hHead : (List.range (ys.length + 1)).reverse.headD 0 = ys.length := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.headD_cons]
    have hNil : wfUnit.nilNil = 0 := rfl
    rw [Cslib.Algorithms.Lean.EditDistance.GridDP.nilRow, ih, hNil, hHead, List.length_cons,
      List.range_succ (n := ys.length + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    simp [wfUnit, Cslib.Algorithms.Lean.EditDistance.wagnerFischer,
      Cslib.Algorithms.Lean.EditDistance.Costs.unit, Nat.add_comm]

private def wfInnerStep (a : ℕ) (acc : List ℕ) (item : ℕ × (ℕ × ℕ)) : List ℕ :=
  let b := item.1
  let diag := item.2.1
  let up := item.2.2
  let left := acc.headD 0
  min ((if decide (a = b) then 0 else 1) + diag) (min (1 + up) (1 + left)) :: acc

private def wfStepRowFold (a : ℕ) (y r : List ℕ) : List ℕ :=
  (y.reverse.zip (r.reverse.zip r.reverse.tail)).foldl (wfInnerStep a) [1 + r.reverse.headD 0]

private theorem zip_append_singleton_of_length {α β : Type*} {xs : List α} {ys : List β}
    (x : α) (y : β) (hlen : xs.length = ys.length) :
    (xs ++ [x]).zip (ys ++ [y]) = xs.zip ys ++ [(x, y)] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, List.zip_cons_cons, ih hlen]

private theorem zip_cons_snoc (r₀ u : ℕ) :
    ∀ (zs : List ℕ) (z : ℕ),
      ((z :: zs) ++ [r₀, u]).zip (zs ++ [r₀, u]) =
        ((z :: zs) ++ [r₀]).zip (zs ++ [r₀]) ++ [(r₀, u)]
  | [], _ => rfl
  | z₁ :: zs, z => by
    have ih := zip_cons_snoc r₀ u zs z₁
    simp only [List.cons_append, List.zip_cons_cons] at ih ⊢
    rw [ih]

private theorem reverse_zip_reverse_tail_cons (u : ℕ) (rs : List ℕ) (hrs : rs ≠ []) :
    (u :: rs).reverse.zip (u :: rs).reverse.tail =
      rs.reverse.zip rs.reverse.tail ++ [(rs.headD 0, u)] := by
  obtain ⟨r₀, rsTail, rfl⟩ := List.exists_cons_of_ne_nil hrs
  simp only [List.reverse_cons, List.headD_cons]
  cases h : rsTail.reverse with
  | nil => rfl
  | cons z zs =>
    simpa [List.cons_append] using zip_cons_snoc r₀ u zs z

private theorem wfStepRowFold_eq_stepRow (a : ℕ) :
    ∀ (y r : List ℕ), r.length = y.length + 1 →
      wfStepRowFold a y r = wfUnit.stepRow a y r
  | [], [d], _ => by
    simp [wfStepRowFold, Cslib.Algorithms.Lean.EditDistance.GridDP.stepRow, wfUnit,
      Cslib.Algorithms.Lean.EditDistance.wagnerFischer,
      Cslib.Algorithms.Lean.EditDistance.Costs.unit]
  | [], [], h => by simp at h
  | [], _ :: _ :: _, h => by simp at h
  | b :: ys, [], h => by simp at h
  | b :: ys, u :: rs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hrsNe : rs ≠ [] := by
      intro hNil
      simp [hNil] at h
    have hHeadInit : (u :: rs).reverse.headD 0 = rs.reverse.headD 0 := by
      obtain ⟨r₀, rsTail, rfl⟩ := List.exists_cons_of_ne_nil hrsNe
      simp only [List.reverse_cons]
      cases rsTail.reverse <;> simp
    unfold wfStepRowFold
    rw [List.reverse_cons (a := b), reverse_zip_reverse_tail_cons u rs hrsNe, hHeadInit]
    have hZipLen : ys.reverse.length = (rs.reverse.zip rs.reverse.tail).length := by
      simp [h]
    rw [zip_append_singleton_of_length b (rs.headD 0, u) hZipLen, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have ih := wfStepRowFold_eq_stepRow a ys rs h
    unfold wfStepRowFold at ih
    rw [ih]
    simp [wfInnerStep, Cslib.Algorithms.Lean.EditDistance.GridDP.stepRow, wfUnit,
      Cslib.Algorithms.Lean.EditDistance.wagnerFischer,
      Cslib.Algorithms.Lean.EditDistance.Costs.unit]

private theorem length_wfRow (y : List ℕ) : ∀ x : List ℕ, (wfUnit.row y x).length = y.length + 1
  | [] => by simp [Cslib.Algorithms.Lean.EditDistance.GridDP.row, wfNilRow_eq_reverse_range]
  | a :: xs => by
    rw [Cslib.Algorithms.Lean.EditDistance.GridDP.row, ← wfStepRowFold_eq_stepRow a y _
      (length_wfRow y xs)]
    unfold wfStepRowFold
    have hFoldLen : ∀ (ps : List (ℕ × (ℕ × ℕ))) (acc : List ℕ),
        (ps.foldl (wfInnerStep a) acc).length = ps.length + acc.length := by
      intro ps
      induction ps with
      | nil => simp
      | cons item ps ihp =>
        intro acc
        simp [List.foldl_cons, ihp, wfInnerStep, Nat.add_assoc, Nat.add_comm 1]
    rw [hFoldLen]
    simp [length_wfRow y xs]

private theorem wfRow_eq_tails_map (x : List ℕ) :
    ∀ y : List ℕ, wfUnit.row y x = y.tails.map (edpDistance x)
  | [] => by
    induction x with
    | nil => rfl
    | cons a xs ih =>
      simp only [Cslib.Algorithms.Lean.EditDistance.GridDP.row,
        Cslib.Algorithms.Lean.EditDistance.GridDP.stepRow, List.tails, List.map_cons, List.map_nil]
      rw [ih]
      rfl
  | b :: ys => by
    have hHead : (wfUnit.row (b :: ys) x).headD 0 = edpDistance x (b :: ys) := rfl
    have hTail : (wfUnit.row (b :: ys) x).tail = wfUnit.row ys x :=
      wfUnit.tail_row b ys x
    have hLenPos : 0 < (wfUnit.row (b :: ys) x).length := by
      rw [length_wfRow]; omega
    obtain ⟨hd, tl, hCons⟩ := List.exists_cons_of_length_pos hLenPos
    rw [hCons] at hHead hTail ⊢
    simp only [List.headD_cons, List.tail_cons] at hHead hTail
    rw [hHead, hTail, wfRow_eq_tails_map x ys]
    rfl

private theorem mem_wfRow_le (x : List ℕ) :
    ∀ (y : List ℕ) {v : ℕ}, v ∈ wfUnit.row y x → v ≤ x.length + y.length
  | [], v, hv => by
    rw [wfRow_eq_tails_map] at hv
    simp only [List.tails, List.map_cons, List.map_nil, List.mem_singleton] at hv
    subst hv
    simpa [edpDistance] using Cslib.Algorithms.Lean.EditDistance.editDist_unit_le_add x []
  | b :: ys, v, hv => by
    rw [wfRow_eq_tails_map] at hv
    simp only [List.tails, List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hvTail
    · exact Cslib.Algorithms.Lean.EditDistance.editDist_unit_le_add x (b :: ys)
    · rw [← wfRow_eq_tails_map] at hvTail
      exact (mem_wfRow_le x ys hvTail).trans (by simp)

private theorem length_encList_encUnary_le {cols : List ℕ} {B : ℕ} (hB : ∀ c ∈ cols, c ≤ B) :
    (encList encUnary cols).length ≤ cols.length * (2 * B + 1) := by
  induction cols with
  | nil => simp
  | cons c cs ih =>
    have hc : c ≤ B := hB c List.mem_cons_self
    have hcs : (encList encUnary cs).length ≤ cs.length * (2 * B + 1) :=
      ih fun x hx => hB x (List.mem_cons_of_mem c hx)
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.length_cons]
    have hMul : (cs.length + 1) * (2 * B + 1) = cs.length * (2 * B + 1) + (2 * B + 1) := by ring
    rw [hMul]
    omega

private theorem computableInPolyTime_wfStepRowFold :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => wfStepRowFold p.2 p.1.1 p.1.2)
      (encPair (encPair (encList encNat) (encList encUnary)) encNat) (encList encUnary) := by
  let encOuter := encPair (encPair (encList encNat) (encList encUnary)) encNat
  let encItem := encPair encNat (encPair encUnary encUnary)
  have hY : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      encOuter (encList encNat) := (fst _ _).comp (fst _ _)
  have hR : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2)
      encOuter (encList encUnary) := (snd _ _).comp (fst _ _)
  have hA : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2)
      encOuter encNat := snd _ _
  have hRRev : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2.reverse)
      encOuter (encList encUnary) := (listReverse encUnary).comp hR
  have hPairs : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ =>
        p.1.1.reverse.zip (p.1.2.reverse.zip p.1.2.reverse.tail))
      encOuter (encList encItem) :=
    (zip encNat (encPair encUnary encUnary)).comp
      (((listReverse encNat).comp hY).prod
        ((zip encUnary encUnary).comp (hRRev.prod ((listTail encUnary).comp hRRev))))
  have hInit : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ => [1 + p.1.2.reverse.headD 0])
      encOuter (encList encUnary) :=
    cons' (unary_add.comp ((const 1).prod ((headD 0).comp hRRev))) (const [])
  have hInnerStep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => wfInnerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encUnary)) encItem) (encList encUnary) := by
    have hQA : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.1.1)
        (encPair (encPair encNat (encList encUnary)) encItem) encNat := (fst _ _).comp (fst _ _)
    have hQAcc : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.1.2)
        (encPair (encPair encNat (encList encUnary)) encItem) (encList encUnary) :=
      (snd _ _).comp (fst _ _)
    have hQB : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.2.1)
        (encPair (encPair encNat (encList encUnary)) encItem) encNat := (fst _ _).comp (snd _ _)
    have hQDiag : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.2.2.1)
        (encPair (encPair encNat (encList encUnary)) encItem) encUnary :=
      (fst _ _).comp ((snd _ _).comp (snd _ _))
    have hQUp : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.2.2.2)
        (encPair (encPair encNat (encList encUnary)) encItem) encUnary :=
      (snd _ _).comp ((snd _ _).comp (snd _ _))
    have hQLeft : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => q.1.2.headD 0)
        (encPair (encPair encNat (encList encUnary)) encItem) encUnary := (headD 0).comp hQAcc
    have hSubCost : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => if decide (q.1.1 = q.2.1) then 0 else 1)
        (encPair (encPair encNat (encList encUnary)) encItem) encUnary :=
      ite (hQA.decide_eq' hQB) (const 0) (const 1)
    have hCand1 := unary_add.comp (hSubCost.prod hQDiag)
    have hCand2 := unary_add.comp ((const 1).prod hQUp)
    have hCand3 := unary_add.comp ((const 1).prod hQLeft)
    have hNew := unary_min.comp (hCand1.prod (unary_min.comp (hCand2.prod hCand3)))
    exact cons' hNew hQAcc
  refine foldlWith hA hPairs hInit hInnerStep
    (B := fun p => 8 * ((encOuter p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl)
    (fun p i _ => ?_)
  set L := (encOuter p).length
  have hYLen : p.1.1.length ≤ L := by
    have h1 := length_le_length_encList encNat p.1.1
    have h2 : (encList encNat p.1.1).length ≤ L := by
      simp only [L, encOuter, length_encPair]
      omega
    exact h1.trans h2
  have hRLen : (encList encUnary p.1.2).length ≤ L := by
    simp only [L, encOuter, length_encPair]
    omega
  have hElemR : ∀ m ∈ p.1.2, m ≤ L := fun m hm => by
    have h1 := length_le_encList_of_mem encUnary hm
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1.trans hRLen
  have hInitHead : p.1.2.reverse.headD 0 ≤ L := by
    cases h : p.1.2.reverse with
    | nil => exact Nat.zero_le L
    | cons m _ =>
      have hm : m ∈ p.1.2 := List.mem_reverse.mp (h ▸ List.mem_cons_self)
      exact hElemR m hm
  let ps := (p.1.1.reverse.zip (p.1.2.reverse.zip p.1.2.reverse.tail)).take i
  have hpsLen : ps.length ≤ L := by
    have h1 : ps.length ≤ p.1.1.reverse.length := by
      simp only [ps, List.length_take, List.length_zip]
      omega
    rw [List.length_reverse] at h1
    exact h1.trans hYLen
  have hInv : ∀ (qs : List (ℕ × (ℕ × ℕ))) (acc : List ℕ) (B₀ : ℕ),
      (∀ c ∈ acc, c ≤ B₀) →
      (qs.foldl (wfInnerStep p.2) acc).length = qs.length + acc.length ∧
        ∀ c ∈ qs.foldl (wfInnerStep p.2) acc, c ≤ B₀ + qs.length := by
    intro qs
    induction qs with
    | nil =>
      intro acc B₀ hAcc
      exact ⟨by simp, fun c hc => (hAcc c hc).trans (by omega)⟩
    | cons item qs ih =>
      intro acc B₀ hAcc
      have hHeadLe : acc.headD 0 ≤ B₀ := by
        cases acc with
        | nil => exact Nat.zero_le B₀
        | cons a₀ _ => exact hAcc a₀ List.mem_cons_self
      have hStepBound : ∀ c ∈ wfInnerStep p.2 acc item, c ≤ B₀ + 1 := by
        intro c hc
        simp only [wfInnerStep, List.mem_cons] at hc
        rcases hc with rfl | hc
        · have : min ((if decide (p.2 = item.1) then 0 else 1) + item.2.1)
              (min (1 + item.2.2) (1 + acc.headD 0)) ≤ 1 + acc.headD 0 :=
            (min_le_right _ _).trans (min_le_right _ _)
          omega
        · exact (hAcc c hc).trans (by omega)
      obtain ⟨hL1, hB1⟩ := ih (wfInnerStep p.2 acc item) (B₀ + 1) hStepBound
      refine ⟨?_, fun c hc => (hB1 c hc).trans (by simp only [List.length_cons]; omega)⟩
      rw [List.foldl_cons, hL1]
      simp only [wfInnerStep, List.length_cons]
      omega
  obtain ⟨hOutLen, hOutBnd⟩ := hInv ps [1 + p.1.2.reverse.headD 0] (L + 1) fun c hc => by
    simp only [List.mem_singleton] at hc
    subst hc
    omega
  have hEncOut := length_encList_encUnary_le (cols := ps.foldl (wfInnerStep p.2)
    [1 + p.1.2.reverse.headD 0]) (B := L + 1 + ps.length) fun c hc => hOutBnd c hc
  rw [hOutLen] at hEncOut
  simp only [List.length_singleton] at hEncOut
  have hStep : (ps.length + 1) * (2 * (L + 1 + ps.length) + 1) ≤
      (L + 1) * (8 * (L + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hFinal : (L + 1) * (8 * (L + 1)) = 8 * (L + 1) ^ 2 := by ring
  exact hEncOut.trans (hFinal ▸ hStep)

private def wfRowFold (x y : List ℕ) : List ℕ :=
  x.reverse.foldl (fun r a => wfStepRowFold a y r) (List.range (y.length + 1)).reverse

private theorem wfRowFold_headD_eq_edpDistance (x y : List ℕ) :
    (wfUnit.row y x).headD 0 = edpDistance x y := by
  rw [wfRow_eq_tails_map]
  cases y <;> rfl

private theorem computableInPolyTime_wfRowFold_and_eq :
    ComputableInPolyTime (fun p : EDPInstance => wfRowFold p.stringA p.stringB)
      encEDP (encList encUnary) ∧
    ∀ p : EDPInstance, wfRowFold p.stringA p.stringB = wfUnit.row p.stringB p.stringA := by
  have hB : ComputableInPolyTime EDPInstance.stringB encEDP (encList encNat) :=
    computableInPolyTime_edpStringB id'
  have hARev : ComputableInPolyTime (fun p : EDPInstance => p.stringA.reverse)
      encEDP (encList encNat) :=
    (listReverse encNat).comp (computableInPolyTime_edpStringA id')
  have hInit : ComputableInPolyTime
      (fun p : EDPInstance => (List.range (p.stringB.length + 1)).reverse)
      encEDP (encList encUnary) :=
    (listReverse encUnary).comp
      (range.comp (unary_add.comp (((length_list encNat).comp hB).prod (const 1))))
  have hSpec := foldlWith_spec (step := fun y r a => wfStepRowFold a y r)
    hB hARev hInit computableInPolyTime_wfStepRowFold
    (fun p consumed state => state = wfUnit.row p.stringB consumed.reverse)
    (fun p => by simp [Cslib.Algorithms.Lean.EditDistance.GridDP.row, wfNilRow_eq_reverse_range])
    (fun p consumed state value _ hState => by
      rw [hState, List.reverse_append, List.reverse_singleton, List.singleton_append,
        Cslib.Algorithms.Lean.EditDistance.GridDP.row]
      exact wfStepRowFold_eq_stepRow value p.stringB _ (length_wfRow p.stringB consumed.reverse))
    (size := fun p => 8 * ((encEDP p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl)
    (fun p consumed state hPref hState => by
      subst hState
      set L := (encEDP p).length
      have hALen : p.stringA.length ≤ L := length_stringA_le_encEDP p
      have hBLen : p.stringB.length ≤ L := length_stringB_le_encEDP p
      have hConsLen : consumed.reverse.length ≤ L := by
        rw [List.length_reverse]
        have h1 := hPref.length_le
        rw [List.length_reverse] at h1
        exact h1.trans hALen
      have hEnc := length_encList_encUnary_le (cols := wfUnit.row p.stringB consumed.reverse)
        (B := 2 * L) fun v hv => (mem_wfRow_le consumed.reverse p.stringB hv).trans (by omega)
      rw [length_wfRow] at hEnc
      have hStep : (p.stringB.length + 1) * (2 * (2 * L) + 1) ≤ (L + 1) * (8 * (L + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hFinal : (L + 1) * (8 * (L + 1)) = 8 * (L + 1) ^ 2 := by ring
      exact hEnc.trans (hFinal ▸ hStep))
  refine ⟨hSpec.1, fun p => ?_⟩
  simpa [wfRowFold] using hSpec.2 p

/-- **Wagner–Fischer Edit Distance (`edpDistance`) is computable in polynomial time** on a
deterministic multi-tape Turing machine (`paper.tex:259, 269-273`). -/
@[fun_prop]
public theorem computableInPolyTime_edpDistance :
    ComputableInPolyTime (fun x : EDPInstance => edpDistance x.stringA x.stringB)
      encEDP encNat := by
  obtain ⟨hFold, hEq⟩ := computableInPolyTime_wfRowFold_and_eq
  have hUnary : ComputableInPolyTime
      (fun x : EDPInstance => (wfRowFold x.stringA x.stringB).headD 0) encEDP encUnary :=
    (headD 0).comp hFold
  refine (unary_to_binary.comp hUnary).of_enc_eq fun x => ?_
  simp only [Function.comp_apply, hEq x, wfRowFold_headD_eq_edpDistance]

/-- **`EDP` Decision belongs to `P` (`paper.tex:259, 269-273`)**. -/
public theorem edpDecision_mem_p : EDPDecision ∈ PClass encEDPDecision := by
  rw [mem_P]
  refine ⟨fun x => decide (edpDistance x.edp.stringA x.edp.stringB ≤ x.bound), ?_, fun x => ?_⟩
  · exact binary_le'
      (computableInPolyTime_edpDistance.comp (computableInPolyTime_edpDecisionEdp id'))
      (computableInPolyTime_edpDecisionBound id')
  · simp [mem_EDPDecision]

/-! ### Task 3: Shortest Path Problem (`SPP`, `paper.tex:275-277`) -/

private theorem IsSPPWalk.fst_mem {G : SPPInstance} {u v : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G u v es) : u ∈ G.vertices := by
  cases hw with
  | nil hu => exact hu
  | cons _ hu _ _ _ => exact hu

private theorem IsSPPWalk.snd_mem {G : SPPInstance} {u v : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G u v es) : v ∈ G.vertices := by
  induction hw with
  | nil hu => exact hu
  | cons _ _ _ _ _ ih => exact ih

private theorem IsSPPWalk.snoc {G : SPPInstance} {s u v : ℕ} {es : List WeightedEdge}
    {e : WeightedEdge} (hw : IsSPPWalk G s u es) (he : e ∈ G.edges) (hsrc : e.src = u)
    (hdst : e.dst = v) (hv : v ∈ G.vertices) :
    IsSPPWalk G s v (es ++ [e]) := by
  induction hw with
  | nil hs =>
    exact .cons he hs hsrc hdst (.nil hv)
  | cons he₀ hs₀ hsrc₀ hdst₀ hrest ih =>
    exact .cons he₀ hs₀ hsrc₀ hdst₀ (ih hsrc)

private theorem IsSPPWalk.unsnoc {G : SPPInstance} {s v : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G s v es) (hne : es ≠ []) :
    ∃ (initEs : List WeightedEdge) (lastE : WeightedEdge),
      es = initEs ++ [lastE] ∧
      IsSPPWalk G s lastE.src initEs ∧
      lastE ∈ G.edges ∧ lastE.src ∈ G.vertices ∧ lastE.dst = v ∧ v ∈ G.vertices := by
  induction hw with
  | nil _ => exact (hne rfl).elim
  | @cons u w v e rest he hu hsrc hdst hrest ih =>
    cases rest with
    | nil =>
      cases hrest with
      | nil hv =>
        refine ⟨[], e, rfl, ?_, he, ?_, hdst, hv⟩
        · rw [hsrc]; exact .nil hu
        · rw [hsrc]; exact hu
    | cons e₂ rs =>
      obtain ⟨initRest, lastE, hEq, hInitWalk, hLastMem, hLastSrc, hLastDst, hv⟩ :=
        ih (List.cons_ne_nil e₂ rs)
      exact ⟨e :: initRest, lastE, by simp [hEq],
        .cons he hu hsrc hdst hInitWalk, hLastMem, hLastSrc, hLastDst, hv⟩

private def walkVerts (u : ℕ) (es : List WeightedEdge) : List ℕ :=
  u :: es.map WeightedEdge.dst

private theorem walkVerts_cons (u : ℕ) (e : WeightedEdge) (es : List WeightedEdge) :
    walkVerts u (e :: es) = u :: walkVerts e.dst es := rfl

private theorem mem_walkVerts_mem_vertices {G : SPPInstance} {u v : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G u v es) :
    ∀ z ∈ walkVerts u es, z ∈ G.vertices := by
  induction hw with
  | nil hu =>
    intro z hz
    simp only [walkVerts, List.map_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | cons _ hu _ hdst _ ih =>
    intro z hz
    rw [walkVerts_cons, hdst, List.mem_cons] at hz
    rcases hz with rfl | hzRest
    · exact hu
    · exact ih z hzRest

private theorem suffix_of_mem_walkVerts {G : SPPInstance} {a b : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G a b es) {c : ℕ} (hc : c ∈ walkVerts a es) :
    ∃ es', IsSPPWalk G c b es' ∧ es'.length ≤ es.length ∧
      sppEdgeListWeight es' ≤ sppEdgeListWeight es := by
  induction hw with
  | nil ha =>
    simp only [walkVerts, List.map_nil, List.mem_singleton] at hc
    subst hc
    exact ⟨[], .nil ha, le_rfl, le_rfl⟩
  | cons he ha hsrc hdst hrest ih =>
    rw [walkVerts_cons, hdst, List.mem_cons] at hc
    rcases hc with rfl | hcRest
    · exact ⟨_, .cons he ha hsrc hdst hrest, le_rfl, le_rfl⟩
    · obtain ⟨es', hes', hlen, hwgt⟩ := ih hcRest
      refine ⟨es', hes', by simp; omega, ?_⟩
      rw [sppEdgeListWeight_cons]
      omega

private theorem shorten_of_not_nodup {G : SPPInstance} {u v : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G u v es) (hnd : ¬ (walkVerts u es).Nodup) :
    ∃ es', IsSPPWalk G u v es' ∧ es'.length < es.length ∧
      sppEdgeListWeight es' ≤ sppEdgeListWeight es := by
  induction hw with
  | nil _ => exact (hnd (by simp [walkVerts])).elim
  | @cons a w b e rest he ha hsrc hdst hrest ih =>
    rw [walkVerts_cons, hdst, List.nodup_cons, not_and_or] at hnd
    rcases hnd with haMem | hNotNd
    · obtain ⟨es', hes', hlen, hwgt⟩ := suffix_of_mem_walkVerts hrest (Classical.not_not.mp haMem)
      refine ⟨es', hes', by simp; omega, ?_⟩
      rw [sppEdgeListWeight_cons]
      omega
    · obtain ⟨rest', hrest', hlen, hwgt⟩ := ih hNotNd
      refine ⟨e :: rest', .cons he ha hsrc hdst hrest', by simp; omega, ?_⟩
      rw [sppEdgeListWeight_cons, sppEdgeListWeight_cons]
      omega

/-- **Non-Negative Cycle Removal for `SPP` (`paper.tex:275-277`)**: every valid directed walk from
`u` to `v` in `G` can be shortened to a walk of at most `G.vertices.length` edges without
increasing its total weight. -/
public theorem exists_short_sppWalk {G : SPPInstance} {u v : ℕ} {es : List WeightedEdge}
    (hw : IsSPPWalk G u v es) :
    ∃ es', IsSPPWalk G u v es' ∧ es'.length ≤ G.vertices.length ∧
      sppEdgeListWeight es' ≤ sppEdgeListWeight es := by
  suffices hMain : ∀ n (es : List WeightedEdge), es.length = n → IsSPPWalk G u v es →
      ∃ es', IsSPPWalk G u v es' ∧ es'.length ≤ G.vertices.length ∧
        sppEdgeListWeight es' ≤ sppEdgeListWeight es from
    hMain es.length es rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro es hlen hwEs
    by_cases hle : es.length ≤ G.vertices.length
    · exact ⟨es, hwEs, hle, le_rfl⟩
    · have hNotNd : ¬ (walkVerts u es).Nodup := by
        intro hNd
        have hSub : (walkVerts u es).toFinset ⊆ G.vertices.toFinset := fun z hz =>
          List.mem_toFinset.mpr (mem_walkVerts_mem_vertices hwEs z (List.mem_toFinset.mp hz))
        have hCard1 : (walkVerts u es).toFinset.card = es.length + 1 := by
          rw [List.toFinset_card_of_nodup hNd, walkVerts, List.length_cons, List.length_map]
        have hCard2 : (walkVerts u es).toFinset.card ≤ G.vertices.length :=
          (Finset.card_le_card hSub).trans (List.toFinset_card_le G.vertices)
        omega
      obtain ⟨es₁, hw₁, hlt₁, hwgt₁⟩ := shorten_of_not_nodup hwEs hNotNd
      obtain ⟨es₂, hw₂, hle₂, hwgt₂⟩ := ih es₁.length (hlen ▸ hlt₁) es₁ rfl hw₁
      exact ⟨es₂, hw₂, hle₂, hwgt₂.trans hwgt₁⟩

/-- Embed `Option ℕ` (`some d` for finite distance `d`, `none` for unreachable) into `ℕ∞`. -/
@[expose]
public def sppOptionToENat : Option ℕ → ℕ∞
  | none => ⊤
  | some d => (d : ℕ∞)

/-- Minimum of two `Option ℕ` distances (`none` represents `⊤`). -/
@[expose]
public def optMin (a b : Option ℕ) : Option ℕ :=
  a.elim b fun x => some (b.elim x fun y => if decide (x ≤ y) then x else y)

private theorem optMin_eq_or (a b : Option ℕ) : optMin a b = a ∨ optMin a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some x =>
    cases b with
    | none => exact Or.inl rfl
    | some y =>
      by_cases h : x ≤ y
      · simp [optMin, h]
      · simp [optMin, h]

private theorem sppOptionToENat_optMin (a b : Option ℕ) :
    sppOptionToENat (optMin a b) = min (sppOptionToENat a) (sppOptionToENat b) := by
  cases a with
  | none => simp [optMin, sppOptionToENat]
  | some x =>
    cases b with
    | none => simp [optMin, sppOptionToENat]
    | some y =>
      by_cases h : x ≤ y
      · simp [optMin, sppOptionToENat, h]
      · have hle : y ≤ x := Nat.le_of_not_ge h
        simp [optMin, sppOptionToENat, h, hle]

private theorem computableInPolyTime_optMin :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => optMin p.1 p.2)
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
  unfold optMin
  refine optionElimWithInput (fst _ _) (snd _ _) ?_
  refine (optionSome encNat).comp ?_
  refine optionElimWithInput ((snd _ _).comp (fst _ _)) (snd _ _) ?_
  have hX : ComputableInPolyTime (fun q : ((Option ℕ × Option ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair (encOption encNat) (encOption encNat)) encNat) encNat) encNat :=
    (snd _ _).comp (fst _ _)
  have hY : ComputableInPolyTime (fun q : ((Option ℕ × Option ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair (encOption encNat) (encOption encNat)) encNat) encNat) encNat :=
    snd _ _
  exact ite (binary_le' hX hY) hX hY

/-- Minimum over a list of `Option ℕ` distances (`none` represents `⊤`). -/
@[expose]
public def optListMin (xs : List (Option ℕ)) : Option ℕ :=
  xs.foldl optMin none

private theorem foldl_optMin_eq_init_or_mem (xs : List (Option ℕ)) (init : Option ℕ) :
    xs.foldl optMin init = init ∨ xs.foldl optMin init ∈ xs := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (optMin init a) with hEq | hMem
    · rw [hEq]
      rcases optMin_eq_or init a with hL | hR
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr hMem)

private theorem sppOptionToENat_foldl_optMin (xs : List (Option ℕ)) (init : Option ℕ) :
    (∀ a ∈ xs, sppOptionToENat (xs.foldl optMin init) ≤ sppOptionToENat a) ∧
    sppOptionToENat (xs.foldl optMin init) ≤ sppOptionToENat init := by
  induction xs generalizing init with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, le_rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hMem, hInit⟩ := ih (optMin init a)
    rw [sppOptionToENat_optMin] at hInit
    refine ⟨fun x hx => ?_, hInit.trans (min_le_left _ _)⟩
    rcases hx with rfl | hxRest
    · exact hInit.trans (min_le_right _ _)
    · exact hMem x hxRest

private theorem computableInPolyTime_optListMin :
    ComputableInPolyTime optListMin (encList (encOption encNat)) (encOption encNat) := by
  refine foldl' id' (const none) computableInPolyTime_optMin
    (B := fun xs => (encList (encOption encNat) xs).length + 2)
    (PolyBounded.self.add (.const 2))
    (fun xs i _ => ?_)
  rcases foldl_optMin_eq_init_or_mem (xs.take i) none with hNone | hMemTake
  · rw [hNone]
    have hNoneLen : (encOption encNat none).length ≤ 2 := by decide
    omega
  · have hMem : (xs.take i).foldl optMin none ∈ xs := List.mem_of_mem_take hMemTake
    have hLe := length_le_encList_of_mem (encOption encNat) hMem
    omega

/-- Initial Bellman–Ford distance table on `G.vertices`. -/
@[expose]
public def sppInitDist (G : SPPInstance) : List (Option ℕ) :=
  G.vertices.map fun v => if decide (v = G.source) then some 0 else none

/-- Candidate relaxed distance into `v` along edge `e`. -/
@[expose]
public def bfEdgeCand (G : SPPInstance) (D : List (Option ℕ)) (v : ℕ)
    (e : WeightedEdge) : Option ℕ :=
  if decide (e.src ∈ G.vertices) && decide (e.dst = v) then
    (D.getD (G.vertices.idxOf e.src) none).map (· + e.weight)
  else
    none

/-- Single Bellman–Ford relaxation pass over `G.vertices`. -/
@[expose]
public def bfStep (G : SPPInstance) (D : List (Option ℕ)) : List (Option ℕ) :=
  G.vertices.map fun v =>
    optMin (D.getD (G.vertices.idxOf v) none) (optListMin (G.edges.map (bfEdgeCand G D v)))

/-- Exact polynomial-time Bellman–Ford shortest-path solver (`paper.tex:275-277`): performs
`|G.vertices|` relaxation passes from `G.source` and returns `some d` for the minimum walk weight to
`G.target`, or `none` when `G.target` is unreachable. -/
@[expose]
public def sppSolveDist (G : SPPInstance) : Option ℕ :=
  if decide (G.target ∈ G.vertices) then
    ((bfStep G)^[G.vertices.length] (sppInitDist G)).getD (G.vertices.idxOf G.target) none
  else
    none

private noncomputable def sppWalkDistLe (G : SPPInstance) (k : ℕ) (u : ℕ) : ℕ∞ :=
  ⨅ (es : {es : List WeightedEdge // IsSPPWalk G G.source u es ∧ es.length ≤ k}),
    (sppEdgeListWeight es.1 : ℕ∞)

private theorem bfIterate_length (G : SPPInstance) (k : ℕ) :
    ((bfStep G)^[k] (sppInitDist G)).length = G.vertices.length := by
  induction k with
  | zero => simp [sppInitDist]
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    simp [bfStep]

private theorem bfIterate_spec (G : SPPInstance) (k : ℕ) :
    ∀ v ∈ G.vertices,
      sppOptionToENat (((bfStep G)^[k] (sppInitDist G)).getD (G.vertices.idxOf v) none) =
        sppWalkDistLe G k v := by
  induction k with
  | zero =>
    intro v hv
    have hIdx : G.vertices.idxOf v < G.vertices.length := List.idxOf_lt_length_iff.mpr hv
    have hMapIdx : G.vertices.idxOf v < (sppInitDist G).length := by
      simpa [sppInitDist] using hIdx
    rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ hMapIdx]
    simp only [sppInitDist, List.getElem_map, List.getElem_idxOf hIdx]
    by_cases hEq : v = G.source
    · subst hEq
      simp only [decide_true, ↓reduceIte, sppOptionToENat]
      refine le_antisymm zero_le ?_
      unfold sppWalkDistLe
      exact iInf_le_of_le ⟨[], .nil hv, le_rfl⟩ (by simp)
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, sppOptionToENat]
      symm
      unfold sppWalkDistLe
      rw [iInf_eq_top]
      rintro ⟨es, hw, hlen⟩
      have hNil : es = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hNil
      cases hw with
      | nil _ => exact (hEq rfl).elim
  | succ k ih =>
    intro v hv
    set D := (bfStep G)^[k] (sppInitDist G)
    have hIdx : G.vertices.idxOf v < G.vertices.length := List.idxOf_lt_length_iff.mpr hv
    have hStepIdx : G.vertices.idxOf v < (bfStep G D).length := by
      simpa [bfStep] using hIdx
    rw [Function.iterate_succ_apply', List.getD_eq_getElem _ _ hStepIdx]
    simp only [bfStep, List.getElem_map, List.getElem_idxOf hIdx, sppOptionToENat_optMin]
    rw [ih v hv]
    set cands := G.edges.map (bfEdgeCand G D v)
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ⟨es, hw, hlen⟩ => ?_
      by_cases hShort : es.length ≤ k
      · exact (min_le_left _ _).trans
          (iInf_le_of_le ⟨es, hw, hShort⟩ le_rfl)
      · have hNe : es ≠ [] := by
          intro hNil
          simp [hNil] at hShort
        obtain ⟨initEs, lastE, rfl, hInitW, hLastMem, hLastSrc, hLastDst, _⟩ := hw.unsnoc hNe
        have hInitLen : initEs.length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        have hSrcBound : sppOptionToENat (D.getD (G.vertices.idxOf lastE.src) none) ≤
            (sppEdgeListWeight initEs : ℕ∞) := by
          rw [ih lastE.src hLastSrc]
          exact iInf_le_of_le ⟨initEs, hInitW, hInitLen⟩ le_rfl
        have hCandLe : sppOptionToENat (bfEdgeCand G D v lastE) ≤
            (sppEdgeListWeight (initEs ++ [lastE]) : ℕ∞) := by
          simp only [bfEdgeCand, hLastSrc, decide_true, hLastDst, Bool.and_self, ↓reduceIte]
          cases hOpt : D.getD (G.vertices.idxOf lastE.src) none with
          | none =>
            rw [hOpt, sppOptionToENat] at hSrcBound
            exact (not_top_lt (hSrcBound.trans_lt (ENat.natCast_lt_top _))).elim
          | some dSrc =>
            rw [hOpt, sppOptionToENat] at hSrcBound
            have hdLe : dSrc ≤ sppEdgeListWeight initEs := Nat.cast_le.mp hSrcBound
            simp only [Option.map_some, sppOptionToENat, sppEdgeListWeight_append,
              sppEdgeListWeight_cons, sppEdgeListWeight_nil, Nat.add_zero, Nat.cast_le]
            omega
        have hMemCands : bfEdgeCand G D v lastE ∈ cands :=
          List.mem_map_of_mem hLastMem
        have hMinCands : sppOptionToENat (optListMin cands) ≤
            sppOptionToENat (bfEdgeCand G D v lastE) :=
          (sppOptionToENat_foldl_optMin cands none).1 _ hMemCands
        exact (min_le_right _ _).trans (hMinCands.trans hCandLe)
    · refine le_min ?_ ?_
      · refine le_iInf fun ⟨es, hw, hlen⟩ => ?_
        exact iInf_le_of_le ⟨es, hw, hlen.trans (Nat.le_succ k)⟩ le_rfl
      · rcases foldl_optMin_eq_init_or_mem cands none with hNone | hMem
        · unfold optListMin
          rw [hNone]
          exact le_top
        · change optListMin cands ∈ cands at hMem
          obtain ⟨e, heEdges, hCandEq⟩ := List.mem_map.mp hMem
          rw [← hCandEq]
          by_cases hValid : e.src ∈ G.vertices ∧ e.dst = v
          · obtain ⟨heSrc, heDst⟩ := hValid
            simp only [bfEdgeCand, heSrc, decide_true, heDst, Bool.and_self, ↓reduceIte]
            cases hOpt : D.getD (G.vertices.idxOf e.src) none with
            | none => simp [sppOptionToENat]
            | some dSrc =>
              have hEqDist : sppWalkDistLe G k e.src = (dSrc : ℕ∞) := by
                rw [← ih e.src heSrc, hOpt, sppOptionToENat]
              have hLt : sppWalkDistLe G k e.src < ((dSrc + 1 : ℕ) : ℕ∞) := by
                rw [hEqDist]
                exact Nat.cast_lt.mpr (Nat.lt_succ_self dSrc)
              obtain ⟨⟨es₀, hw₀, hlen₀⟩, hEs₀Lt⟩ := iInf_lt_iff.mp hLt
              have hEs₀Le : sppEdgeListWeight es₀ ≤ dSrc := by
                have : sppEdgeListWeight es₀ < dSrc + 1 := Nat.cast_lt.mp hEs₀Lt
                omega
              have hwSnoc : IsSPPWalk G G.source v (es₀ ++ [e]) :=
                hw₀.snoc heEdges rfl heDst hv
              have hLenSnoc : (es₀ ++ [e]).length ≤ k + 1 := by
                simp only [List.length_append, List.length_singleton]
                omega
              refine iInf_le_of_le ⟨es₀ ++ [e], hwSnoc, hLenSnoc⟩ ?_
              simp only [Option.map_some, sppOptionToENat, sppEdgeListWeight_append,
                sppEdgeListWeight_cons, sppEdgeListWeight_nil, Nat.add_zero, Nat.cast_le]
              omega
          · have hFalse : (decide (e.src ∈ G.vertices) && decide (e.dst = v)) = false := by
              rw [Bool.and_eq_false_iff]
              by_cases h1 : e.src ∈ G.vertices
              · exact Or.inr (decide_eq_false fun h2 => hValid ⟨h1, h2⟩)
              · exact Or.inl (decide_eq_false h1)
            simp [bfEdgeCand, hFalse, sppOptionToENat]

/-- **Correctness of Bellman–Ford (`sppSolveDist`, `paper.tex:275-277`)**: `sppSolveDist G`
computes the exact shortest-path distance `sppDist G` in `ℕ∞`. -/
public theorem sppOptionToENat_sppSolveDist (G : SPPInstance) :
    sppOptionToENat (sppSolveDist G) = sppDist G := by
  unfold sppSolveDist
  by_cases ht : G.target ∈ G.vertices
  · simp only [ht, decide_true, ↓reduceIte]
    rw [bfIterate_spec G G.vertices.length G.target ht]
    unfold sppWalkDistLe
    refine le_antisymm ?_ ?_
    · rw [le_sppDist_iff]
      intro es hw
      obtain ⟨es', hw', hlen', hwgt'⟩ := exists_short_sppWalk hw
      exact iInf_le_of_le ⟨es', hw', hlen'⟩ (Nat.cast_le.mpr hwgt')
    · exact le_iInf fun ⟨es, hw, _⟩ => sppDist_le_of_walk hw
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, sppOptionToENat]
    exact (sppDist_eq_top_of_no_walk fun _ hw => ht hw.snd_mem).symm

private theorem length_encList_encOption_le {xs : List (Option ℕ)} {B : ℕ}
    (hB : ∀ opt ∈ xs, ∀ d, opt = some d → (encNat d).length ≤ B) :
    (encList (encOption encNat) xs).length ≤ xs.length * (2 * B + 5) := by
  induction xs with
  | nil => simp
  | cons opt rest ih =>
    have hRest := ih fun o ho d hd => hB o (List.mem_cons_of_mem opt ho) d hd
    have hOptLen : (encOption encNat opt).length ≤ B + 2 := by
      cases opt with
      | none =>
        have : (encOption encNat none).length ≤ 2 := by decide
        omega
      | some d =>
        have hd := hB (some d) List.mem_cons_self d rfl
        have : (encOption encNat (some d)).length ≤ (encNat d).length + 2 := by
          simp [encOption]
        omega
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have hMul : (rest.length + 1) * (2 * B + 5) = rest.length * (2 * B + 5) + (2 * B + 5) := by
      ring
    rw [hMul]
    omega

private def bfEdgeStep (q : (SPPInstance × List (Option ℕ)) × ℕ) (e : WeightedEdge) : Option ℕ :=
  bfEdgeCand q.1.1 q.1.2 q.2 e

private theorem computableInPolyTime_bfEdgeStep :
    ComputableInPolyTime
      (fun r : ((SPPInstance × List (Option ℕ)) × ℕ) × WeightedEdge => bfEdgeStep r.1 r.2)
      (encPair (encPair (encPair encSPP (encList (encOption encNat))) encNat) encWeightedEdge)
      (encOption encNat) := by
  have hR1 := fst (encPair (encPair encSPP (encList (encOption encNat))) encNat) encWeightedEdge
  have hR2 := snd (encPair (encPair encSPP (encList (encOption encNat))) encNat) encWeightedEdge
  have hIVerts := computableInPolyTime_sppVertices (fst' (fst' hR1))
  have hID := snd' (fst' hR1)
  have hIV := snd' hR1
  have hISrc := computableInPolyTime_weightedEdgeSrc hR2
  have hIDst := computableInPolyTime_weightedEdgeDst hR2
  have hSub := fst
    (encPair (encPair (encPair encSPP (encList (encOption encNat))) encNat) encWeightedEdge)
    encNat
  have hElem := snd
    (encPair (encPair (encPair encSPP (encList (encOption encNat))) encNat) encWeightedEdge)
    encNat
  have hSrcMem : ComputableInPolyTime
      (fun r : ((SPPInstance × List (Option ℕ)) × ℕ) × WeightedEdge =>
        decide (r.2.src ∈ r.1.1.1.vertices))
      (encPair (encPair (encPair encSPP (encList (encOption encNat))) encNat) encWeightedEdge)
      encBool := by
    have hAny := anyWithInput
      (test := fun (r : ((SPPInstance × List (Option ℕ)) × ℕ) × WeightedEdge) u =>
        decide (u = r.2.src))
      hIVerts (decide_eq' hElem (computableInPolyTime_weightedEdgeSrc (snd' hSub)))
    exact hAny.of_enc_eq fun _ =>
      congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
  have hGuard := bool_and' hSrcMem (decide_eq' hIDst hIV)
  have hLookupSrc := listGetDWithInput hID (idxOfWithInput hIVerts hISrc) none
  have hAdd := optionMapWithInput
    (f := fun (r : ((SPPInstance × List (Option ℕ)) × ℕ) × WeightedEdge) d => d + r.2.weight)
    hLookupSrc (binary_add' hElem (computableInPolyTime_weightedEdgeWeight (snd' hSub)))
  exact (ite hGuard hAdd (const none)).of_enc_eq fun r =>
    congrArg (encOption encNat) (by
      unfold bfEdgeStep bfEdgeCand
      cases decide (r.2.src ∈ r.1.1.1.vertices) && decide (r.2.dst = r.1.2) <;> rfl)

private def bfVertexStep (p : SPPInstance × List (Option ℕ)) (v : ℕ) : Option ℕ :=
  optMin (p.2.getD (p.1.vertices.idxOf v) none)
    (optListMin (p.1.edges.map (bfEdgeStep (p, v))))

private theorem computableInPolyTime_bfStep :
    ComputableInPolyTime (fun p : SPPInstance × List (Option ℕ) => bfStep p.1 p.2)
      (encPair encSPP (encList (encOption encNat))) (encList (encOption encNat)) := by
  have hP1 := fst encSPP (encList (encOption encNat))
  have hQ1 := fst (encPair encSPP (encList (encOption encNat))) encNat
  have hOVerts := computableInPolyTime_sppVertices (fst' hQ1)
  have hOEdges := computableInPolyTime_sppEdges (fst' hQ1)
  have hOD := snd' hQ1
  have hOV := snd (encPair encSPP (encList (encOption encNat))) encNat
  have hCur := listGetDWithInput hOD (idxOfWithInput hOVerts hOV) none
  have hCands := mapWithInput hOEdges computableInPolyTime_bfEdgeStep
  have hVStep : ComputableInPolyTime
      (fun q : (SPPInstance × List (Option ℕ)) × ℕ => bfVertexStep q.1 q.2)
      (encPair (encPair encSPP (encList (encOption encNat))) encNat) (encOption encNat) :=
    (computableInPolyTime_optMin.comp
      (hCur.prod (computableInPolyTime_optListMin.comp hCands))).of_enc_eq fun _ =>
      congrArg (encOption encNat) rfl
  exact (mapWithInput (computableInPolyTime_sppVertices hP1) hVStep).of_enc_eq fun _ =>
    congrArg (encList (encOption encNat)) rfl

private theorem bf_state_bound_arith (vLen L : ℕ) (hv : vLen ≤ L) :
    vLen * (2 * (2 * L) + 5) ≤ 9 * (L + 1) ^ 2 := by
  have h1 : vLen ≤ L + 1 := by omega
  have h2 : 2 * (2 * L) + 5 ≤ 9 * (L + 1) := by omega
  have h3 : (L + 1) * (9 * (L + 1)) = 9 * (L + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.mul_left_comm]
  exact h3 ▸ Nat.mul_le_mul h1 h2

private theorem computableInPolyTime_bfIterate :
    ComputableInPolyTime
      (fun G : SPPInstance => (bfStep G)^[G.vertices.length] (sppInitDist G))
      encSPP (encList (encOption encNat)) := by
  have hVerts : ComputableInPolyTime SPPInstance.vertices encSPP (encList encNat) :=
    computableInPolyTime_sppVertices id'
  have hCount : ComputableInPolyTime (fun G : SPPInstance => G.vertices.length) encSPP encUnary :=
    (length_list encNat).comp hVerts
  have hInitIte : ComputableInPolyTime
      (fun p : SPPInstance × ℕ => if decide (p.2 = p.1.source) then some 0 else (none : Option ℕ))
      (encPair encSPP encNat) (encOption encNat) :=
    ite (decide_eq' (snd encSPP encNat) (computableInPolyTime_sppSource (fst encSPP encNat)))
      (const (some 0)) (const none)
  have hInit : ComputableInPolyTime sppInitDist encSPP (encList (encOption encNat)) :=
    (mapWithInput hVerts hInitIte).of_enc_eq fun _ => congrArg (encList (encOption encNat)) rfl
  exact (iterateWith_spec (step := bfStep) id' hCount hInit computableInPolyTime_bfStep
    (fun G i state => state.length = G.vertices.length ∧
      ∀ opt ∈ state, ∀ d, opt = some d → d ≤ i * 2 ^ (encSPP G).length)
    (fun G => ⟨by simp [sppInitDist], fun opt hOpt d hd => by
      subst hd
      obtain ⟨v, _, hIf⟩ := List.mem_map.mp hOpt
      split_ifs at hIf with hEq
      injection hIf with hd0
      omega⟩)
    (fun G i state _ ⟨hLen, hBnd⟩ => by
      refine ⟨by simp [bfStep], fun opt hOpt d hd => ?_⟩
      subst hd
      obtain ⟨v, _, hOptMin⟩ := List.mem_map.mp hOpt
      have hGetDMem : ∀ u, ∀ m, state.getD (G.vertices.idxOf u) none = some m →
          some m ∈ state := by
        intro u m hEqSome
        by_cases hLt : G.vertices.idxOf u < state.length
        · rw [List.getD_eq_getElem _ _ hLt] at hEqSome
          exact hEqSome ▸ List.getElem_mem hLt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hLt)] at hEqSome
          simp at hEqSome
      rcases optMin_eq_or (state.getD (G.vertices.idxOf v) none)
          (optListMin (G.edges.map (bfEdgeCand G state v))) with hLeft | hRight
      · rw [hLeft] at hOptMin
        have hPrev := hBnd (some d) (hGetDMem v d hOptMin) d rfl
        have : i * 2 ^ (encSPP G).length ≤ (i + 1) * 2 ^ (encSPP G).length :=
          Nat.mul_le_mul_right _ (Nat.le_succ i)
        exact hPrev.trans this
      · rw [hRight] at hOptMin
        rcases foldl_optMin_eq_init_or_mem (G.edges.map (bfEdgeCand G state v)) none
            with hNone | hMemCand
        · change optListMin _ = none at hNone
          rw [hNone] at hOptMin
          simp at hOptMin
        · change optListMin _ ∈ _ at hMemCand
          rw [hOptMin] at hMemCand
          obtain ⟨e, heEdges, hCandEq⟩ := List.mem_map.mp hMemCand
          simp only [bfEdgeCand] at hCandEq
          split_ifs at hCandEq with hCond
          obtain ⟨dSrc, hSrcSome, rfl⟩ := Option.map_eq_some_iff.mp hCandEq
          have hdSrc := hBnd (some dSrc) (hGetDMem e.src dSrc hSrcSome) dSrc rfl
          have heSize : e.weight.size ≤ (encSPP G).length := size_weight_le_encSPP heEdges
          have heWgt : e.weight < 2 ^ (encSPP G).length :=
            (Nat.lt_size_self e.weight).trans_le
              (Nat.pow_le_pow_right (by omega) heSize)
          rw [Nat.add_one_mul]
          omega)
    (size := fun G => 9 * ((encSPP G).length + 1) ^ 2)
    (PolyBounded.of_forall_le 9 2 fun _ => le_rfl)
    (fun G i state hi ⟨hLen, hBnd⟩ => by
      have hVertsLe : G.vertices.length ≤ (encSPP G).length := length_vertices_le_encSPP G
      generalize hL : (encSPP G).length = L at hVertsLe hBnd ⊢
      have hiLe : i ≤ L := hi.trans hVertsLe
      have hEnc := length_encList_encOption_le (xs := state) (B := 2 * L) fun opt hOpt d hd => by
        have hdLe : d ≤ i * 2 ^ L := hBnd opt hOpt d hd
        have hdLt : d < 2 ^ (2 * L) := by
          calc d ≤ L * 2 ^ L := hdLe.trans (Nat.mul_le_mul_right _ hiLe)
            _ < 2 ^ L * 2 ^ L :=
              Nat.mul_lt_mul_of_pos_right L.lt_two_pow_self (Nat.two_pow_pos L)
            _ = 2 ^ (2 * L) := by rw [← Nat.pow_add, Nat.two_mul]
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr hdLt
      rw [hLen] at hEnc
      exact hEnc.trans (bf_state_bound_arith G.vertices.length L hVertsLe))).1

/-- **Bellman–Ford Shortest Path (`sppSolveDist`) is computable in polynomial time** on a
deterministic multi-tape Turing machine (`paper.tex:259, 275-277`). -/
public theorem computableInPolyTime_sppSolveDist :
    ComputableInPolyTime sppSolveDist encSPP (encOption encNat) := by
  have hVerts : ComputableInPolyTime SPPInstance.vertices encSPP (encList encNat) :=
    computableInPolyTime_sppVertices id'
  have hTgtMem : ComputableInPolyTime
      (fun G : SPPInstance => decide (G.target ∈ G.vertices)) encSPP encBool := by
    have hAny : ComputableInPolyTime
        (fun G : SPPInstance => G.vertices.any fun u => decide (u = G.target)) encSPP encBool :=
      anyWithInput (test := fun G u => decide (u = G.target)) hVerts
        (decide_eq' (snd encSPP encNat) (computableInPolyTime_sppTarget (fst encSPP encNat)))
    exact hAny.of_enc_eq fun G =>
      congrArg encBool (by rw [Bool.eq_iff_iff, List.any_eq_true]; simp [eq_comm])
  have hLookup := listGetDWithInput computableInPolyTime_bfIterate
    (idxOfWithInput hVerts (computableInPolyTime_sppTarget id')) none
  have hIte : ComputableInPolyTime
      (fun G : SPPInstance =>
        if decide (G.target ∈ G.vertices) then
          ((bfStep G)^[G.vertices.length] (sppInitDist G)).getD (G.vertices.idxOf G.target) none
        else none)
      encSPP (encOption encNat) :=
    ite hTgtMem hLookup (const none)
  exact hIte.of_enc_eq fun G =>
    congrArg (encOption encNat) (by
      unfold sppSolveDist
      cases decide (G.target ∈ G.vertices) <;> rfl)

/-- **`SPP` Decision belongs to `P` (`paper.tex:259, 275-277`)**. -/
public theorem sppDecision_mem_p : SPPDecision ∈ PClass encSPPDecision := by
  rw [mem_P]
  let decideSPP : SPPDecisionInstance → Bool := fun x =>
    (sppSolveDist x.spp).elim false fun d => decide (d ≤ x.bound)
  have hPoly : ComputableInPolyTime decideSPP encSPPDecision encBool :=
    optionElimWithInput
      (computableInPolyTime_sppSolveDist.comp (computableInPolyTime_sppDecisionSpp id'))
      (const false)
      (binary_le' (snd encSPPDecision encNat)
        (computableInPolyTime_sppDecisionBound (fst encSPPDecision encNat)))
  refine ⟨decideSPP, hPoly, fun x => ?_⟩
  simp only [mem_SPPDecision, ← sppOptionToENat_sppSolveDist, decideSPP]
  cases sppSolveDist x.spp with
  | none => simp [sppOptionToENat]
  | some d => simp [sppOptionToENat]

/-- Canonical adjacency-list adapter mapping `G : SPPInstance` (with `G.source ∈ G.vertices`) into
upstream `Cslib.Algorithms.Dijkstra.ListInstance` (`paper.tex:275-277`). -/
@[expose]
public def sppToDijkstraListInstance (G : SPPInstance) (hs : G.source ∈ G.vertices) :
    Cslib.Algorithms.Dijkstra.ListInstance where
  n := G.vertices.length
  adj u := G.edges.filterMap fun e =>
    if h : e.src = G.vertices[u.1] ∧ e.dst ∈ G.vertices then
      some (⟨G.vertices.idxOf e.dst, List.idxOf_lt_length_iff.mpr h.2⟩, e.weight)
    else
      none
  source := ⟨G.vertices.idxOf G.source, List.idxOf_lt_length_iff.mpr hs⟩

/-- **Equivalence with Upstream Dijkstra Distance (`paper.tex:275-277`)**: on any duplicate-free
vertex list containing `G.source` and `G.target`, `sppDist G` agrees identically with upstream
`Cslib.Algorithms.Dijkstra.ListInstance.dist`. -/
public theorem sppDist_eq_dijkstraDist (G : SPPInstance) (hnd : G.vertices.Nodup)
    (hs : G.source ∈ G.vertices) (ht : G.target ∈ G.vertices) :
    sppDist G =
      (sppToDijkstraListInstance G hs).dist
        ⟨G.vertices.idxOf G.source, List.idxOf_lt_length_iff.mpr hs⟩
        ⟨G.vertices.idxOf G.target, List.idxOf_lt_length_iff.mpr ht⟩ := by
  let L := sppToDijkstraListInstance G hs
  let I := L.toInstance
  let toFin (v : I.Vertex) : Fin G.vertices.length := ⟨v.1, v.2⟩
  let ofFin (u : Fin G.vertices.length) : I.Vertex := ⟨u.1, u.2⟩
  let sIdx : Fin G.vertices.length := ⟨G.vertices.idxOf G.source, List.idxOf_lt_length_iff.mpr hs⟩
  let tIdx : Fin G.vertices.length := ⟨G.vertices.idxOf G.target, List.idxOf_lt_length_iff.mpr ht⟩
  have hIdxGet : ∀ (u : Fin G.vertices.length), G.vertices.idxOf (G.vertices[u.1]) = u.1 :=
    fun u => List.Nodup.idxOf_getElem hnd u.1 u.2
  have hGetIdx : ∀ {x : ℕ} (hx : x ∈ G.vertices),
      G.vertices[G.vertices.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) = x :=
    fun hx => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p => ?_
    suffices hPath : ∀ (v : I.Vertex) (q : Quiver.Path (V := I.Vertex) (ofFin sIdx) v),
        ∃ es, IsSPPWalk G G.source (G.vertices[(toFin v).1]'(toFin v).2) es ∧
          (sppEdgeListWeight es : ℕ∞) = q.addWeight I.arrowWeight by
      obtain ⟨es, hw, hwEq⟩ := hPath (ofFin tIdx) p
      have htGet : G.vertices[tIdx.1]'tIdx.2 = G.target := hGetIdx ht
      change IsSPPWalk G G.source (G.vertices[tIdx.1]'tIdx.2) es at hw
      rw [htGet] at hw
      exact (sppDist_le_of_walk hw).trans hwEq.le
    intro v q
    induction q with
    | nil =>
      have hsGet : G.vertices[sIdx.1]'sIdx.2 = G.source := hGetIdx hs
      refine ⟨[], ?_, (Quiver.Path.addWeight_nil _ _).symm⟩
      change IsSPPWalk G G.source (G.vertices[sIdx.1]'sIdx.2) []
      rw [hsGet]
      exact .nil hs
    | @cons b c q' hom ih =>
      obtain ⟨es₁, hw₁, hwEq₁⟩ := ih
      let homPair : {wgt : ℕ // L.lightest (toFin b) (toFin c) = some wgt} := hom
      obtain ⟨hMemAdj, _⟩ := (L.lightest_eq_some_iff).mp homPair.2
      obtain ⟨e, heEdges, hSplit⟩ := List.mem_filterMap.mp hMemAdj
      split_ifs at hSplit with hCond
      injection hSplit with hPairEq
      have hDstIdx : G.vertices.idxOf e.dst = (toFin c).1 := congrArg (fun p => p.1.1) hPairEq
      have hWgtEq : e.weight = homPair.1 := congrArg Prod.snd hPairEq
      have heDst : e.dst = G.vertices[(toFin c).1]'(toFin c).2 := by
        have h1 := hGetIdx hCond.2
        simpa [hDstIdx] using h1.symm
      have hw₂ : IsSPPWalk G G.source (G.vertices[(toFin c).1]'(toFin c).2) (es₁ ++ [e]) :=
        hw₁.snoc heEdges hCond.1 heDst (List.getElem_mem (toFin c).2)
      refine ⟨es₁ ++ [e], hw₂, ?_⟩
      rw [Quiver.Path.addWeight_cons (V := I.Vertex), ← hwEq₁, sppEdgeListWeight_append]
      have hArrowEq : I.arrowWeight hom = (homPair.1 : ℕ∞) := rfl
      rw [hArrowEq, ← hWgtEq]
      simp
  · rw [le_sppDist_iff]
    intro es hw
    suffices hWalk : ∀ {u v : ℕ} {es : List WeightedEdge}, IsSPPWalk G u v es →
        ∀ (uIdx vIdx : Fin G.vertices.length), G.vertices[uIdx.1]'uIdx.2 = u →
          G.vertices[vIdx.1]'vIdx.2 = v →
          ∃ p : Quiver.Path (V := I.Vertex) (ofFin uIdx) (ofFin vIdx),
            p.addWeight I.arrowWeight ≤ (sppEdgeListWeight es : ℕ∞) by
      obtain ⟨p, hpLe⟩ := hWalk hw sIdx tIdx (hGetIdx hs) (hGetIdx ht)
      exact iInf_le_of_le p hpLe
    intro u v es₀ hw₀
    induction hw₀ with
    | nil _ =>
      intro uIdx vIdx huEq hvEq
      have hIdxEq : uIdx = vIdx := by
        apply Fin.ext
        rw [← hIdxGet uIdx, ← hIdxGet vIdx, huEq, hvEq]
      subst hIdxEq
      exact ⟨.nil, (Quiver.Path.addWeight_nil _ _).le⟩
    | @cons a w b e rest he ha hsrc hdst hrest ih =>
      intro uIdx vIdx huEq hvEq
      have hwMem : w ∈ G.vertices := hrest.fst_mem
      let wIdx : Fin G.vertices.length := ⟨G.vertices.idxOf w, List.idxOf_lt_length_iff.mpr hwMem⟩
      obtain ⟨pRest, hpRestLe⟩ := ih wIdx vIdx (hGetIdx hwMem) hvEq
      have hAdjMem : (wIdx, e.weight) ∈ L.adj uIdx := by
        apply List.mem_filterMap.mpr
        refine ⟨e, he, ?_⟩
        have hCond : e.src = G.vertices[uIdx.1]'uIdx.2 ∧ e.dst ∈ G.vertices :=
          ⟨hsrc.trans huEq.symm, hdst ▸ hwMem⟩
        simp only [hCond.1, hCond.2, and_self, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
          and_true]
        exact Fin.ext (by simp [wIdx, hdst])
      have hNotNone : L.lightest uIdx wIdx ≠ none := by
        intro hNone
        have hAll := (L.lightest_eq_none_iff).mp hNone
        exact hAll e.weight hAdjMem
      obtain ⟨c, hcSome⟩ := Option.ne_none_iff_exists'.mp hNotNone
      have hcLe : c ≤ e.weight := ((L.lightest_eq_some_iff).mp hcSome).2 e.weight hAdjMem
      let hom : ofFin uIdx ⟶ ofFin wIdx := ⟨c, hcSome⟩
      let pStep : Quiver.Path (V := I.Vertex) (ofFin uIdx) (ofFin wIdx) :=
        Quiver.Path.nil.cons hom
      refine ⟨pStep.comp pRest, ?_⟩
      have hComp : (pStep.comp pRest).addWeight I.arrowWeight =
          I.arrowWeight hom + pRest.addWeight I.arrowWeight := by
        rw [Quiver.Path.addWeight_comp (V := I.Vertex)]
        dsimp only [pStep]
        rw [Quiver.Path.addWeight_cons (V := I.Vertex), Quiver.Path.addWeight_nil (V := I.Vertex),
          zero_add]
      rw [hComp, sppEdgeListWeight_cons, Nat.cast_add]
      exact add_le_add (Nat.cast_le.mpr hcLe) hpRestLe

end Papers.arxiv_2312_14890
