module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage I Dynamic Programming, Invariants, Claim 6, and $O(|C|^2 n^2)$ Running Time

This module implements Stage I of the algorithm of Geva–Katz–Mitchell–Packer (`arXiv:2302.06776`,
`main.tex:175-199, 565-602`) in `Cslib.Algorithms.Lean.TimeM`,
proves its layer-by-layer soundness, Lemma 3.1 inclusion, parallel-segment fullness, Claim 6
interval count bounds (`|I(e_i, c_j)| ≤ 2i + 1`, `|I^+(e_i, c_j)| ≤ 2i + 1`), exact link-distance
recovery `dist = l(e_i)` for `i ≥ 1`, minimum-link tour sufficiency, and exact $O(|C|^2 (n+1)^2)$
running time.

## Main definitions

* `OrientationSet.dirList`: Canonical clockwise enumeration of `C.dirs` as a `List Plane`.
* `LayerState`: Per-segment dynamic-programming table `(dist, I, IPlus)`.
* `computePlus0M`, `computePlus1M`, `computePlus2M`, `stepStageIM`, `runStageIM`: Stage I in
  `TimeM ℕ`.

## Main results

* `StageILayerInv`: Inductive invariant maintained across all layers `0 ≤ i ≤ n + 1`.
* `claim6_interval_count_bounds`: Claim 6 (`main.tex:565-568`, ).
* `runStageIM_correct`: Exact distance (`dist = l(e_i)` for `i ≥ 1`), soundness, and tour
  sufficiency for every layer `0 ≤ i ≤ n + 1`.
* `runStageIM_time_le`: Exact $O(|C|^2 (n+1)^2)$ tick bound in `TimeM ℕ`.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-! ### Canonical orientation list `C.dirList` -/

/-- Canonical clockwise list of all orientations in `C.dirs`. -/
public noncomputable def OrientationSet.dirList (C : OrientationSet) : List Plane :=
  (List.finRange (2 * C.halfCard)).map C.cwDir

/-- Length of `C.dirList` equals `C.card`. -/
public theorem OrientationSet.dirList_length (C : OrientationSet) :
    C.dirList.length = C.card := by
  unfold dirList
  rw [List.length_map, List.length_finRange, C.card_eq_two_mul_halfCard]

/-- Membership in `C.dirList` coincides with membership in `C.dirs`. -/
public theorem OrientationSet.mem_dirList_iff (C : OrientationSet) {c : Plane} :
    c ∈ C.dirList ↔ c ∈ C.dirs := by
  unfold dirList
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ C.cwDir_mem k, fun hc ↦ C.cwDir_surjective hc⟩

/-! ### Layer state and `+0`, `+1`, `+2` transition operators in `TimeM ℕ` -/

/-- Dynamic-programming state stored at segment `e_i` of length `L`. -/
public structure LayerState (C : OrientationSet) (L : ℝ) where
  /-- Current link distance label (`1` at `e_0` and `l(e_i)` for `1 ≤ i ≤ n + 1`). -/
  dist : ℕ
  /-- Sorted maximal `dist`-link intervals `I(e_i, c)` for each `c ∈ C.dirs`. -/
  I : Plane → IntervalList L
  /-- Sorted maximal `(dist + 1)`-link intervals `I^+(e_i, c)` for each `c ∈ C.dirs`. -/
  IPlus : Plane → IntervalList L

/-- Transport a `LayerState` across an equality of segment lengths. -/
public def castLayerState {C : OrientationSet} {L₁ L₂ : ℝ} (h : L₁ = L₂)
    (st : LayerState C L₁) : LayerState C L₂ :=
  h ▸ st

/-- `castLayerState` preserves `dist`. -/
public theorem castLayerState_dist {C : OrientationSet} {L₁ L₂ : ℝ} (h : L₁ = L₂)
    (st : LayerState C L₁) : (castLayerState h st).dist = st.dist := by
  subst h; rfl

/-- `castLayerState` along `rfl` is the identity. -/
public theorem castLayerState_rfl {C : OrientationSet} {L : ℝ} (st : LayerState C L) :
    castLayerState rfl st = st := by rfl

/-- Initial `LayerState` at `e_0 = {s}` (`dist = 1`, `I(e_0, c) = I^+(e_0, c) = {[0, 0]}`). -/
public noncomputable def initLayer0 {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) :
    LayerState C (inst.extSeg ⟨0, by omega⟩).len where
  dist := 1
  I := fun _ ↦ IntervalList.singleton (SubInterval.full (inst.extSeg ⟨0, by omega⟩).len_nonneg)
  IPlus := fun _ ↦ IntervalList.singleton (SubInterval.full (inst.extSeg ⟨0, by omega⟩).len_nonneg)

/-- Distance field of `initLayer0`. -/
public theorem initLayer0_dist {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) :
    (initLayer0 inst).dist = 1 := by rfl

/-- `I` field of `initLayer0`. -/
public theorem initLayer0_I {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) (c : Plane) :
    (initLayer0 inst).I c =
      IntervalList.singleton (SubInterval.full (inst.extSeg ⟨0, by omega⟩).len_nonneg) := by rfl

/-- `IPlus` field of `initLayer0`. -/
public theorem initLayer0_IPlus {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (c : Plane) :
    (initLayer0 inst).IPlus c =
      IntervalList.singleton (SubInterval.full (inst.extSeg ⟨0, by omega⟩).len_nonneg) := by rfl

/-- Compute `+0` intervals on `e'` for orientation `c_j`. -/
public noncomputable def computePlus0M {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (c_j : Plane) : TimeM ℕ (IntervalList e'.len) :=
  mapPtListM e e' (st.I c_j) c_j

/-- Unfolding equation for `computePlus0M`. -/
public theorem computePlus0M_eq {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (c_j : Plane) :
    computePlus0M e e' st c_j = mapPtListM e e' (st.I c_j) c_j := by rfl

/-- Fold helper for `+1` intervals over a sublist of orientations `cs`. -/
private noncomputable def foldPlus1M {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (c_j : Plane) (acc : IntervalList e'.len) :
    List Plane → TimeM ℕ (IntervalList e'.len)
  | [] => pure acc
  | c_a :: rest =>
    let _ := Classical.propDecidable (c_a = c_j ∨ c_a = -c_j)
    if c_a = c_j ∨ c_a = -c_j then do
      TimeM.tick 1
      foldPlus1M e e' st c_j acc rest
    else do
      let part ← mapPsiListM e e' (st.I c_a) c_a c_j
      let acc' ← mergeSortedM acc part
      foldPlus1M e e' st c_j acc' rest

/-- Compute `+1` intervals on `e'` for orientation `c_j` in linear time per orientation. -/
public noncomputable def computePlus1M {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (c_j : Plane) : TimeM ℕ (IntervalList e'.len) := do
  let base ← mapPtListM e e' (st.IPlus c_j) c_j
  let opp ← mapPsiListM e e' (st.I (-c_j)) (-c_j) c_j
  let init ← mergeSortedM base opp
  foldPlus1M e e' st c_j init C.dirList

/-- Check whether `c_j` is adjacent to `c_a` (`c_j ∈ {c_{a-1}, c_a, c_{a+1}}`). -/
public def IsAdjDir (C : OrientationSet) (c_a c_j : Plane) : Prop :=
  c_j = C.cwPrev c_a ∨ c_j = c_a ∨ c_j = C.cwNext c_a

/-- Characterization of `IsAdjDir`. -/
public theorem isAdjDir_iff (C : OrientationSet) (c_a c_j : Plane) :
    IsAdjDir C c_a c_j ↔ c_j = C.cwPrev c_a ∨ c_j = c_a ∨ c_j = C.cwNext c_a := Iff.rfl

/-- Scan `cs` for a nonempty `st.I c_a` with `¬ IsAdjDir C c_a c_j` (Lemma 4.2 trigger). -/
private noncomputable def hasNonAdjNonempty {C : OrientationSet} {L : ℝ}
    (st : LayerState C L) (c_j : Plane) : List Plane → Bool
  | [] => false
  | c_a :: rest =>
    let _ := Classical.propDecidable (IsAdjDir C c_a c_j)
    if !(st.I c_a).list.isEmpty && !decide (IsAdjDir C c_a c_j) then true
    else hasNonAdjNonempty st c_j rest

/-- Find the first `c_a` in `cs` with nonempty `st.I c_a`. -/
private def findNonemptyDir {C : OrientationSet} {L : ℝ} (st : LayerState C L) :
    List Plane → Option Plane
  | [] => none
  | c_a :: rest => if !(st.I c_a).list.isEmpty then some c_a else findNonemptyDir st rest

/-- Fold `Δ_a ∩ e'` over all orientations `c_d ∈ cs` with nonempty `st.I c_d`. -/
private noncomputable def foldDeltaM {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (acc : IntervalList e'.len) :
    List Plane → TimeM ℕ (IntervalList e'.len)
  | [] => pure acc
  | c_d :: rest => do
    if (st.I c_d).list.isEmpty then
      TimeM.tick 1
      foldDeltaM e e' st acc rest
    else
      let dpart ← deltaIntersectM e e' (st.I c_d) c_d
      let acc' ← mergeSortedM acc dpart
      foldDeltaM e e' st acc' rest

/-- Fold `ψ(I^+(e, c_b), c_b, c_j) ∩ e'` over orientations `c_b ∈ cs \ {c_j, -c_j}`. -/
private noncomputable def foldPlus2PsiM {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (c_j : Plane) (acc : IntervalList e'.len) :
    List Plane → TimeM ℕ (IntervalList e'.len)
  | [] => pure acc
  | c_b :: rest =>
    let _ := Classical.propDecidable (c_b = c_j ∨ c_b = -c_j)
    if c_b = c_j ∨ c_b = -c_j then do
      TimeM.tick 1
      foldPlus2PsiM e e' st c_j acc rest
    else do
      let part ← mapPsiListM e e' (st.IPlus c_b) c_b c_j
      let acc' ← mergeSortedM acc part
      foldPlus2PsiM e e' st c_j acc' rest

/-- Compute `+2` intervals on `e'` for orientation `c_j` in `O(|C| * M)` time. -/
public noncomputable def computePlus2M {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) (c_j : Plane) : TimeM ℕ (IntervalList e'.len) := do
  TimeM.tick (2 * C.card + 2)
  if hasNonAdjNonempty st c_j C.dirList then
    pure (IntervalList.singleton (SubInterval.full e'.len_nonneg))
  else
    match findNonemptyDir st C.dirList with
    | none => pure IntervalList.empty
    | some c_a0 =>
      let initD ← deltaIntersectM e e' (st.I c_a0) c_a0
      let opp ← mapPsiListM e e' (st.IPlus (-c_j)) (-c_j) c_j
      let acc0 ← mergeSortedM initD opp
      let acc1 ← foldDeltaM e e' st acc0 C.dirList
      foldPlus2PsiM e e' st c_j acc1 C.dirList

/-- Evaluate a `TimeM ℕ` function across all `c ∈ cs`, collecting total ticks and a lookup
function. -/
public noncomputable def computeAllDirsM {α : Type} (default : α) (f : Plane → TimeM ℕ α) :
    List Plane → TimeM ℕ (Plane → α)
  | [] => pure (fun _ ↦ default)
  | c :: rest => do
    let v ← f c
    let g ← computeAllDirsM default f rest
    let _ := Classical.propDecidable
    pure fun x ↦ if x = c then v else g x

/-- Specification of `computeAllDirsM`: exact evaluation on `cs` and additive tick sum. -/
public theorem computeAllDirsM_spec {α : Type} (default : α) (f : Plane → TimeM ℕ α)
    (cs : List Plane) :
    (∀ c ∈ cs, (computeAllDirsM default f cs).ret c = (f c).ret) ∧
    (computeAllDirsM default f cs).time = (cs.map fun c ↦ (f c).time).sum := by
  induction cs with
  | nil => simp [computeAllDirsM]
  | cons c rest ih =>
    unfold computeAllDirsM
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero,
      List.map_cons, List.sum_cons]
    refine ⟨fun x hx ↦ ?_, by rw [ih.2]⟩
    by_cases hxc : x = c
    · subst hxc; simp
    · simp only [hxc, ↓reduceIte]
      exact ih.1 x ((List.mem_cons.1 hx).resolve_left hxc)

/-- Single Stage I iteration advancing from `e` to `e'` in `O(|C|^2 * M)` ticks. -/
public noncomputable def stepStageIM {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) : TimeM ℕ (LayerState C e'.len) := do
  let p0 ← computeAllDirsM IntervalList.empty (computePlus0M e e' st) C.dirList
  let p1 ← computeAllDirsM IntervalList.empty (computePlus1M e e' st) C.dirList
  TimeM.tick (2 * C.card + 2)
  if C.dirList.any (fun c ↦ !(p0 c).list.isEmpty) then
    pure { dist := st.dist, I := p0, IPlus := p1 }
  else
    let p2 ← computeAllDirsM IntervalList.empty (computePlus2M e e' st) C.dirList
    if C.dirList.any (fun c ↦ !(p1 c).list.isEmpty) then
      pure { dist := st.dist + 1, I := p1, IPlus := p2 }
    else
      pure {
        dist := st.dist + 2
        I := p2
        IPlus := fun _ ↦ IntervalList.singleton (SubInterval.full e'.len_nonneg) }

/-- Unfolding equation for `stepStageIM`. -/
public theorem stepStageIM_eq {C : OrientationSet} (e e' : OrientedSegment C)
    (st : LayerState C e.len) :
    stepStageIM e e' st = (do
      let p0 ← computeAllDirsM IntervalList.empty (computePlus0M e e' st) C.dirList
      let p1 ← computeAllDirsM IntervalList.empty (computePlus1M e e' st) C.dirList
      TimeM.tick (2 * C.card + 2)
      if C.dirList.any (fun c ↦ !(p0 c).list.isEmpty) then
        pure { dist := st.dist, I := p0, IPlus := p1 }
      else
        let p2 ← computeAllDirsM IntervalList.empty (computePlus2M e e' st) C.dirList
        if C.dirList.any (fun c ↦ !(p1 c).list.isEmpty) then
          pure { dist := st.dist + 1, I := p1, IPlus := p2 }
        else
          pure {
            dist := st.dist + 2
            I := p2
            IPlus := fun _ ↦ IntervalList.singleton (SubInterval.full e'.len_nonneg) }) := by rfl

/-- Prefix Stage I table for segments `0, 1, ..., k`. -/
public noncomputable def runStagePrefixM {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) :
    (k : ℕ) → (hk : k ≤ n + 1) →
      TimeM ℕ ((i : Fin (k + 1)) → LayerState C (inst.extSeg ⟨i.1, by omega⟩).len)
  | 0, _ => do
    TimeM.tick (C.card + 1)
    pure fun i ↦ castLayerState (by congr 2; ext; dsimp; omega) (initLayer0 inst)
  | k + 1, hk => do
    let prev ← runStagePrefixM inst k (by omega)
    let cur := prev ⟨k, Nat.lt_succ_self k⟩
    let next ← stepStageIM (inst.extSeg ⟨k, by omega⟩) (inst.extSeg ⟨k + 1, by omega⟩) cur
    pure fun i ↦
      if hi : i.1 ≤ k then
        prev ⟨i.1, Nat.lt_succ_of_le hi⟩
      else
        castLayerState (by congr 2; ext; dsimp; omega) next

/-- Zero-step unfolding equation for `runStagePrefixM`. -/
public theorem runStagePrefixM_zero_eq {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hk : 0 ≤ n + 1) :
    runStagePrefixM inst 0 hk = (do
      TimeM.tick (C.card + 1)
      pure fun i ↦ castLayerState (by congr 2; ext; dsimp; omega) (initLayer0 inst)) := by rfl

/-- Successor-step unfolding equation for `runStagePrefixM`. -/
public theorem runStagePrefixM_succ_eq {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (k : ℕ) (hk : k + 1 ≤ n + 1) :
    runStagePrefixM inst (k + 1) hk = (do
      let prev ← runStagePrefixM inst k (by omega)
      let cur := prev ⟨k, Nat.lt_succ_self k⟩
      let next ← stepStageIM (inst.extSeg ⟨k, by omega⟩) (inst.extSeg ⟨k + 1, by omega⟩) cur
      pure fun i ↦
        if hi : i.1 ≤ k then
          prev ⟨i.1, Nat.lt_succ_of_le hi⟩
        else
          castLayerState (by congr 2; ext; dsimp; omega) next) := by rfl

/-- Index `0` of `runStagePrefixM` always equals `initLayer0 inst`. -/
public theorem runStagePrefixM_ret_zero {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (k : ℕ) (hk : k ≤ n + 1) :
    (runStagePrefixM inst k hk).ret ⟨0, Nat.zero_lt_succ k⟩ = initLayer0 inst := by
  induction k with
  | zero =>
    rw [runStagePrefixM_zero_eq]
    simp only [TimeM.ret_bind, TimeM.ret_pure, castLayerState_rfl]
  | succ k ih =>
    rw [runStagePrefixM_succ_eq]
    simp only [TimeM.ret_bind, TimeM.ret_pure, Nat.zero_le, ↓reduceDIte]
    exact ih (by omega)

/-- Full Stage I algorithm computing `(dist, I, IPlus)` for all `e_0, ..., e_{n+1}`. -/
public noncomputable def runStageIM {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) :
    TimeM ℕ ((i : Fin (n + 2)) → LayerState C (inst.extSeg i).len) :=
  runStagePrefixM inst (n + 1) le_rfl

/-- Unfolding equation for `runStageIM`. -/
public theorem runStageIM_eq {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) :
    runStageIM inst = runStagePrefixM inst (n + 1) le_rfl := by rfl

/-! ### Specifications of `+0`, `+1`, `+2` computations -/

/-- Exact union of `foldPlus1M` over `cs` and uniform tick bound under `Claim 3` accumulator
invariance. -/
private theorem foldPlus1M_spec {C : OrientationSet} {e e' : OrientedSegment C}
    (hdisj : Disjoint e.toSet e'.toSet) (st : LayerState C e.len)
    {c_j : Plane} (hcj : c_j ∈ C.dirs)
    (hL31 : ∀ c₁ ∈ C.dirs, ∀ c₂ ∈ C.dirs, c₁ ≠ c₂ →
      (st.I c₁).unionSet e ⊆ (st.IPlus c₂).unionSet e)
    (M : ℕ) (hM : ∀ c ∈ C.dirs, (st.I c).card ≤ M ∧ (st.IPlus c).card ≤ M)
    (done todo : List Plane)
    (hdone_sub : ∀ c ∈ done, c ∈ C.dirs ∧ c ≠ c_j ∧ c ≠ -c_j)
    (htodo_sub : ∀ c ∈ todo, c ∈ C.dirs)
    (acc : IntervalList e'.len)
    (hacc : acc.unionSet e' =
      (PT ((st.IPlus c_j).unionSet e) c_j ∪
       psi ((st.I (-c_j)).unionSet e) (-c_j) c_j ∪
       ⋃ c_a ∈ done, psi ((st.I c_a).unionSet e) c_a c_j) ∩ e'.toSet) :
    (foldPlus1M e e' st c_j acc todo).ret.unionSet e' =
      (PT ((st.IPlus c_j).unionSet e) c_j ∪
       psi ((st.I (-c_j)).unionSet e) (-c_j) c_j ∪
       ⋃ c_a ∈ done ++ todo.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))),
         psi ((st.I c_a).unionSet e) c_a c_j) ∩ e'.toSet ∧
    (foldPlus1M e e' st c_j acc todo).ret.card ≤ M + 2 ∧
    (foldPlus1M e e' st c_j acc todo).time ≤ todo.length * (8 * M + 10) := by
  -- Helper: any accumulator of this shape has `card ≤ M + 2` by Claim 3.
  have hbound : ∀ (ds : List Plane) (il : IntervalList e'.len),
      (∀ c ∈ ds, c ∈ C.dirs ∧ c ≠ c_j ∧ c ≠ -c_j) →
      il.unionSet e' =
        (PT ((st.IPlus c_j).unionSet e) c_j ∪
         psi ((st.I (-c_j)).unionSet e) (-c_j) c_j ∪
         ⋃ c_a ∈ ds, psi ((st.I c_a).unionSet e) c_a c_j) ∩ e'.toSet →
      il.card ≤ M + 2 := by
    intro ds il hds hil
    let A_list : List (Plane × SubInterval e.len) :=
      ds.flatMap fun c_a ↦ (st.I c_a).list.map fun a ↦ (c_a, a)
    have hL31_iv : ∀ c₁ ∈ C.dirs, c₁ ≠ c_j → ∀ a ∈ (st.I c₁).list,
        ∃ b ∈ (st.IPlus c_j).list, a.toSet e ⊆ b.toSet e := by
      intro c₁ hc1 hne a ha
      have hsub : a.toSet e ⊆ (st.IPlus c_j).unionSet e :=
        Set.Subset.trans (fun p hp ↦ (st.I c₁).mem_unionSet_iff e |>.2 ⟨a, ha, hp⟩)
          (hL31 c₁ hc1 c_j hcj hne)
      -- Use maximal-interval / single-interval containment from `IntervalOps`!
      have hex := (st.IPlus c_j).mem_list_iff_isMaxIntervalOn e
      -- Every `a ⊆ (st.IPlus c_j).unionSet e` lies inside one interval of `st.IPlus c_j`!
      -- Wait: let's prove this directly via `subset_of_mem_intervalList`!
      by_contra hno; push Not at hno
      -- `a.lo` belongs to some `b ∈ (st.IPlus c_j).list`:
      obtain ⟨b, hb, hblo⟩ := ((st.IPlus c_j).mem_unionSet_iff e).1
        (hsub (a.point_lo_mem_toSet e))
      have hb_max := (hex b).1 hb
      -- Check `a.hi ≤ b.hi` by contradiction: if `b.hi < a.hi`, a point just past `b.hi`?
      -- Construct `ivU = ⟨min a.lo b.lo, max a.hi b.hi⟩`, then `ivU.toSet ⊆ unionSet`!
      let ivU : SubInterval e.len :=
        ⟨min a.lo b.lo, max a.hi b.hi,
          le_min a.lo_nonneg b.lo_nonneg,
          le_trans (min_le_left _ _) (le_trans a.lo_le_hi (le_max_left _ _)),
          max_le a.hi_le b.hi_le⟩
      have hsub_u : ivU.toSet e ⊆ (st.IPlus c_j).unionSet e := by
        intro p hp
        obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := (ivU.mem_toSet_iff e).1 hp
        dsimp only [ivU] at ht1 ht2
        obtain ⟨t₀, ⟨hb1, hb2⟩, heq0⟩ := (b.mem_toSet_iff e).1 hblo
        have := e.point_injective heq0
        by_cases hta : a.lo ≤ t ∧ t ≤ a.hi
        · exact hsub ((a.mem_toSet_iff e).2 ⟨t, hta, rfl⟩)
        · exact ((st.IPlus c_j).mem_unionSet_iff e).2
            ⟨b, hb, (b.mem_toSet_iff e).2 ⟨t, ⟨by
              have hmin : min a.lo b.lo = b.lo := min_eq_right (by linarith)
              linarith,
              by
              rcases max_cases a.hi b.hi with ⟨hmax, _⟩ | ⟨hmax, _⟩
              · by_cases h1 : a.lo ≤ t
                · exact False.elim (hta ⟨h1, by linarith⟩)
                · linarith
              · linarith⟩, rfl⟩⟩
      have hble : b.toSet e ⊆ ivU.toSet e :=
        (SubInterval.toSet_subset_iff e b ivU).2 ⟨min_le_right _ _, le_max_right _ _⟩
      have heq_iv := ((ProblemInstance.isMaxIntervalOn_iff _ _).1 hb_max).2 ivU hsub_u hble
      have hlo_eq : min a.lo b.lo = b.lo := congrArg SubInterval.lo heq_iv
      have hhi_eq : max a.hi b.hi = b.hi := congrArg SubInterval.hi heq_iv
      exact hno b hb ((SubInterval.toSet_subset_iff e a b).2
        ⟨by linarith [min_le_left a.lo b.lo], by linarith [le_max_left a.hi b.hi]⟩)
    have hil_eq : il.unionSet e' =
        ((⋃ b ∈ (st.IPlus c_j).list, PT (b.toSet e) c_j) ∪
         (⋃ h ∈ (st.I (-c_j)).list, psi (h.toSet e) (-c_j) c_j) ∪
         (⋃ ca ∈ A_list, psi (ca.2.toSet e) ca.1 c_j)) ∩ e'.toSet := by
      rw [hil]
      congr 1
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, mem_PT_iff, mem_psi_iff,
        IntervalList.mem_unionSet_iff, List.mem_flatMap, List.mem_map, A_list, exists_prop]
      constructor
      · rintro ((⟨q, ⟨b, hb, hqb⟩, t, ht, hp⟩ | ⟨q, ⟨h, hh, hqh⟩, t₁, t₂, ht1, ht2, hp⟩) |
          ⟨c_a, hca, q, ⟨a, ha, hqa⟩, t₁, t₂, ht1, ht2, hp⟩)
        · exact Or.inl (Or.inl ⟨b, hb, q, hqb, t, ht, hp⟩)
        · exact Or.inl (Or.inr ⟨h, hh, q, hqh, t₁, t₂, ht1, ht2, hp⟩)
        · exact Or.inr ⟨(c_a, a), ⟨c_a, hca, a, ha, rfl⟩, q, hqa, t₁, t₂, ht1, ht2, hp⟩
      · rintro ((⟨b, hb, q, hqb, t, ht, hp⟩ | ⟨h, hh, q, hqh, t₁, t₂, ht1, ht2, hp⟩) |
          ⟨⟨c_a, a⟩, ⟨c_a', hca', a', ha', hpair⟩, q, hqa, t₁, t₂, ht1, ht2, hp⟩)
        · exact Or.inl (Or.inl ⟨q, ⟨b, hb, hqb⟩, t, ht, hp⟩)
        · exact Or.inl (Or.inr ⟨q, ⟨h, hh, hqh⟩, t₁, t₂, ht1, ht2, hp⟩)
        · cases hpair
          exact Or.inr ⟨c_a, hca', q, ⟨a, ha', hqa⟩, t₁, t₂, ht1, ht2, hp⟩
    have hc3 := claim3_intervalList_bound hdisj hcj (st.IPlus c_j).list (st.I (-c_j)).list A_list
      (fun h hh ↦ hL31_iv (-c_j) (C.neg_mem c_j hcj) (C.neg_ne_self_of_mem hcj) h hh)
      (fun ca hca ↦ by
        obtain ⟨c_a, hca_ds, hmem⟩ := List.mem_flatMap.1 hca
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
        obtain ⟨hc1, hne1, hne2⟩ := hds c_a hca_ds
        exact ⟨hc1, hne1, hne2, hL31_iv c_a hc1 hne1 a ha⟩)
      il hil_eq
    have hM1 := (hM (-c_j) (C.neg_mem c_j hcj)).1
    have hM2 := (hM c_j hcj).2
    change (st.I (-c_j)).list.length ≤ M at hM1
    change (st.IPlus c_j).list.length ≤ M at hM2
    omega
  induction todo generalizing done acc with
  | nil =>
    simp only [foldPlus1M, TimeM.ret_pure, TimeM.time_pure, List.filter_nil, List.append_nil,
      List.length_nil, zero_mul, le_refl, and_true]
    exact ⟨hacc, hbound done acc hdone_sub hacc⟩
  | cons c_a rest ih =>
    have hca_dir : c_a ∈ C.dirs := htodo_sub c_a List.mem_cons_self
    have hrest_sub : ∀ c ∈ rest, c ∈ C.dirs := fun c hc ↦ htodo_sub c (List.mem_cons_of_mem c_a hc)
    unfold foldPlus1M
    split_ifs with hskip
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have hih := ih done hdone_sub hrest_sub acc hacc
      have hfilt : (c_a :: rest).filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) =
          rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) := by
        rw [List.filter_cons, decide_eq_false (not_not.2 hskip)]; rfl
      rw [hfilt]
      have hmul : (rest.length + 1) * (8 * M + 10) =
          (8 * M + 10) + rest.length * (8 * M + 10) := by ring
      exact ⟨hih.1, hih.2.1, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons]
      have hne : c_a ≠ c_j ∧ c_a ≠ -c_j := not_or.1 hskip
      have hpsi := mapPsiListM_spec e e' (st.I c_a) hca_dir hcj
      let part := (mapPsiListM e e' (st.I c_a) c_a c_j).ret
      have hmrg := mergeSortedM_spec e' acc part
      let acc' := (mergeSortedM acc part).ret
      have hacc_card : acc.card ≤ M + 2 := hbound done acc hdone_sub hacc
      have hpart_card : part.card ≤ M := le_trans hpsi.2.1 (hM c_a hca_dir).1
      have hdone'_sub : ∀ c ∈ done ++ [c_a], c ∈ C.dirs ∧ c ≠ c_j ∧ c ≠ -c_j := by
        intro c hc
        rcases List.mem_append.1 hc with h1 | h2
        · exact hdone_sub c h1
        · rw [List.mem_singleton.1 h2]; exact ⟨hca_dir, hne.1, hne.2⟩
      have hacc' : acc'.unionSet e' =
          (PT ((st.IPlus c_j).unionSet e) c_j ∪
           psi ((st.I (-c_j)).unionSet e) (-c_j) c_j ∪
           ⋃ c ∈ done ++ [c_a], psi ((st.I c).unionSet e) c c_j) ∩ e'.toSet := by
        rw [hmrg.1, hacc, hpsi.1]
        ext p
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, List.mem_append,
          List.mem_singleton, exists_prop]
        constructor
        · rintro (⟨h1 | ⟨c, hc, hpc⟩, hpe'⟩ | ⟨hp, hpe'⟩)
          · exact ⟨Or.inl h1, hpe'⟩
          · exact ⟨Or.inr ⟨c, Or.inl hc, hpc⟩, hpe'⟩
          · exact ⟨Or.inr ⟨c_a, Or.inr rfl, hp⟩, hpe'⟩
        · rintro ⟨h1 | ⟨c, hc | rfl, hpc⟩, hpe'⟩
          · exact Or.inl ⟨Or.inl h1, hpe'⟩
          · exact Or.inl ⟨Or.inr ⟨c, hc, hpc⟩, hpe'⟩
          · exact Or.inr ⟨hpc, hpe'⟩
      have hih := ih (done ++ [c_a]) hdone'_sub hrest_sub acc' hacc'
      have hfilt : (c_a :: rest).filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) =
          c_a :: rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) := by
        rw [List.filter_cons, decide_eq_true hskip]; rfl
      have happ_eq : done ++ c_a :: rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) =
          (done ++ [c_a]) ++ rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) := by
        simp [List.append_assoc]
      rw [hfilt, happ_eq]
      refine ⟨hih.1, hih.2.1, ?_⟩
      have ht_psi := hpsi.2.2
      have hM_ca := (hM c_a hca_dir).1
      have ht_mrg := hmrg.2
      have ht_ih := hih.2.2
      change (mapPsiListM e e' (st.I c_a) c_a c_j).time ≤ 4 * (st.I c_a).list.length + 4 at ht_psi
      change (st.I c_a).list.length ≤ M at hM_ca
      change acc.list.length ≤ M + 2 at hacc_card
      change part.list.length ≤ M at hpart_card
      change (mergeSortedM acc part).time = 2 * (acc.list.length + part.list.length) + 2 at ht_mrg
      dsimp only [part, acc'] at ht_mrg ht_ih hpart_card
      have hmul : (rest.length + 1) * (8 * M + 10) =
          (8 * M + 10) + rest.length * (8 * M + 10) := by ring
      omega

/-- Full specification of `computePlus1M`: exact `+1` union, cardinality `≤ M + 2`, and
`O(|C| * M)` tick bound. -/
public theorem computePlus1M_spec {C : OrientationSet} {e e' : OrientedSegment C}
    (hdisj : Disjoint e.toSet e'.toSet) (st : LayerState C e.len)
    {c_j : Plane} (hcj : c_j ∈ C.dirs)
    (hL31 : ∀ c₁ ∈ C.dirs, ∀ c₂ ∈ C.dirs, c₁ ≠ c₂ →
      (st.I c₁).unionSet e ⊆ (st.IPlus c₂).unionSet e)
    (M : ℕ) (hM : ∀ c ∈ C.dirs, (st.I c).card ≤ M ∧ (st.IPlus c).card ≤ M) :
    (computePlus1M e e' st c_j).ret.unionSet e' =
      (PT ((st.IPlus c_j).unionSet e) c_j ∪
       ⋃ c_a ∈ C.dirs, if c_a = c_j then ∅ else psi ((st.I c_a).unionSet e) c_a c_j) ∩ e'.toSet ∧
    (computePlus1M e e' st c_j).ret.card ≤ M + 2 ∧
    (computePlus1M e e' st c_j).time ≤ (C.card + 2) * (8 * M + 10) := by
  have hbase := mapPtListM_spec e e' (st.IPlus c_j) hcj
  have hopp := mapPsiListM_spec e e' (st.I (-c_j)) (C.neg_mem c_j hcj) hcj
  let b := (mapPtListM e e' (st.IPlus c_j) c_j).ret
  let o := (mapPsiListM e e' (st.I (-c_j)) (-c_j) c_j).ret
  have hmrg := mergeSortedM_spec e' b o
  let init := (mergeSortedM b o).ret
  have hinit : init.unionSet e' =
      (PT ((st.IPlus c_j).unionSet e) c_j ∪
       psi ((st.I (-c_j)).unionSet e) (-c_j) c_j ∪
       ⋃ c_a ∈ ([] : List Plane), psi ((st.I c_a).unionSet e) c_a c_j) ∩ e'.toSet := by
    rw [hmrg.1, hbase.1, hopp.1]
    ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, List.not_mem_nil,
      IsEmpty.exists_iff, exists_false, or_false]; tauto
  have hfold := foldPlus1M_spec hdisj st hcj hL31 M hM [] C.dirList (by simp)
    (fun c hc ↦ C.mem_dirList_iff.1 hc) init hinit
  unfold computePlus1M
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨?_, hfold.2.1, ?_⟩
  · rw [hfold.1]
    congr 1
    ext p
    simp only [Set.mem_union, Set.mem_iUnion, List.nil_append, List.mem_filter,
      C.mem_dirList_iff, decide_eq_true_eq, exists_prop]
    constructor
    · rintro ((hpt | hopp') | ⟨c_a, ⟨hca, hne⟩, hp⟩)
      · exact Or.inl hpt
      · refine Or.inr ⟨-c_j, C.neg_mem c_j hcj, ?_⟩
        simp only [C.neg_ne_self_of_mem hcj, ↓reduceIte]; exact hopp'
      · refine Or.inr ⟨c_a, hca, ?_⟩
        simp only [(not_or.1 hne).1, ↓reduceIte]; exact hp
    · rintro (hpt | ⟨c_a, hca, hp⟩)
      · exact Or.inl (Or.inl hpt)
      · by_cases h1 : c_a = c_j
        · simp only [h1, ↓reduceIte, Set.mem_empty_iff_false] at hp
        · simp only [h1, ↓reduceIte] at hp
          by_cases h2 : c_a = -c_j
          · subst h2; exact Or.inl (Or.inr hp)
          · exact Or.inr ⟨c_a, ⟨hca, not_or.2 ⟨h1, h2⟩⟩, hp⟩
  · have hb_c : b.list.length ≤ M := le_trans hbase.2.1 (hM c_j hcj).2
    have ho_c : o.list.length ≤ M := le_trans hopp.2.1 (hM (-c_j) (C.neg_mem c_j hcj)).1
    have hb_t := hbase.2.2
    have ho_t := hopp.2.2
    have hm_t := hmrg.2
    have hf_t := hfold.2.2
    rw [C.dirList_length] at hf_t
    have hM1 := (hM c_j hcj).2
    have hM2 := (hM (-c_j) (C.neg_mem c_j hcj)).1
    change (st.IPlus c_j).list.length ≤ M at hM1
    change (st.I (-c_j)).list.length ≤ M at hM2
    change (mapPtListM e e' (st.IPlus c_j) c_j).time ≤ 4 * (st.IPlus c_j).list.length + 4 at hb_t
    change (mapPsiListM e e' (st.I (-c_j)) (-c_j) c_j).time ≤
      4 * (st.I (-c_j)).list.length + 4 at ho_t
    change (mergeSortedM b o).time = 2 * (b.list.length + o.list.length) + 2 at hm_t
    dsimp only [b, o, init] at hm_t hf_t hb_c ho_c
    have hmul : (C.card + 2) * (8 * M + 10) =
        C.card * (8 * M + 10) + 2 * (8 * M + 10) := by ring
    omega

/-- Specification of `hasNonAdjNonempty`. -/
private theorem hasNonAdjNonempty_iff {C : OrientationSet} {L : ℝ} (st : LayerState C L)
    (c_j : Plane) (cs : List Plane) :
    hasNonAdjNonempty st c_j cs = true ↔
      ∃ c_a ∈ cs, (st.I c_a).list ≠ [] ∧ ¬ IsAdjDir C c_a c_j := by
  induction cs with
  | nil => simp [hasNonAdjNonempty]
  | cons c_a rest ih =>
    unfold hasNonAdjNonempty
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_false_iff_not] at h
      exact ⟨fun _ ↦ ⟨c_a, List.mem_cons_self, h.1, h.2⟩, fun _ ↦ rfl⟩
    · rw [ih]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_false_iff_not, not_and] at h
      constructor
      · rintro ⟨c, hc, hne, hna⟩; exact ⟨c, List.mem_cons_of_mem c_a hc, hne, hna⟩
      · rintro ⟨c, hc, hne, hna⟩
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact absurd hna (h hne)
        · exact ⟨c, hc', hne, hna⟩

/-- Specification of `findNonemptyDir`. -/
private theorem findNonemptyDir_spec {C : OrientationSet} {L : ℝ} (st : LayerState C L)
    (cs : List Plane) :
    (∀ c_a, findNonemptyDir st cs = some c_a → c_a ∈ cs ∧ (st.I c_a).list ≠ []) ∧
    (findNonemptyDir st cs = none → ∀ c_a ∈ cs, (st.I c_a).list = []) := by
  induction cs with
  | nil => simp [findNonemptyDir]
  | cons c_a rest ih =>
    unfold findNonemptyDir
    split_ifs with h
    · simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      refine ⟨fun c hc ↦ by cases hc; exact ⟨List.mem_cons_self, h⟩, fun h0 ↦ by cases h0⟩
    · simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at h
      refine ⟨fun c hc ↦ ⟨List.mem_cons_of_mem c_a (ih.1 c hc).1, (ih.1 c hc).2⟩,
        fun h0 c hc ↦ ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact h
      · exact ih.2 h0 c hc'

/-- Helper: `foldDeltaM` specification under Claim 4 invariant (`e.toSet ⊆ Δ_{c_a0}`). -/
private theorem foldDeltaM_spec {C : OrientationSet} {e e' : OrientedSegment C}
    (st : LayerState C e.len) {c_a0 c_j : Plane} (hca0 : c_a0 ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hadj0 : IsAdjDir C c_a0 c_j)
    (he_sub : e.toSet ⊆ deltaRegion C ((st.I c_a0).unionSet e) c_a0)
    (M : ℕ) (hM : ∀ c ∈ C.dirs, (st.I c).card ≤ M ∧ (st.IPlus c).card ≤ M)
    (done todo : List Plane)
    (hdone_sub : ∀ c ∈ done, c ∈ C.dirs)
    (htodo_sub : ∀ c ∈ todo, c ∈ C.dirs)
    (acc : IntervalList e'.len)
    (hacc : acc.unionSet e' =
      (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
       (⋃ c_d ∈ done, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
       psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet) :
    (foldDeltaM e e' st acc todo).ret.unionSet e' =
      (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
       (⋃ c_d ∈ done ++ todo, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
       psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet ∧
    (foldDeltaM e e' st acc todo).ret.card ≤ M + 2 ∧
    (foldDeltaM e e' st acc todo).time ≤ todo.length * (18 * M + 20) := by
  have hbound : ∀ (ds : List Plane) (il : IntervalList e'.len),
      (∀ c ∈ ds, c ∈ C.dirs) →
      il.unionSet e' =
        (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
         (⋃ c_d ∈ ds, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
         psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet →
      il.card ≤ M + 2 := by
    intro ds il hds hil
    let D_list : List (Plane × SubInterval e.len) :=
      ds.flatMap fun c_d ↦ (st.I c_d).list.map fun a ↦ (c_d, a)
    have hil_eq : il.unionSet e' =
        (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
         (⋃ d ∈ D_list, deltaRegion C (d.2.toSet e) d.1) ∪
         (⋃ cb ∈ ([] : List (Plane × SubInterval e.len)), psi (cb.2.toSet e) cb.1 c_j) ∪
         (⋃ h ∈ (st.IPlus (-c_j)).list, psi (h.toSet e) (-c_j) c_j)) ∩ e'.toSet := by
      rw [hil]; congr 1; ext p
      simp only [Set.mem_union, Set.mem_iUnion, List.not_mem_nil, false_and, exists_false,
        or_false, mem_deltaRegion_iff, mem_psi_iff, IntervalList.mem_unionSet_iff,
        List.mem_flatMap, List.mem_map, D_list, exists_prop]
      constructor
      · rintro ((h0 | ⟨c_d, hcd, (⟨q, ⟨a, ha, hqa⟩, t1, t2, ht1, ht2, hp⟩ |
            ⟨q, ⟨a, ha, hqa⟩, t1, t2, ht1, ht2, hp⟩)⟩) |
          ⟨q, ⟨h, hh, hqh⟩, t1, t2, ht1, ht2, hp⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨(c_d, a), ⟨c_d, hcd, a, ha, rfl⟩,
            Or.inl ⟨q, hqa, t1, t2, ht1, ht2, hp⟩⟩)
        · exact Or.inl (Or.inr ⟨(c_d, a), ⟨c_d, hcd, a, ha, rfl⟩,
            Or.inr ⟨q, hqa, t1, t2, ht1, ht2, hp⟩⟩)
        · exact Or.inr ⟨h, hh, q, hqh, t1, t2, ht1, ht2, hp⟩
      · rintro ((h0 | ⟨⟨c_d, a⟩, ⟨c_d', hcd', a', ha', hpair⟩, hp⟩) |
          ⟨h, hh, q, hqh, t1, t2, ht1, ht2, hp⟩)
        · exact Or.inl (Or.inl h0)
        · cases hpair
          rcases hp with ⟨q, hqa, t1, t2, ht1, ht2, hp⟩ | ⟨q, hqa, t1, t2, ht1, ht2, hp⟩
          · exact Or.inl (Or.inr ⟨c_d, hcd', Or.inl ⟨q, ⟨a, ha', hqa⟩, t1, t2, ht1, ht2, hp⟩⟩)
          · exact Or.inl (Or.inr ⟨c_d, hcd', Or.inr ⟨q, ⟨a, ha', hqa⟩, t1, t2, ht1, ht2, hp⟩⟩)
        · exact Or.inr ⟨q, ⟨h, hh, hqh⟩, t1, t2, ht1, ht2, hp⟩
    have hc4 := claim4_intervalList_bound hca0 hcj hadj0 he_sub D_list
      (fun d hd ↦ by
        obtain ⟨c_d, hcd, hmem⟩ := List.mem_flatMap.1 hd
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hmem
        exact hds c_d hcd)
      [] (by simp) (st.IPlus (-c_j)).list il hil_eq
    have hM1 := (hM (-c_j) (C.neg_mem c_j hcj)).2
    change (st.IPlus (-c_j)).list.length ≤ M at hM1
    omega
  induction todo generalizing done acc with
  | nil =>
    simp only [foldDeltaM, TimeM.ret_pure, TimeM.time_pure, List.append_nil, List.length_nil,
      zero_mul, le_refl, and_true]
    exact ⟨hacc, hbound done acc hdone_sub hacc⟩
  | cons c_d rest ih =>
    have hcd_dir : c_d ∈ C.dirs := htodo_sub c_d List.mem_cons_self
    have hrest_sub : ∀ c ∈ rest, c ∈ C.dirs := fun c hc ↦ htodo_sub c (List.mem_cons_of_mem c_d hc)
    have hdone'_sub : ∀ c ∈ done ++ [c_d], c ∈ C.dirs := fun c hc ↦ by
      rcases List.mem_append.1 hc with h1 | h2
      · exact hdone_sub c h1
      · rw [List.mem_singleton.1 h2]; exact hcd_dir
    unfold foldDeltaM
    split_ifs with hemp
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have hnil : (st.I c_d).list = [] := List.isEmpty_iff.1 hemp
      have hdel_emp : deltaRegion C ((st.I c_d).unionSet e) c_d = ∅ := by
        ext p; simp [deltaRegion_eq_union_halfPlanes hcd_dir, IntervalList.mem_unionSet_iff, hnil]
      have hacc' : acc.unionSet e' =
          (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
           (⋃ c ∈ done ++ [c_d], deltaRegion C ((st.I c).unionSet e) c) ∪
           psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet := by
        rw [hacc]; congr 1; ext p
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, List.mem_singleton, exists_prop]
        constructor
        · rintro ((h0 | ⟨c, hc, hp⟩) | h1)
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr ⟨c, Or.inl hc, hp⟩)
          · exact Or.inr h1
        · rintro ((h0 | ⟨c, hc | rfl, hp⟩) | h1)
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr ⟨c, hc, hp⟩)
          · rw [hdel_emp] at hp; exact False.elim hp
          · exact Or.inr h1
      have hih := ih (done ++ [c_d]) hdone'_sub hrest_sub acc hacc'
      have happ : done ++ c_d :: rest = (done ++ [c_d]) ++ rest := by simp [List.append_assoc]
      rw [happ]
      have hmul : (rest.length + 1) * (18 * M + 20) =
          (18 * M + 20) + rest.length * (18 * M + 20) := by ring
      exact ⟨hih.1, hih.2.1, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons]
      have hdel := deltaIntersectM_spec e e' (st.I c_d) hcd_dir
      let dpart := (deltaIntersectM e e' (st.I c_d) c_d).ret
      have hdpart_card : dpart.card ≤ 2 := by
        apply dpart.card_le_two_of_convex_compl e'
        intro x₁ x₂ x₃ hx1_0 hx12 hx23 hx3_L hx1 hx3 hx2
        have hnot1 : e'.point x₁ ∈ (deltaRegion C ((st.I c_d).unionSet e) c_d)ᶜ := fun h ↦
          hx1 (hdel.1.symm ▸ ⟨h, (e'.mem_toSet_iff).2 ⟨x₁, ⟨hx1_0, by linarith⟩, rfl⟩⟩)
        have hnot3 : e'.point x₃ ∈ (deltaRegion C ((st.I c_d).unionSet e) c_d)ᶜ := fun h ↦
          hx3 (hdel.1.symm ▸ ⟨h, (e'.mem_toSet_iff).2 ⟨x₃, ⟨by linarith, hx3_L⟩, rfl⟩⟩)
        have hdiff : 0 < x₃ - x₁ := by linarith
        have hpt : e'.point x₂ = ((x₃ - x₂) / (x₃ - x₁)) • e'.point x₁ +
            ((x₂ - x₁) / (x₃ - x₁)) • e'.point x₃ := by
          ext k; simp only [OrientedSegment.point_eq_add_smul, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          field_simp [ne_of_gt hdiff]; ring
        have hnot2 : e'.point x₂ ∈ (deltaRegion C ((st.I c_d).unionSet e) c_d)ᶜ := by
          rw [hpt]
          exact convex_compl_deltaRegion hcd_dir hnot1 hnot3
            (div_nonneg (by linarith) (le_of_lt hdiff))
            (div_nonneg (by linarith) (le_of_lt hdiff))
            (by rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hdiff)])
        exact hnot2 (hdel.1 ▸ hx2).1
      have hmrg := mergeSortedM_spec e' acc dpart
      let acc' := (mergeSortedM acc dpart).ret
      have hacc_card : acc.card ≤ M + 2 := hbound done acc hdone_sub hacc
      have hacc' : acc'.unionSet e' =
          (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
           (⋃ c ∈ done ++ [c_d], deltaRegion C ((st.I c).unionSet e) c) ∪
           psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet := by
        rw [hmrg.1, hacc, hdel.1]
        ext p
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, List.mem_append,
          List.mem_singleton, exists_prop]
        constructor
        · rintro (⟨(h0 | ⟨c, hc, hp⟩) | h1, hpe'⟩ | ⟨hp, hpe'⟩)
          · exact ⟨Or.inl (Or.inl h0), hpe'⟩
          · exact ⟨Or.inl (Or.inr ⟨c, Or.inl hc, hp⟩), hpe'⟩
          · exact ⟨Or.inr h1, hpe'⟩
          · exact ⟨Or.inl (Or.inr ⟨c_d, Or.inr rfl, hp⟩), hpe'⟩
        · rintro ⟨(h0 | ⟨c, hc | rfl, hp⟩) | h1, hpe'⟩
          · exact Or.inl ⟨Or.inl (Or.inl h0), hpe'⟩
          · exact Or.inl ⟨Or.inl (Or.inr ⟨c, hc, hp⟩), hpe'⟩
          · exact Or.inr ⟨hp, hpe'⟩
          · exact Or.inl ⟨Or.inr h1, hpe'⟩
      have hih := ih (done ++ [c_d]) hdone'_sub hrest_sub acc' hacc'
      have happ : done ++ c_d :: rest = (done ++ [c_d]) ++ rest := by simp [List.append_assoc]
      rw [happ]
      refine ⟨hih.1, hih.2.1, ?_⟩
      have ht_del := hdel.2
      have hM_cd := (hM c_d hcd_dir).1
      have ht_mrg := hmrg.2
      have ht_ih := hih.2.2
      change (deltaIntersectM e e' (st.I c_d) c_d).time ≤ 12 * (st.I c_d).list.length + 10 at ht_del
      change (st.I c_d).list.length ≤ M at hM_cd
      change acc.list.length ≤ M + 2 at hacc_card
      change dpart.list.length ≤ 2 at hdpart_card
      change (mergeSortedM acc dpart).time =
        2 * (acc.list.length + dpart.list.length) + 2 at ht_mrg
      dsimp only [dpart, acc'] at ht_mrg ht_ih hdpart_card
      have hmul : (rest.length + 1) * (18 * M + 20) =
          (18 * M + 20) + rest.length * (18 * M + 20) := by ring
      omega

/-- Helper: `foldPlus2PsiM` specification under Claim 4 invariant (`e.toSet ⊆ Δ_{c_a0}`). -/
private theorem foldPlus2PsiM_spec {C : OrientationSet} {e e' : OrientedSegment C}
    (st : LayerState C e.len) {c_a0 c_j : Plane} (hca0 : c_a0 ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hadj0 : IsAdjDir C c_a0 c_j)
    (he_sub : e.toSet ⊆ deltaRegion C ((st.I c_a0).unionSet e) c_a0)
    (M : ℕ) (hM : ∀ c ∈ C.dirs, (st.I c).card ≤ M ∧ (st.IPlus c).card ≤ M)
    (done todo : List Plane)
    (hdone_sub : ∀ c ∈ done, c ∈ C.dirs ∧ c ≠ c_j ∧ c ≠ -c_j)
    (htodo_sub : ∀ c ∈ todo, c ∈ C.dirs)
    (acc : IntervalList e'.len)
    (hacc : acc.unionSet e' =
      (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
       (⋃ c_d ∈ C.dirList, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
       (⋃ c_b ∈ done, psi ((st.IPlus c_b).unionSet e) c_b c_j) ∪
       psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet) :
    (foldPlus2PsiM e e' st c_j acc todo).ret.unionSet e' =
      (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
       (⋃ c_d ∈ C.dirList, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
       (⋃ c_b ∈ done ++ todo.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))),
         psi ((st.IPlus c_b).unionSet e) c_b c_j) ∪
       psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet ∧
    (foldPlus2PsiM e e' st c_j acc todo).ret.card ≤ M + 2 ∧
    (foldPlus2PsiM e e' st c_j acc todo).time ≤ todo.length * (8 * M + 10) := by
  have hbound : ∀ (ds : List Plane) (il : IntervalList e'.len),
      (∀ c ∈ ds, c ∈ C.dirs ∧ c ≠ c_j ∧ c ≠ -c_j) →
      il.unionSet e' =
        (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
         (⋃ c_d ∈ C.dirList, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
         (⋃ c_b ∈ ds, psi ((st.IPlus c_b).unionSet e) c_b c_j) ∪
         psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet →
      il.card ≤ M + 2 := by
    intro ds il hds hil
    let D_list : List (Plane × SubInterval e.len) :=
      C.dirList.flatMap fun c_d ↦ (st.I c_d).list.map fun a ↦ (c_d, a)
    let A_plus : List (Plane × SubInterval e.len) :=
      ds.flatMap fun c_b ↦ (st.IPlus c_b).list.map fun b ↦ (c_b, b)
    have hil_eq : il.unionSet e' =
        (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
         (⋃ d ∈ D_list, deltaRegion C (d.2.toSet e) d.1) ∪
         (⋃ cb ∈ A_plus, psi (cb.2.toSet e) cb.1 c_j) ∪
         (⋃ h ∈ (st.IPlus (-c_j)).list, psi (h.toSet e) (-c_j) c_j)) ∩ e'.toSet := by
      rw [hil]; congr 1; ext p
      simp only [Set.mem_union, Set.mem_iUnion, mem_deltaRegion_iff, mem_psi_iff,
        IntervalList.mem_unionSet_iff, List.mem_flatMap, List.mem_map, D_list, A_plus, exists_prop]
      constructor
      · rintro (((h0 | ⟨c_d, hcd, (⟨q, ⟨a, ha, hqa⟩, t1, t2, ht1, ht2, hp⟩ |
            ⟨q, ⟨a, ha, hqa⟩, t1, t2, ht1, ht2, hp⟩)⟩) |
          ⟨c_b, hcb, q, ⟨b, hb, hqb⟩, t1, t2, ht1, ht2, hp⟩) |
          ⟨q, ⟨h, hh, hqh⟩, t1, t2, ht1, ht2, hp⟩)
        · exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inl (Or.inr ⟨(c_d, a), ⟨c_d, hcd, a, ha, rfl⟩,
            Or.inl ⟨q, hqa, t1, t2, ht1, ht2, hp⟩⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨(c_d, a), ⟨c_d, hcd, a, ha, rfl⟩,
            Or.inr ⟨q, hqa, t1, t2, ht1, ht2, hp⟩⟩))
        · exact Or.inl (Or.inr ⟨(c_b, b), ⟨c_b, hcb, b, hb, rfl⟩, q, hqb, t1, t2, ht1, ht2, hp⟩)
        · exact Or.inr ⟨h, hh, q, hqh, t1, t2, ht1, ht2, hp⟩
      · rintro (((h0 | ⟨⟨c_d, a⟩, ⟨c_d', hcd', a', ha', hpair⟩, hp⟩) |
          ⟨⟨c_b, b⟩, ⟨c_b', hcb', b', hb', hpair⟩, q, hqb, t1, t2, ht1, ht2, hp⟩) |
          ⟨h, hh, q, hqh, t1, t2, ht1, ht2, hp⟩)
        · exact Or.inl (Or.inl (Or.inl h0))
        · cases hpair
          rcases hp with ⟨q, hqa, t1, t2, ht1, ht2, hp⟩ | ⟨q, hqa, t1, t2, ht1, ht2, hp⟩
          · exact Or.inl (Or.inl (Or.inr ⟨c_d, hcd',
              Or.inl ⟨q, ⟨a, ha', hqa⟩, t1, t2, ht1, ht2, hp⟩⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨c_d, hcd',
              Or.inr ⟨q, ⟨a, ha', hqa⟩, t1, t2, ht1, ht2, hp⟩⟩))
        · cases hpair
          exact Or.inl (Or.inr ⟨c_b, hcb', q, ⟨b, hb', hqb⟩, t1, t2, ht1, ht2, hp⟩)
        · exact Or.inr ⟨q, ⟨h, hh, hqh⟩, t1, t2, ht1, ht2, hp⟩
    have hc4 := claim4_intervalList_bound hca0 hcj hadj0 he_sub D_list
      (fun d hd ↦ by
        obtain ⟨c_d, hcd, hmem⟩ := List.mem_flatMap.1 hd
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hmem
        exact C.mem_dirList_iff.1 hcd)
      A_plus
      (fun cb hcb ↦ by
        obtain ⟨c_b, hcb', hmem⟩ := List.mem_flatMap.1 hcb
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hmem
        exact hds c_b hcb')
      (st.IPlus (-c_j)).list il hil_eq
    have hM1 := (hM (-c_j) (C.neg_mem c_j hcj)).2
    change (st.IPlus (-c_j)).list.length ≤ M at hM1
    omega
  induction todo generalizing done acc with
  | nil =>
    simp only [foldPlus2PsiM, TimeM.ret_pure, TimeM.time_pure, List.filter_nil, List.append_nil,
      List.length_nil, zero_mul, le_refl, and_true]
    exact ⟨hacc, hbound done acc hdone_sub hacc⟩
  | cons c_b rest ih =>
    have hcb_dir : c_b ∈ C.dirs := htodo_sub c_b List.mem_cons_self
    have hrest_sub : ∀ c ∈ rest, c ∈ C.dirs := fun c hc ↦ htodo_sub c (List.mem_cons_of_mem c_b hc)
    unfold foldPlus2PsiM
    split_ifs with hskip
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have hih := ih done hdone_sub hrest_sub acc hacc
      have hfilt : (c_b :: rest).filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) =
          rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) := by
        rw [List.filter_cons, decide_eq_false (not_not.2 hskip)]; rfl
      rw [hfilt]
      have hmul : (rest.length + 1) * (8 * M + 10) =
          (8 * M + 10) + rest.length * (8 * M + 10) := by ring
      exact ⟨hih.1, hih.2.1, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons]
      have hne : c_b ≠ c_j ∧ c_b ≠ -c_j := not_or.1 hskip
      have hpsi := mapPsiListM_spec e e' (st.IPlus c_b) hcb_dir hcj
      let part := (mapPsiListM e e' (st.IPlus c_b) c_b c_j).ret
      have hmrg := mergeSortedM_spec e' acc part
      let acc' := (mergeSortedM acc part).ret
      have hacc_card : acc.card ≤ M + 2 := hbound done acc hdone_sub hacc
      have hpart_card : part.card ≤ M := le_trans hpsi.2.1 (hM c_b hcb_dir).2
      have hdone'_sub : ∀ c ∈ done ++ [c_b], c ∈ C.dirs ∧ c ≠ c_j ∧ c ≠ -c_j := fun c hc ↦ by
        rcases List.mem_append.1 hc with h1 | h2
        · exact hdone_sub c h1
        · rw [List.mem_singleton.1 h2]; exact ⟨hcb_dir, hne.1, hne.2⟩
      have hacc' : acc'.unionSet e' =
          (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
           (⋃ c_d ∈ C.dirList, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
           (⋃ c ∈ done ++ [c_b], psi ((st.IPlus c).unionSet e) c c_j) ∪
           psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet := by
        rw [hmrg.1, hacc, hpsi.1]
        ext p
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, List.mem_append,
          List.mem_singleton, exists_prop]
        constructor
        · rintro (⟨((h0 | hD) | ⟨c, hc, hp⟩) | h1, hpe'⟩ | ⟨hp, hpe'⟩)
          · exact ⟨Or.inl (Or.inl (Or.inl h0)), hpe'⟩
          · exact ⟨Or.inl (Or.inl (Or.inr hD)), hpe'⟩
          · exact ⟨Or.inl (Or.inr ⟨c, Or.inl hc, hp⟩), hpe'⟩
          · exact ⟨Or.inr h1, hpe'⟩
          · exact ⟨Or.inl (Or.inr ⟨c_b, Or.inr rfl, hp⟩), hpe'⟩
        · rintro ⟨((h0 | hD) | ⟨c, hc | rfl, hp⟩) | h1, hpe'⟩
          · exact Or.inl ⟨Or.inl (Or.inl (Or.inl h0)), hpe'⟩
          · exact Or.inl ⟨Or.inl (Or.inl (Or.inr hD)), hpe'⟩
          · exact Or.inl ⟨Or.inl (Or.inr ⟨c, hc, hp⟩), hpe'⟩
          · exact Or.inr ⟨hp, hpe'⟩
          · exact Or.inl ⟨Or.inr h1, hpe'⟩
      have hih := ih (done ++ [c_b]) hdone'_sub hrest_sub acc' hacc'
      have hfilt : (c_b :: rest).filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) =
          c_b :: rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) := by
        rw [List.filter_cons, decide_eq_true hskip]; rfl
      have happ : done ++ c_b :: rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) =
          (done ++ [c_b]) ++ rest.filter (fun c ↦ decide (¬ (c = c_j ∨ c = -c_j))) := by
        simp [List.append_assoc]
      rw [hfilt, happ]
      refine ⟨hih.1, hih.2.1, ?_⟩
      have ht_psi := hpsi.2.2
      have hM_cb := (hM c_b hcb_dir).2
      have ht_mrg := hmrg.2
      have ht_ih := hih.2.2
      change (mapPsiListM e e' (st.IPlus c_b) c_b c_j).time ≤
        4 * (st.IPlus c_b).list.length + 4 at ht_psi
      change (st.IPlus c_b).list.length ≤ M at hM_cb
      change acc.list.length ≤ M + 2 at hacc_card
      change part.list.length ≤ M at hpart_card
      change (mergeSortedM acc part).time = 2 * (acc.list.length + part.list.length) + 2 at ht_mrg
      dsimp only [part, acc'] at ht_mrg ht_ih hpart_card
      have hmul : (rest.length + 1) * (8 * M + 10) =
          (8 * M + 10) + rest.length * (8 * M + 10) := by ring
      omega

/-- Full specification of `computePlus2M`: exact `+2` union (either full `e'` via Lemma 4.2 or
exact `Δ ∪ ψ(I^+)` union), cardinality `≤ M + 2`, and `O(|C| * M)` tick bound. -/
public theorem computePlus2M_spec {C : OrientationSet} {e e' : OrientedSegment C}
    (st : LayerState C e.len) {c_j : Plane} (hcj : c_j ∈ C.dirs)
    (hne : ∃ c ∈ C.dirs, (st.I c).list ≠ [])
    (hpar_full : ∀ c ∈ C.dirs, (c = e.dir ∨ c = -e.dir) → (st.I c).list ≠ [] →
      (st.I c).unionSet e = e.toSet)
    (M : ℕ) (hM : ∀ c ∈ C.dirs, (st.I c).card ≤ M ∧ (st.IPlus c).card ≤ M) :
    ((∃ c_a ∈ C.dirs, (st.I c_a).list ≠ [] ∧ ¬ IsAdjDir C c_a c_j) ∧
      (computePlus2M e e' st c_j).ret.unionSet e' = e'.toSet ∨
     (∀ c_a ∈ C.dirs, (st.I c_a).list ≠ [] → IsAdjDir C c_a c_j) ∧
      (computePlus2M e e' st c_j).ret.unionSet e' =
        ((⋃ c_d ∈ C.dirs, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
         (⋃ c_b ∈ C.dirs, if c_b = c_j then ∅ else psi ((st.IPlus c_b).unionSet e) c_b c_j)) ∩
          e'.toSet) ∧
    (computePlus2M e e' st c_j).ret.card ≤ M + 2 ∧
    (computePlus2M e e' st c_j).time ≤ (C.card + 2) * (26 * M + 32) := by
  unfold computePlus2M
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  by_cases htrig : hasNonAdjNonempty st c_j C.dirList = true
  · simp only [htrig, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero,
      IntervalList.singleton_unionSet, SubInterval.full_toSet, IntervalList.singleton_card]
    obtain ⟨c_a, hca_l, hca_ne, hna⟩ := (hasNonAdjNonempty_iff st c_j C.dirList).1 htrig
    refine ⟨Or.inl ⟨⟨c_a, C.mem_dirList_iff.1 hca_l, hca_ne, hna⟩, trivial⟩, by omega, ?_⟩
    have : (C.card + 2) * (26 * M + 32) ≥ 2 * C.card + 2 := by nlinarith
    omega
  · simp only [htrig, Bool.false_eq_true, ↓reduceIte]
    have hall_adj : ∀ c_a ∈ C.dirs, (st.I c_a).list ≠ [] → IsAdjDir C c_a c_j := by
      intro c_a hca hne_a
      by_contra hna
      exact htrig ((hasNonAdjNonempty_iff st c_j C.dirList).2
        ⟨c_a, C.mem_dirList_iff.2 hca, hne_a, hna⟩)
    cases hfind : findNonemptyDir st C.dirList with
    | none =>
      exfalso
      obtain ⟨c, hc, hne_c⟩ := hne
      exact hne_c ((findNonemptyDir_spec st C.dirList).2 hfind c (C.mem_dirList_iff.2 hc))
    | some c_a0 =>
      obtain ⟨hca0_l, hca0_ne⟩ := (findNonemptyDir_spec st C.dirList).1 c_a0 hfind
      have hca0 : c_a0 ∈ C.dirs := C.mem_dirList_iff.1 hca0_l
      have hadj0 : IsAdjDir C c_a0 c_j := hall_adj c_a0 hca0 hca0_ne
      have he_sub : e.toSet ⊆ deltaRegion C ((st.I c_a0).unionSet e) c_a0 := by
        by_cases hpar : c_a0 = e.dir ∨ c_a0 = -e.dir
        · rw [hpar_full c_a0 hca0 hpar hca0_ne]
          intro p hp
          exact (deltaRegion_eq_union_halfPlanes hca0).2 ⟨p, hp, Or.inl (by simp)⟩
        · have hne_set : ((st.I c_a0).unionSet e).Nonempty := by
            obtain ⟨iv, hiv⟩ := List.exists_mem_of_ne_nil _ hca0_ne
            exact ⟨e.point iv.lo, ((st.I c_a0).mem_unionSet_iff e).2
              ⟨iv, hiv, iv.point_lo_mem_toSet e⟩⟩
          exact seg_subset_deltaRegion_of_not_parallel hne_set ((st.I c_a0).unionSet_subset e)
            hca0 (fun h ↦ hpar (Or.inl h.symm))
            (fun h ↦ hpar (Or.inr (neg_eq_iff_eq_neg.1 h.symm)))
      have hinitD := deltaIntersectM_spec e e' (st.I c_a0) hca0
      have hopp := mapPsiListM_spec e e' (st.IPlus (-c_j)) (C.neg_mem c_j hcj) hcj
      let d0 := (deltaIntersectM e e' (st.I c_a0) c_a0).ret
      let o0 := (mapPsiListM e e' (st.IPlus (-c_j)) (-c_j) c_j).ret
      have hmrg0 := mergeSortedM_spec e' d0 o0
      let acc0 := (mergeSortedM d0 o0).ret
      have hacc0 : acc0.unionSet e' =
          (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
           (⋃ c_d ∈ ([] : List Plane), deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
           psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet := by
        rw [hmrg0.1, hinitD.1, hopp.1]
        ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, List.not_mem_nil,
          IsEmpty.exists_iff, exists_false, or_false]; tauto
      have hfoldD := foldDeltaM_spec st hca0 hcj hadj0 he_sub M hM [] C.dirList (by simp)
        (fun c hc ↦ C.mem_dirList_iff.1 hc) acc0 hacc0
      let acc1 := (foldDeltaM e e' st acc0 C.dirList).ret
      have hacc1 : acc1.unionSet e' =
          (deltaRegion C ((st.I c_a0).unionSet e) c_a0 ∪
           (⋃ c_d ∈ C.dirList, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
           (⋃ c_b ∈ ([] : List Plane), psi ((st.IPlus c_b).unionSet e) c_b c_j) ∪
           psi ((st.IPlus (-c_j)).unionSet e) (-c_j) c_j) ∩ e'.toSet := by
        rw [hfoldD.1]; congr 1; ext p
        simp only [Set.mem_union, Set.mem_iUnion, List.nil_append, List.not_mem_nil,
          IsEmpty.exists_iff, exists_false, or_false]
      have hfoldP := foldPlus2PsiM_spec st hca0 hcj hadj0 he_sub M hM [] C.dirList (by simp)
        (fun c hc ↦ C.mem_dirList_iff.1 hc) acc1 hacc1
      simp only [TimeM.ret_bind, TimeM.time_bind]
      refine ⟨Or.inr ⟨hall_adj, ?_⟩, hfoldP.2.1, ?_⟩
      · rw [hfoldP.1]; congr 1; ext p
        simp only [Set.mem_union, Set.mem_iUnion, List.nil_append, List.mem_filter,
          C.mem_dirList_iff, decide_eq_true_eq, exists_prop]
        constructor
        · rintro (((h0 | ⟨c_d, hcd, hp⟩) | ⟨c_b, ⟨hcb, hne_b⟩, hp⟩) | hopp')
          · exact Or.inl ⟨c_a0, hca0, h0⟩
          · exact Or.inl ⟨c_d, hcd, hp⟩
          · refine Or.inr ⟨c_b, hcb, ?_⟩
            simp only [(not_or.1 hne_b).1, ↓reduceIte]; exact hp
          · refine Or.inr ⟨-c_j, C.neg_mem c_j hcj, ?_⟩
            simp only [C.neg_ne_self_of_mem hcj, ↓reduceIte]; exact hopp'
        · rintro (⟨c_d, hcd, hp⟩ | ⟨c_b, hcb, hp⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨c_d, hcd, hp⟩))
          · by_cases h1 : c_b = c_j
            · simp only [h1, ↓reduceIte, Set.mem_empty_iff_false] at hp
            · simp only [h1, ↓reduceIte] at hp
              by_cases h2 : c_b = -c_j
              · subst h2; exact Or.inr hp
              · exact Or.inl (Or.inr ⟨c_b, ⟨hcb, not_or.2 ⟨h1, h2⟩⟩, hp⟩)
      · have hd0_card : d0.card ≤ 2 := by
          apply d0.card_le_two_of_convex_compl e'
          intro x₁ x₂ x₃ hx1_0 hx12 hx23 hx3_L hx1 hx3 hx2
          have hnot1 : e'.point x₁ ∈ (deltaRegion C ((st.I c_a0).unionSet e) c_a0)ᶜ := fun h ↦
            hx1 (hinitD.1.symm ▸ ⟨h, (e'.mem_toSet_iff).2 ⟨x₁, ⟨hx1_0, by linarith⟩, rfl⟩⟩)
          have hnot3 : e'.point x₃ ∈ (deltaRegion C ((st.I c_a0).unionSet e) c_a0)ᶜ := fun h ↦
            hx3 (hinitD.1.symm ▸ ⟨h, (e'.mem_toSet_iff).2 ⟨x₃, ⟨by linarith, hx3_L⟩, rfl⟩⟩)
          have hdiff : 0 < x₃ - x₁ := by linarith
          have hpt : e'.point x₂ = ((x₃ - x₂) / (x₃ - x₁)) • e'.point x₁ +
              ((x₂ - x₁) / (x₃ - x₁)) • e'.point x₃ := by
            ext k; simp only [OrientedSegment.point_eq_add_smul, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]
            field_simp [ne_of_gt hdiff]; ring
          have hnot2 : e'.point x₂ ∈ (deltaRegion C ((st.I c_a0).unionSet e) c_a0)ᶜ := by
            rw [hpt]
            exact convex_compl_deltaRegion hca0 hnot1 hnot3
              (div_nonneg (by linarith) (le_of_lt hdiff))
              (div_nonneg (by linarith) (le_of_lt hdiff))
              (by rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hdiff)])
          exact hnot2 (hinitD.1 ▸ hx2).1
        have ho0_card : o0.list.length ≤ M :=
          le_trans hopp.2.1 (hM (-c_j) (C.neg_mem c_j hcj)).2
        have htD0 := hinitD.2
        have htO0 := hopp.2.2
        have htM0 := hmrg0.2
        have htFD := hfoldD.2.2
        have htFP := hfoldP.2.2
        rw [C.dirList_length] at htFD htFP
        have hM1 := (hM c_a0 hca0).1
        have hM2 := (hM (-c_j) (C.neg_mem c_j hcj)).2
        change (st.I c_a0).list.length ≤ M at hM1
        change (st.IPlus (-c_j)).list.length ≤ M at hM2
        change d0.list.length ≤ 2 at hd0_card
        change (deltaIntersectM e e' (st.I c_a0) c_a0).time ≤
          12 * (st.I c_a0).list.length + 10 at htD0
        change (mapPsiListM e e' (st.IPlus (-c_j)) (-c_j) c_j).time ≤
          4 * (st.IPlus (-c_j)).list.length + 4 at htO0
        change (mergeSortedM d0 o0).time = 2 * (d0.list.length + o0.list.length) + 2 at htM0
        dsimp only [d0, o0, acc0, acc1] at hd0_card ho0_card htM0 htFD htFP
        have hmul : (C.card + 2) * (26 * M + 32) =
            C.card * (18 * M + 20) + C.card * (8 * M + 10) + 2 * C.card +
              2 * (26 * M + 32) := by ring
        omega

end Papers.arxiv_2302_06776
