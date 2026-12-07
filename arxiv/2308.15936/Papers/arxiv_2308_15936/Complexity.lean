module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Memory
public import CslibFrontier.DataStructure.PriorityQueue.Spec
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_15936.Algorithms
public import Papers.arxiv_2308_15936.Example
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propositions 2 and 3 (`prop:soft1`, `prop:soft2`): Grouped Priority Queues and Running Time

This module formalizes the grouped priority-queue data structure and running-time analyses in
Section 4 (`sec:algorithm`, `main.tex:883-944`) of Chamalee Wickrama Arachchi and Nikolaj Tatti,
*"Jaccard-constrained dense subgraph discovery"* (`arXiv:2308.15936`):

- `GroupedPQState`: concrete grouped-queue state backed by
  `Cslib.DataStructure.PriorityQueue.IndexedMinPQ.State`, maintaining per-group min-heaps keyed by
  induced degree, pairwise intersection/union sizes `|S_i ∩ S_j|` and `|S_i ∪ S_j|`, induced edge
  counts `|E_i(S_i)|`, and cached Jaccard gains `groupJaccardGain`.
- `GroupedPQState.selectInSnapshot_optimal`, `GroupedPQState.selectGlobal_optimal`, and
  `GroupedPQState.deleteVertex_inv`: exact correctness and invariant preservation of grouped-PQ
  selection and vertex deletion.
- Exact edge-peeling double-counting (`sum_inducedDeg_grdDeletionSteps`,
  `sum_inducedDeg_itrPassSteps`): total neighbor degree updates across all deletions equal
  `m = ∑_i |E_i|`.
- **Proposition 2 (`prop:soft1`, `main.tex:898-907`)**: `grd_runningTime_le`,
  `grd_runningTime_le_worstCase`, `grd_runningTime_isBigO`, and `grd_runningTime_isBigO_worstCase`
  instantiated with `BinaryHeap.Memory.opCost n` (`≤ 14 (log₂ n + 1)`).
- **Proposition 3 (`prop:soft2`, `main.tex:935-944`)**: `itrPass_runningTime_le`,
  `itrPass_runningTime_le_worstCase`, `itrPass_runningTime_isBigO`, and
  `itrPass_runningTime_isBigO_worstCase` for a single outer iteration of `Itr`.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.DataStructure.PriorityQueue
open Filter

/-! ### Grouped Priority-Queue Data Structure (`main.tex:883-895`) -/

/-- Computable deduplicated list of active membership-signature groups in snapshot `i`. -/
def activeGroupList {k n : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin k) : List (Fin k → Bool) :=
  (((List.finRange n).filter (· ∈ S i)).map (membershipSig S)).dedup

/-- Explicit formula for `activeGroupList`. -/
theorem activeGroupList_eq {k n : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin k) :
    activeGroupList S i = (((List.finRange n).filter (· ∈ S i)).map (membershipSig S)).dedup := by
  rfl

/-- `activeGroupList S i` has no duplicate signatures. -/
theorem activeGroupList_nodup {k n : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin k) :
    (activeGroupList S i).Nodup := by
  rw [activeGroupList_eq]
  exact List.nodup_dedup _

/-- Membership in `activeGroupList S i` matches `snapshotGroups S i`. -/
theorem mem_activeGroupList_iff {k n : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin k)
    (σ : Fin k → Bool) :
    σ ∈ activeGroupList S i ↔ σ ∈ snapshotGroups S i := by
  unfold activeGroupList
  rw [mem_snapshotGroups_iff]
  simp only [List.mem_dedup, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]

/-- Concrete grouped priority-queue state (`main.tex:884-895`) backed by
`Cslib.DataStructure.PriorityQueue.IndexedMinPQ.State`. -/
@[ext]
structure GroupedPQState (k n : ℕ) where
  /-- Current active subsets `S_1, …, S_k`. -/
  subsets : Fin k → Finset (Fin n)
  /-- Per-snapshot, per-group indexed min-priority queue keyed by induced degree. -/
  queues : Fin k → (Fin k → Bool) → IndexedMinPQ.State n
  /-- Maintained intersection sizes `|S_i ∩ S_j|`. -/
  interCard : Fin k → Fin k → ℕ
  /-- Maintained union sizes `|S_i ∪ S_j|`. -/
  unionCard : Fin k → Fin k → ℕ
  /-- Maintained induced edge counts `|E_i(S_i)|`. -/
  edgeCnt : Fin k → ℕ
  /-- Maintained per-group Jaccard gain `∑_{j ≠ i} (J(S_i \ {v}, S_j) - J(S_i, S_j))`. -/
  grpGain : Fin k → (Fin k → Bool) → ℚ

/-- Representation invariant for `GroupedPQState` on graph sequence `G`. -/
structure GroupedPQState.Inv {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (st : GroupedPQState k n) : Prop where
  /-- Each priority queue's domain equals the corresponding membership-signature group. -/
  queue_dom : ∀ i σ, IndexedMinPQ.dom (st.queues i σ) = groupMembers st.subsets i σ
  /-- Each queued vertex has priority key equal to its induced degree in `G_i[S_i]`. -/
  queue_key : ∀ i σ v, v ∈ groupMembers st.subsets i σ →
    st.queues i σ v = some (inducedDeg (G i) (st.subsets i) v)
  /-- Cached intersection cardinalities equal `|S_i ∩ S_j|`. -/
  inter_eq : ∀ i j, st.interCard i j = (st.subsets i ∩ st.subsets j).card
  /-- Cached union cardinalities equal `|S_i ∪ S_j|`. -/
  union_eq : ∀ i j, st.unionCard i j = (st.subsets i ∪ st.subsets j).card
  /-- Cached edge counts equal `|E_i(S_i)|`. -/
  edge_eq : ∀ i, st.edgeCnt i = inducedEdgeCount (G i) (st.subsets i)
  /-- Cached group Jaccard gains equal `groupJaccardGain` on every active group. -/
  gain_eq : ∀ i σ, σ ∈ snapshotGroups st.subsets i →
    st.grpGain i σ = groupJaccardGain st.subsets i σ

/-- Initialize `GroupedPQState` from a graph sequence `G` and initial subsets `S`. -/
def GroupedPQState.init {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) : GroupedPQState k n where
  subsets := S
  queues := fun i σ v =>
    if v ∈ groupMembers S i σ then some (inducedDeg (G i) (S i) v) else none
  interCard := fun i j => (S i ∩ S j).card
  unionCard := fun i j => (S i ∪ S j).card
  edgeCnt := fun i => inducedEdgeCount (G i) (S i)
  grpGain := fun i σ => groupJaccardGain S i σ

/-- Initial subsets of `GroupedPQState.init`. -/
theorem GroupedPQState.init_subsets {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) :
    (GroupedPQState.init G S).subsets = S := by
  rfl

/-- Initial queues of `GroupedPQState.init`. -/
theorem GroupedPQState.init_queues {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) :
    (GroupedPQState.init G S).queues = fun i σ v =>
      if v ∈ groupMembers S i σ then some (inducedDeg (G i) (S i) v) else none := by
  rfl

/-- `GroupedPQState.init` satisfies `GroupedPQState.Inv`. -/
theorem GroupedPQState.init_inv {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) :
    (GroupedPQState.init G S).Inv G where
  queue_dom := fun i σ => by
    ext v
    rw [IndexedMinPQ.mem_dom_iff]
    simp only [GroupedPQState.init]
    split_ifs with hv
    · exact ⟨fun _ => hv, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, h⟩ => by simp at h, fun h => False.elim (hv h)⟩
  queue_key := fun i σ v hv => by
    dsimp only [GroupedPQState.init] at hv ⊢
    simp [hv]
  inter_eq := fun _ _ => rfl
  union_eq := fun _ _ => rfl
  edge_eq := fun _ => rfl
  gain_eq := fun _ _ _ => rfl

/-- Evaluate the candidate score delta of the min-degree representative in group `(i, σ)`. -/
def GroupedPQState.groupBest {k n : ℕ} (st : GroupedPQState k n) (lam : ℚ)
    (i : Fin k) (σ : Fin k → Bool) : Option (Fin n × ℚ) :=
  match IndexedMinPQ.findMin (st.queues i σ) with
  | none => none
  | some (u, deg) =>
    some (u, candidateDelta (st.edgeCnt i) (st.subsets i).card deg lam (st.grpGain i σ))

/-- Explicit formula for `GroupedPQState.groupBest`. -/
theorem GroupedPQState.groupBest_eq {k n : ℕ} (st : GroupedPQState k n) (lam : ℚ)
    (i : Fin k) (σ : Fin k → Bool) :
    st.groupBest lam i σ =
      match IndexedMinPQ.findMin (st.queues i σ) with
      | none => none
      | some (u, deg) =>
        some (u, candidateDelta (st.edgeCnt i) (st.subsets i).card deg lam (st.grpGain i σ)) :=
  by rfl

/-- Select the optimal vertex to delete from snapshot `i` by querying `IndexedMinPQ.findMin`
once per active group `σ ∈ activeGroupList st.subsets i` (`main.tex:894, 932`). -/
def GroupedPQState.selectInSnapshot {k n : ℕ} (st : GroupedPQState k n) (lam : ℚ)
    (i : Fin k) : Option (Fin n × ℚ) :=
  (activeGroupList st.subsets i).foldl (fun acc σ =>
    match st.groupBest lam i σ with
    | none => acc
    | some (u, δ) =>
      match acc with
      | none => some (u, δ)
      | some (ub, δb) => if δb < δ then some (u, δ) else some (ub, δb)) none

/-- Explicit formula for `GroupedPQState.selectInSnapshot`. -/
theorem GroupedPQState.selectInSnapshot_eq {k n : ℕ} (st : GroupedPQState k n) (lam : ℚ)
    (i : Fin k) :
    st.selectInSnapshot lam i =
      (activeGroupList st.subsets i).foldl (fun acc σ =>
        match st.groupBest lam i σ with
        | none => acc
        | some (u, δ) =>
          match acc with
          | none => some (u, δ)
          | some (ub, δb) => if δb < δ then some (u, δ) else some (ub, δb)) none := by rfl

/-- Select the globally optimal `(i, u)` pair across all snapshots and active groups
(`main.tex:894, 910`). -/
def GroupedPQState.selectGlobal {k n : ℕ} (st : GroupedPQState k n) (lam : ℚ) :
    Option ((Fin k × Fin n) × ℚ) :=
  (List.finRange k).foldl (fun acc i =>
    match st.selectInSnapshot lam i with
    | none => acc
    | some (u, δ) =>
      match acc with
      | none => some ((i, u), δ)
      | some (pb, δb) => if δb < δ then some ((i, u), δ) else some (pb, δb)) none

/-- Explicit formula for `GroupedPQState.selectGlobal`. -/
theorem GroupedPQState.selectGlobal_eq {k n : ℕ} (st : GroupedPQState k n) (lam : ℚ) :
    st.selectGlobal lam =
      (List.finRange k).foldl (fun acc i =>
        match st.selectInSnapshot lam i with
        | none => acc
        | some (u, δ) =>
          match acc with
          | none => some ((i, u), δ)
          | some (pb, δb) => if δb < δ then some ((i, u), δ) else some (pb, δb)) none :=
  by rfl

private theorem groupBest_spec {k n : ℕ} {G : Fin k → SimpleGraph (Fin n)}
    [∀ i, DecidableRel (G i).Adj] {st : GroupedPQState k n} (hinv : st.Inv G) (lam : ℚ)
    {i : Fin k} {σ : Fin k → Bool} (hσ : σ ∈ snapshotGroups st.subsets i) :
    ∃ u δ, st.groupBest lam i σ = some (u, δ) ∧
      u ∈ groupMembers st.subsets i σ ∧
      δ = jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam -
        jwdsScoreRat G st.subsets lam ∧
      ∀ v ∈ groupMembers st.subsets i σ,
        jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase v)) lam ≤
          jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam := by
  have hdom_ne : IndexedMinPQ.dom (st.queues i σ) ≠ ∅ := by
    rw [hinv.queue_dom i σ]
    obtain ⟨w, hwS, hwσ⟩ := (mem_snapshotGroups_iff _ _ _).mp hσ
    exact Finset.Nonempty.ne_empty ⟨w, (mem_groupMembers_iff _ _ _ _).mpr ⟨hwS, hwσ⟩⟩
  have hfm_ne : IndexedMinPQ.findMin (st.queues i σ) ≠ none := by
    intro h; exact hdom_ne (IndexedMinPQ.findMin_eq_none_iff.mp h)
  obtain ⟨⟨u, d⟩, hfm⟩ := Option.ne_none_iff_exists'.mp hfm_ne
  have hu_mem : u ∈ groupMembers st.subsets i σ := by
    rw [← hinv.queue_dom i σ]
    exact IndexedMinPQ.findMin_mem_dom hfm
  have hu_key : st.queues i σ u = some d := IndexedMinPQ.findMin_eq_some_state hfm
  have hd_eq : d = inducedDeg (G i) (st.subsets i) u := by
    have h2 := hinv.queue_key i σ u hu_mem
    rw [hu_key] at h2
    exact Option.some.inj h2
  have huS : u ∈ st.subsets i := ((mem_groupMembers_iff _ _ _ _).mp hu_mem).1
  have huσ : membershipSig st.subsets u = σ := ((mem_groupMembers_iff _ _ _ _).mp hu_mem).2
  refine ⟨u, candidateDelta (st.edgeCnt i) (st.subsets i).card d lam (st.grpGain i σ),
    by simp [GroupedPQState.groupBest, hfm], hu_mem, ?_, ?_⟩
  · rw [hinv.edge_eq i, hd_eq, hinv.gain_eq i σ hσ, ← huσ]
    exact (jwdsScoreRat_erase_sub_eq_candidateDelta G st.subsets lam i huS).symm
  · intro v hv
    have hvS : v ∈ st.subsets i := ((mem_groupMembers_iff _ _ _ _).mp hv).1
    have hvσ : membershipSig st.subsets v = σ := ((mem_groupMembers_iff _ _ _ _).mp hv).2
    have hkey_v := hinv.queue_key i σ v hv
    have hdeg_le : inducedDeg (G i) (st.subsets i) u ≤ inducedDeg (G i) (st.subsets i) v := by
      rw [← hd_eq]
      exact IndexedMinPQ.findMin_key_le hfm hkey_v
    exact jwdsScoreRat_erase_ge_of_sig_eq G st.subsets lam i huS hvS (huσ.trans hvσ.symm) hdeg_le

private theorem foldl_selectInSnapshot_spec {k n : ℕ} {G : Fin k → SimpleGraph (Fin n)}
    [∀ i, DecidableRel (G i).Adj] {st : GroupedPQState k n} (hinv : st.Inv G) (lam : ℚ)
    (i : Fin k) (l : List (Fin k → Bool)) (hl : ∀ σ ∈ l, σ ∈ snapshotGroups st.subsets i)
    (init : Option (Fin n × ℚ))
    (hinit : ∀ u δ, init = some (u, δ) → u ∈ st.subsets i ∧
      δ = jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam -
        jwdsScoreRat G st.subsets lam) :
    let res := l.foldl (fun acc σ =>
      match st.groupBest lam i σ with
      | none => acc
      | some (u, δ) =>
        match acc with
        | none => some (u, δ)
        | some (ub, δb) => if δb < δ then some (u, δ) else some (ub, δb)) init
    (∀ u δ, res = some (u, δ) → u ∈ st.subsets i ∧
      δ = jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam -
        jwdsScoreRat G st.subsets lam) ∧
      (∀ u δ, res = some (u, δ) → ∀ σ ∈ l, ∀ v ∈ groupMembers st.subsets i σ,
        jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase v)) lam ≤
          jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam) ∧
      (∀ u₀ δ₀, init = some (u₀, δ₀) → ∃ u δ, res = some (u, δ) ∧ δ₀ ≤ δ) ∧
      (l ≠ [] → res.isSome) := by
  induction l generalizing init with
  | nil =>
    refine ⟨hinit, fun _ _ _ _ h => False.elim (List.not_mem_nil h),
      fun u₀ δ₀ h0 => ⟨u₀, δ₀, h0, le_rfl⟩, fun h => False.elim (h rfl)⟩
  | cons σ t ih =>
    simp only [List.foldl_cons]
    have hσ : σ ∈ snapshotGroups st.subsets i := hl σ List.mem_cons_self
    have ht : ∀ τ ∈ t, τ ∈ snapshotGroups st.subsets i :=
      fun τ hτ => hl τ (List.mem_cons_of_mem σ hτ)
    obtain ⟨u, δ, hgb, humem, hδ, hopt⟩ := groupBest_spec hinv lam hσ
    have huS : u ∈ st.subsets i := ((mem_groupMembers_iff _ _ _ _).mp humem).1
    rw [hgb]
    cases hinit_eq : init with
    | none =>
      have ⟨h1, h2, h3, _⟩ := ih ht (some (u, δ)) (fun u' δ' heq => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq); exact ⟨huS, hδ⟩)
      obtain ⟨ur, δr, hres, hle⟩ := h3 u δ rfl
      refine ⟨h1, fun u' δ' hres' τ hτ v hv => ?_, fun _ _ h => by simp at h,
        fun _ => by simp [hres]⟩
      rcases List.mem_cons.mp hτ with rfl | hτt
      · rw [hres] at hres'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
        have hδr := (h1 ur δr hres).2
        have hvle := hopt v hv
        linarith
      · exact h2 u' δ' hres' τ hτt v hv
    | some p₀ =>
      rcases p₀ with ⟨u₀, δ₀⟩
      have hp₀ := hinit u₀ δ₀ hinit_eq
      dsimp only
      split_ifs with hlt
      · have ⟨h1, h2, h3, _⟩ := ih ht (some (u, δ)) (fun u' δ' heq => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq); exact ⟨huS, hδ⟩)
        obtain ⟨ur, δr, hres, hle⟩ := h3 u δ rfl
        refine ⟨h1, fun u' δ' hres' τ hτ v hv => ?_,
          fun u₁ δ₁ h1eq => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1eq)
            exact ⟨ur, δr, hres, hlt.le.trans hle⟩,
          fun _ => by simp [hres]⟩
        rcases List.mem_cons.mp hτ with rfl | hτt
        · rw [hres] at hres'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
          have hδr := (h1 ur δr hres).2
          have hvle := hopt v hv
          linarith
        · exact h2 u' δ' hres' τ hτt v hv
      · have ⟨h1, h2, h3, _⟩ := ih ht (some (u₀, δ₀)) (fun u' δ' heq => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq); exact hp₀)
        obtain ⟨ur, δr, hres, hle⟩ := h3 u₀ δ₀ rfl
        refine ⟨h1, fun u' δ' hres' τ hτ v hv => ?_,
          fun u₁ δ₁ h1eq => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1eq)
            exact ⟨ur, δr, hres, hle⟩,
          fun _ => by simp [hres]⟩
        rcases List.mem_cons.mp hτ with rfl | hτt
        · rw [hres] at hres'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
          have hδr := (h1 ur δr hres).2
          have hvle := hopt v hv
          linarith
        · exact h2 u' δ' hres' τ hτt v hv

/-- **Grouped-PQ single-snapshot optimality (`main.tex:890-895, 932`)**: under `st.Inv G`,
`selectInSnapshot` returns a vertex `u ∈ st.subsets i` achieving the exact same optimal score as
`bestVertexInSnapshot`. -/
theorem GroupedPQState.selectInSnapshot_optimal {k n : ℕ} {G : Fin k → SimpleGraph (Fin n)}
    [∀ i, DecidableRel (G i).Adj] {st : GroupedPQState k n} (hinv : st.Inv G) (lam : ℚ)
    (i : Fin k) (hne : (st.subsets i).Nonempty) :
    ∃ u δ, st.selectInSnapshot lam i = some (u, δ) ∧ u ∈ st.subsets i ∧
      δ = jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam -
        jwdsScoreRat G st.subsets lam ∧
      ∀ v ∈ st.subsets i,
        jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase v)) lam ≤
          jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam := by
  have hl : ∀ σ ∈ activeGroupList st.subsets i, σ ∈ snapshotGroups st.subsets i :=
    fun σ h => (mem_activeGroupList_iff st.subsets i σ).mp h
  have ⟨h1, h2, _, h4⟩ := foldl_selectInSnapshot_spec hinv lam i (activeGroupList st.subsets i) hl
    none (fun _ _ h => by simp at h)
  have hl_ne : activeGroupList st.subsets i ≠ [] := by
    obtain ⟨w, hw⟩ := hne
    intro hemp
    have hmem : membershipSig st.subsets w ∈ activeGroupList st.subsets i :=
      (mem_activeGroupList_iff st.subsets i _).mpr
        ((mem_snapshotGroups_iff _ _ _).mpr ⟨w, hw, rfl⟩)
    rw [hemp] at hmem
    simp at hmem
  obtain ⟨⟨u, δ⟩, hres⟩ := Option.isSome_iff_exists.mp (h4 hl_ne)
  obtain ⟨huS, hδ⟩ := h1 u δ hres
  refine ⟨u, δ, hres, huS, hδ, fun v hv => ?_⟩
  have hσ : membershipSig st.subsets v ∈ activeGroupList st.subsets i :=
    (mem_activeGroupList_iff st.subsets i _).mpr ((mem_snapshotGroups_iff _ _ _).mpr ⟨v, hv, rfl⟩)
  exact h2 u δ hres (membershipSig st.subsets v) hσ v
    ((mem_groupMembers_iff _ _ _ _).mpr ⟨hv, rfl⟩)

/-- **Grouped-PQ global optimality (`main.tex:894, 910`)**: under `st.Inv G`, `selectGlobal` returns
a pair `(i, u)` with `u ∈ st.subsets i` achieving the exact global maximum over all snapshots and
active vertices. -/
theorem GroupedPQState.selectGlobal_optimal {k n : ℕ} {G : Fin k → SimpleGraph (Fin n)}
    [∀ i, DecidableRel (G i).Adj] {st : GroupedPQState k n} (hinv : st.Inv G) (lam : ℚ)
    (hne : ∃ i : Fin k, (st.subsets i).Nonempty) :
    ∃ i u δ, st.selectGlobal lam = some ((i, u), δ) ∧ u ∈ st.subsets i ∧
      ∀ j : Fin k, ∀ v ∈ st.subsets j,
        jwdsScoreRat G (Function.update st.subsets j ((st.subsets j).erase v)) lam ≤
          jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam := by
  have hfold : ∀ (l : List (Fin k)) (init : Option ((Fin k × Fin n) × ℚ)),
      (∀ i u δ, init = some ((i, u), δ) → u ∈ st.subsets i ∧
        δ = jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam -
          jwdsScoreRat G st.subsets lam) →
      let res := l.foldl (fun acc i =>
        match st.selectInSnapshot lam i with
        | none => acc
        | some (u, δ) =>
          match acc with
          | none => some ((i, u), δ)
          | some (pb, δb) => if δb < δ then some ((i, u), δ) else some (pb, δb)) init
      (∀ i u δ, res = some ((i, u), δ) → u ∈ st.subsets i ∧
        δ = jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam -
          jwdsScoreRat G st.subsets lam) ∧
      (∀ i u δ, res = some ((i, u), δ) → ∀ j ∈ l, ∀ v ∈ st.subsets j,
        jwdsScoreRat G (Function.update st.subsets j ((st.subsets j).erase v)) lam ≤
          jwdsScoreRat G (Function.update st.subsets i ((st.subsets i).erase u)) lam) ∧
      (∀ i₀ u₀ δ₀, init = some ((i₀, u₀), δ₀) → ∃ i u δ, res = some ((i, u), δ) ∧ δ₀ ≤ δ) ∧
      ((∃ j ∈ l, (st.subsets j).Nonempty) → res.isSome) := by
    intro l
    induction l with
    | nil =>
      intro init hinit
      refine ⟨hinit, fun _ _ _ _ _ h => False.elim (List.not_mem_nil h),
        fun i₀ u₀ δ₀ h0 => ⟨i₀, u₀, δ₀, h0, le_rfl⟩,
        fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)⟩
    | cons j t ih =>
      intro init hinit
      simp only [List.foldl_cons]
      by_cases hjne : (st.subsets j).Nonempty
      · obtain ⟨u, δ, hsel, huS, hδ, hopt⟩ := st.selectInSnapshot_optimal hinv lam j hjne
        rw [hsel]
        cases hinit_eq : init with
        | none =>
          have ⟨h1, h2, h3, _⟩ := ih (some ((j, u), δ)) (fun i' u' δ' heq => by
            obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨huS, hδ⟩)
          obtain ⟨ir, ur, δr, hres, hle⟩ := h3 j u δ rfl
          refine ⟨h1, fun i' u' δ' hres' j' hj' v hv => ?_, fun _ _ _ h => by simp at h,
            fun _ => by simp [hres]⟩
          rcases List.mem_cons.mp hj' with rfl | hj't
          · rw [hres] at hres'
            obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            have hδr := (h1 ir ur δr hres).2
            have hvle := hopt v hv
            linarith
          · exact h2 i' u' δ' hres' j' hj't v hv
        | some p₀ =>
          rcases p₀ with ⟨⟨i₀, u₀⟩, δ₀⟩
          have hp₀ := hinit i₀ u₀ δ₀ hinit_eq
          dsimp only
          split_ifs with hlt
          · have ⟨h1, h2, h3, _⟩ := ih (some ((j, u), δ)) (fun i' u' δ' heq => by
              obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              exact ⟨huS, hδ⟩)
            obtain ⟨ir, ur, δr, hres, hle⟩ := h3 j u δ rfl
            refine ⟨h1, fun i' u' δ' hres' j' hj' v hv => ?_,
              fun i₁ u₁ δ₁ h1eq => by
                obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj h1eq)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                exact ⟨ir, ur, δr, hres, hlt.le.trans hle⟩,
              fun _ => by simp [hres]⟩
            rcases List.mem_cons.mp hj' with rfl | hj't
            · rw [hres] at hres'
              obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              have hδr := (h1 ir ur δr hres).2
              have hvle := hopt v hv
              linarith
            · exact h2 i' u' δ' hres' j' hj't v hv
          · have ⟨h1, h2, h3, _⟩ := ih (some ((i₀, u₀), δ₀)) (fun i' u' δ' heq => by
              obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              exact hp₀)
            obtain ⟨ir, ur, δr, hres, hle⟩ := h3 i₀ u₀ δ₀ rfl
            refine ⟨h1, fun i' u' δ' hres' j' hj' v hv => ?_,
              fun i₁ u₁ δ₁ h1eq => by
                obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj h1eq)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                exact ⟨ir, ur, δr, hres, hle⟩,
              fun _ => by simp [hres]⟩
            rcases List.mem_cons.mp hj' with rfl | hj't
            · rw [hres] at hres'
              obtain ⟨hp, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              have hδr := (h1 ir ur δr hres).2
              have hvle := hopt v hv
              linarith
            · exact h2 i' u' δ' hres' j' hj't v hv
      · have hnone : st.selectInSnapshot lam j = none := by
          have hemp : activeGroupList st.subsets j = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro σ hσ
            obtain ⟨w, hw, _⟩ :=
              (mem_snapshotGroups_iff _ _ _).mp ((mem_activeGroupList_iff st.subsets j σ).mp hσ)
            exact hjne ⟨w, hw⟩
          simp [GroupedPQState.selectInSnapshot, hemp]
        rw [hnone]
        have ⟨h1, h2, h3, h4⟩ := ih init hinit
        refine ⟨h1, fun i' u' δ' hres' j' hj' v hv => ?_, h3, ?_⟩
        · rcases List.mem_cons.mp hj' with rfl | hj't
          · exact False.elim (hjne ⟨v, hv⟩)
          · exact h2 i' u' δ' hres' j' hj't v hv
        · rintro ⟨j', hj', hne'⟩
          rcases List.mem_cons.mp hj' with rfl | hj't
          · exact False.elim (hjne hne')
          · exact h4 ⟨j', hj't, hne'⟩
  have ⟨h1, h2, _, h4⟩ := hfold (List.finRange k) none (fun _ _ _ h => by simp at h)
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨⟨⟨i, u⟩, δ⟩, hres⟩ :=
    Option.isSome_iff_exists.mp (h4 ⟨j₀, List.mem_finRange j₀, hj₀⟩)
  exact ⟨i, u, δ, hres, (h1 i u δ hres).1, fun j v hv => h2 i u δ hres j (List.mem_finRange j) v hv⟩

/-- Incremental state update when deleting vertex `u ∈ st.subsets i` from snapshot `i`
(`main.tex:913-923`): removes `u` from its queue, decrements neighbor keys in `S_i`, moves `u`
between signature queues in snapshots `j ≠ i` containing `u`, updates `|S_i ∩ S_j|`, `|S_i ∪ S_j|`,
`|E_i(S_i)|`, updates existing groups in `O(1)` per group (`j ≠ i`) or `O(k)` (`j = i`), and
initializes any newly created group for `u` in `O(k)`. -/
def GroupedPQState.deleteVertex {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (st : GroupedPQState k n) (i : Fin k) (u : Fin n) :
    GroupedPQState k n :=
  let S' := Function.update st.subsets i ((st.subsets i).erase u)
  let σOld := membershipSig st.subsets u
  let σNew := membershipSig S' u
  { subsets := S'
    queues := fun j σ v =>
      if j = i then
        if v = u then none
        else
          match st.queues i σ v with
          | none => none
          | some d => some (if (G i).Adj v u then d - 1 else d)
      else
        if v = u then
          if u ∈ st.subsets j then
            if σ = σNew then st.queues j σOld u else none
          else none
        else st.queues j σ v
    interCard := fun a b =>
      if a = i ∧ b = i then st.interCard i i - 1
      else if a = i then if u ∈ st.subsets b then st.interCard i b - 1 else st.interCard i b
      else if b = i then if u ∈ st.subsets a then st.interCard a i - 1 else st.interCard a i
      else st.interCard a b
    unionCard := fun a b =>
      if a = i ∧ b = i then st.unionCard i i - 1
      else if a = i then if u ∈ st.subsets b then st.unionCard i b else st.unionCard i b - 1
      else if b = i then if u ∈ st.subsets a then st.unionCard a i else st.unionCard a i - 1
      else st.unionCard a b
    edgeCnt := Function.update st.edgeCnt i (st.edgeCnt i - inducedDeg (G i) (st.subsets i) u)
    grpGain := fun j σ =>
      if j = i then groupJaccardGain S' i σ
      else if σ ∈ snapshotGroups st.subsets j then
        st.grpGain j σ +
          (jaccardAfterErase (S' j ∩ S' i).card (S' j ∪ S' i).card (σ i) -
            Cslib.Probability.jaccard (S' j) (S' i)) -
          (jaccardAfterErase (st.subsets j ∩ st.subsets i).card
            (st.subsets j ∪ st.subsets i).card (σ i) -
            Cslib.Probability.jaccard (st.subsets j) (st.subsets i))
      else groupJaccardGain S' j σ }

/-- Subsets updated by `GroupedPQState.deleteVertex`. -/
theorem GroupedPQState.deleteVertex_subsets {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (st : GroupedPQState k n) (i : Fin k) (u : Fin n) :
    (st.deleteVertex G i u).subsets = Function.update st.subsets i ((st.subsets i).erase u) :=
  by rfl

/-- Queues updated by `GroupedPQState.deleteVertex`. -/
theorem GroupedPQState.deleteVertex_queues {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (st : GroupedPQState k n) (i : Fin k) (u : Fin n) :
    (st.deleteVertex G i u).queues = fun j σ v =>
      let S' := Function.update st.subsets i ((st.subsets i).erase u)
      let σOld := membershipSig st.subsets u
      let σNew := membershipSig S' u
      if j = i then
        if v = u then none
        else
          match st.queues i σ v with
          | none => none
          | some d => some (if (G i).Adj v u then d - 1 else d)
      else
        if v = u then
          if u ∈ st.subsets j then
            if σ = σNew then st.queues j σOld u else none
          else none
        else st.queues j σ v := by
  rfl

/-- `GroupedPQState.deleteVertex` preserves the full `GroupedPQState.Inv` invariant. -/
theorem GroupedPQState.deleteVertex_inv {k n : ℕ} {G : Fin k → SimpleGraph (Fin n)}
    [∀ i, DecidableRel (G i).Adj] {st : GroupedPQState k n} (hinv : st.Inv G)
    {i : Fin k} {u : Fin n} (hu : u ∈ st.subsets i) :
    (st.deleteVertex G i u).Inv G := by
  let S' := Function.update st.subsets i ((st.subsets i).erase u)
  have hnot_dom : ∀ j σ v, v ∉ groupMembers st.subsets j σ → st.queues j σ v = none := by
    intro j σ v hv
    rw [← IndexedMinPQ.notMem_dom_iff, hinv.queue_dom j σ]
    exact hv
  have hkey_eq : ∀ j σ v,
      (st.deleteVertex G i u).queues j σ v =
        if v ∈ groupMembers S' j σ then some (inducedDeg (G j) (S' j) v) else none := by
    intro j σ v
    simp only [GroupedPQState.deleteVertex]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      by_cases hvu : v = u
      · subst hvu
        have hnot : v ∉ groupMembers S' j σ := by
          rw [mem_groupMembers_iff]
          simp [S', Function.update_self]
        simp [hnot]
      · simp only [hvu, ↓reduceIte]
        have hmem_iff : v ∈ groupMembers S' j σ ↔ v ∈ groupMembers st.subsets j σ := by
          simp only [mem_groupMembers_iff, S', Function.update_self, Finset.mem_erase,
            hvu, ne_eq, not_false_eq_true, true_and, membershipSig_update_erase_of_ne _ _ hvu]
        by_cases hv : v ∈ groupMembers st.subsets j σ
        · have hv' : v ∈ groupMembers S' j σ := hmem_iff.mpr hv
          rw [hinv.queue_key j σ v hv]
          simp only [hv', ↓reduceIte, S', Function.update_self, inducedDeg_erase (G j) hu]
        · have hv' : v ∉ groupMembers S' j σ := fun h => hv (hmem_iff.mp h)
          rw [hnot_dom j σ v hv]
          simp only [hv', ↓reduceIte]
    · simp only [hji, ↓reduceIte]
      have hSj : S' j = st.subsets j := Function.update_of_ne hji _ _
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        by_cases huj : v ∈ st.subsets j
        · simp only [huj, ↓reduceIte]
          have hu_old : v ∈ groupMembers st.subsets j (membershipSig st.subsets v) :=
            (mem_groupMembers_iff _ _ _ _).mpr ⟨huj, rfl⟩
          by_cases hσ : σ = membershipSig S' v
          · subst hσ
            have hu_new : v ∈ groupMembers S' j (membershipSig S' v) :=
              (mem_groupMembers_iff _ _ _ _).mpr ⟨by rw [hSj]; exact huj, rfl⟩
            simp only [hu_new, hinv.queue_key j _ v hu_old, hSj, ↓reduceIte]
            dsimp only [S']
            simp only [↓reduceIte]
          · have hu_not : v ∉ groupMembers S' j σ := by
              rw [mem_groupMembers_iff, not_and]
              intro _; exact Ne.symm hσ
            simp only [hu_not, ↓reduceIte]
            dsimp only [S'] at hσ
            simp only [hσ, ↓reduceIte]
        · have hu_not : v ∉ groupMembers S' j σ := by
            rw [mem_groupMembers_iff, hSj, not_and]
            intro h; exact False.elim (huj h)
          simp only [huj, hu_not, ↓reduceIte]
      · simp only [hvu, ↓reduceIte]
        have hmem_iff : v ∈ groupMembers S' j σ ↔ v ∈ groupMembers st.subsets j σ := by
          simp only [mem_groupMembers_iff, hSj]
          dsimp only [S']
          rw [membershipSig_update_erase_of_ne _ _ hvu]
        by_cases hv : v ∈ groupMembers st.subsets j σ
        · have hv' : v ∈ groupMembers S' j σ := hmem_iff.mpr hv
          rw [hinv.queue_key j σ v hv]
          simp only [hv', ↓reduceIte, hSj]
        · have hv' : v ∉ groupMembers S' j σ := fun h => hv (hmem_iff.mp h)
          rw [hnot_dom j σ v hv]
          simp only [hv', ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j σ
    ext v
    rw [IndexedMinPQ.mem_dom_iff, hkey_eq j σ v]
    split_ifs with hv
    · exact ⟨fun _ => hv, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, h⟩ => by simp at h, fun h => False.elim (hv h)⟩
  · intro j σ v hv
    change v ∈ groupMembers S' j σ at hv
    rw [hkey_eq j σ v]
    simp only [hv, ↓reduceIte]
    rfl
  · intro a b
    dsimp only [GroupedPQState.deleteVertex]
    by_cases hai : a = i
    · subst hai
      by_cases hbi : b = a
      · subst hbi
        simp only [and_self, ↓reduceIte, hinv.inter_eq, Function.update_self, Finset.inter_self,
          Finset.card_erase_of_mem hu]
      · simp only [hbi, and_false, ↓reduceIte, Function.update_self, Function.update_of_ne hbi,
          hinv.inter_eq]
        rw [Finset.erase_inter]
        split_ifs with hub
        · exact (Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hu, hub⟩)).symm
        · have hnot : u ∉ st.subsets a ∩ st.subsets b := by simp [hub]
          rw [Finset.erase_eq_of_notMem hnot]
    · by_cases hbi : b = i
      · subst hbi
        simp only [hai, false_and, ↓reduceIte, Function.update_self, Function.update_of_ne hai,
          hinv.inter_eq]
        rw [Finset.inter_erase]
        split_ifs with hua
        · exact (Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hua, hu⟩)).symm
        · have hnot : u ∉ st.subsets a ∩ st.subsets b := by simp [hua]
          rw [Finset.erase_eq_of_notMem hnot]
      · simp only [hai, hbi, and_self, ↓reduceIte, Function.update_of_ne hai,
          Function.update_of_ne hbi, hinv.inter_eq]
  · intro a b
    dsimp only [GroupedPQState.deleteVertex]
    by_cases hai : a = i
    · subst hai
      by_cases hbi : b = a
      · subst hbi
        simp only [and_self, ↓reduceIte, hinv.union_eq, Function.update_self, Finset.union_self,
          Finset.card_erase_of_mem hu]
      · simp only [hbi, and_false, ↓reduceIte, Function.update_self, Function.update_of_ne hbi,
          hinv.union_eq]
        split_ifs with hub
        · have heq : (st.subsets a).erase u ∪ st.subsets b = st.subsets a ∪ st.subsets b := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            by_cases hxu : x = u <;> simp [hxu, hub]
          rw [heq]
        · have heq : (st.subsets a).erase u ∪ st.subsets b =
              (st.subsets a ∪ st.subsets b).erase u := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            by_cases hxu : x = u <;> simp [hxu, hub]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_union_left _ hu)]
    · by_cases hbi : b = i
      · subst hbi
        simp only [hai, false_and, ↓reduceIte, Function.update_self, Function.update_of_ne hai,
          hinv.union_eq]
        split_ifs with hua
        · have heq : st.subsets a ∪ (st.subsets b).erase u = st.subsets a ∪ st.subsets b := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            by_cases hxu : x = u <;> simp [hxu, hua]
          rw [heq]
        · have heq : st.subsets a ∪ (st.subsets b).erase u =
              (st.subsets a ∪ st.subsets b).erase u := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]
            by_cases hxu : x = u <;> simp [hxu, hua]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_union_right _ hu)]
      · simp only [hai, hbi, and_self, ↓reduceIte, Function.update_of_ne hai,
          Function.update_of_ne hbi, hinv.union_eq]
  · intro j
    dsimp only [GroupedPQState.deleteVertex]
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, Function.update_self, hinv.edge_eq j]
      have hadd := inducedEdgeCount_erase_add_deg (G j) hu
      omega
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, hinv.edge_eq j]
  · intro j σ _
    dsimp only [GroupedPQState.deleteVertex]
    split_ifs with hji hmemOld
    · subst hji; rfl
    · rw [hinv.gain_eq j σ hmemOld]
      have hdiff := groupJaccardGain_update_erase_sub st.subsets hji u σ
      dsimp only at hdiff
      linarith
    · rfl

/-! ### Exact Edge-Peeling Double-Counting and Per-Step Cost Model (`main.tex:898-944`) -/

/-- Exact per-deletion step cost matching `main.tex:910-923` with priority-queue operation cost
`pqCost` (instantiated below with `BinaryHeap.Memory.opCost n`):
1. Scan all groups across snapshots (`∑_j |P_{jr}|`),
2. Delete `u` from its queue (`pqCost`),
3. Decrease keys of active neighbors of `u` in `G_i[S_i]` (`deg_{G_i[S_i]}(u) * pqCost`),
4. Update `|S_i ∩ S_j|` and `|S_i ∪ S_j|` (`k`),
5. Update Jaccard gains: `1` term for each group in `S_j` (`j ≠ i`) and `k - 1` terms for each
   group in `S_i`,
6. Move `u` across signature queues in snapshots `j ≠ i` containing `u` (`k + 2 * pqCost` each). -/
def deletionStepCost {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (pqCost : ℕ) (S : Fin k → Finset (Fin n)) (i : Fin k) (u : Fin n) : ℕ :=
  (∑ j : Fin k, (snapshotGroups S j).card) +
    pqCost +
    inducedDeg (G i) (S i) u * pqCost +
    k +
    (∑ j ∈ Finset.univ.erase i, (snapshotGroups S j).card) +
    (k - 1) * (snapshotGroups S i).card +
    ((Finset.univ.erase i).filter fun j => u ∈ S j).card * (k + 2 * pqCost)

/-- Explicit formula for `deletionStepCost`. -/
theorem deletionStepCost_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (pqCost : ℕ) (S : Fin k → Finset (Fin n)) (i : Fin k)
    (u : Fin n) :
    deletionStepCost G pqCost S i u =
      (∑ j : Fin k, (snapshotGroups S j).card) +
        pqCost +
        inducedDeg (G i) (S i) u * pqCost +
        k +
        (∑ j ∈ Finset.univ.erase i, (snapshotGroups S j).card) +
        (k - 1) * (snapshotGroups S i).card +
        ((Finset.univ.erase i).filter fun j => u ∈ S j).card * (k + 2 * pqCost) := by
  rfl

/-- Total edge count `m = ∑_i |E(G_i)|` of a graph sequence `G`. -/
def totalEdges {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] : ℕ :=
  ∑ i : Fin k, (G i).edgeFinset.card

/-- Explicit sum formula for `totalEdges`. -/
theorem totalEdges_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] :
    totalEdges G = ∑ i : Fin k, (G i).edgeFinset.card := by
  rfl

/-- Record of `(state, snapshot, deletedVertex)` steps performed by Algorithm 2 (`Grd`). -/
def grdDeletionStepsAux {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ℕ → (Fin k → Finset (Fin n)) → List ((Fin k → Finset (Fin n)) × Fin k × Fin n)
  | 0, _ => []
  | s + 1, S =>
    match bestPairGlobal G S lam with
    | none => []
    | some (i, u) => (S, i, u) :: grdDeletionStepsAux G lam s (Function.update S i ((S i).erase u))

/-- Full list of deletion steps executed by `Grd` starting from `S_i = V`. -/
def grdDeletionSteps {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    List ((Fin k → Finset (Fin n)) × Fin k × Fin n) :=
  grdDeletionStepsAux G lam (k * n) (fun _ => Finset.univ)

/-- Maximum group count `Δ = max_{r, j} |P_{jr}|` encountered across all steps of `Grd`. -/
def grdMaxGroupCount {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) : ℕ :=
  (grdDeletionSteps G lam).foldl
    (fun acc step => max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0

/-- Explicit fold formula for `grdMaxGroupCount`. -/
theorem grdMaxGroupCount_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdMaxGroupCount G lam =
      (grdDeletionSteps G lam).foldl
        (fun acc step =>
          max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0 := by
  rfl

/-- Total running-time cost of `Grd` over all `k * n` deletions with queue operation cost
`pqCost`. -/
def grdTotalCost {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (pqCost : ℕ) : ℕ :=
  ((grdDeletionSteps G lam).map fun step => deletionStepCost G pqCost step.1 step.2.1 step.2.2).sum

/-- Explicit sum formula for `grdTotalCost`. -/
theorem grdTotalCost_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (pqCost : ℕ) :
    grdTotalCost G lam pqCost =
      ((grdDeletionSteps G lam).map fun step =>
        deletionStepCost G pqCost step.1 step.2.1 step.2.2).sum := by
  rfl

private theorem foldl_max_ge_init {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init (f a)) (ih _)

private theorem foldl_max_ge_mem {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (le_max_right init (f x)) (foldl_max_ge_init t f _)
    · exact ih _ ht

private theorem foldl_max_le {α : Type*} (l : List α) (f : α → ℕ) (init B : ℕ)
    (hinit : init ≤ B) (hmem : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f a)) (max_le hinit (hmem a List.mem_cons_self))
      (fun x hx => hmem x (List.mem_cons_of_mem a hx))

/-- `grdMaxGroupCount G lam ≤ n` (`main.tex:929`). -/
theorem grdMaxGroupCount_le_n {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdMaxGroupCount G lam ≤ n := by
  unfold grdMaxGroupCount
  refine foldl_max_le _ _ 0 n (Nat.zero_le n) fun step _ => ?_
  exact Finset.sup_le fun j _ => by
    simpa only [Fintype.card_fin] using card_snapshotGroups_le step.1 j

private theorem grdDeletionStepsAux_length_and_deg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ∀ s S, totalActiveSize S = s →
      (grdDeletionStepsAux G lam s S).length = s ∧
        ((grdDeletionStepsAux G lam s S).map fun step =>
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum =
          ∑ i : Fin k, inducedEdgeCount (G i) (S i)
  | 0, S, hsz => by
    have hempty : ∀ i : Fin k, S i = ∅ := (totalActiveSize_eq_zero_iff S).mp hsz
    simp [grdDeletionStepsAux, hempty]
  | s + 1, S, hsz => by
    unfold grdDeletionStepsAux
    have hne : ∃ j : Fin k, (S j).Nonempty := by
      by_contra hall
      push Not at hall
      have h0 : totalActiveSize S = 0 := (totalActiveSize_eq_zero_iff S).mpr hall
      omega
    obtain ⟨j, u, huS, hbest, _⟩ := bestPairGlobal_spec G S lam hne
    rw [hbest]
    have hsz' : totalActiveSize (Function.update S j ((S j).erase u)) = s := by
      have hsub := totalActiveSize_update_erase S huS
      omega
    obtain ⟨hlen, hdeg⟩ := grdDeletionStepsAux_length_and_deg G lam s _ hsz'
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.map_cons, List.sum_cons, hdeg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j,
        inducedEdgeCount (G i) (Function.update S j ((S j).erase u) i) =
        ∑ i ∈ Finset.univ.erase j, inducedEdgeCount (G i) (S i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [Function.update_self, hrest]
    have hstep := inducedEdgeCount_erase_add_deg (G j) huS
    omega

/-- `Grd` performs exactly `k * n` deletion steps. -/
theorem grdDeletionSteps_length {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    (grdDeletionSteps G lam).length = k * n :=
  (grdDeletionStepsAux_length_and_deg G lam (k * n) (fun _ => Finset.univ)
    totalActiveSize_univ).1

/-- **Exact edge-peeling identity for `Grd` (`main.tex:914`)**: the sum of active induced degrees
over all `k * n` deletions equals `m = ∑_i |E_i|` exactly. -/
theorem sum_inducedDeg_grdDeletionSteps {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    ((grdDeletionSteps G lam).map fun step =>
      inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum = totalEdges G := by
  have h := (grdDeletionStepsAux_length_and_deg G lam (k * n) (fun _ => Finset.univ)
    totalActiveSize_univ).2
  simpa [grdDeletionSteps, totalEdges] using h

private theorem deletionStepCost_le {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (pqCost Δ : ℕ) (S : Fin k → Finset (Fin n))
    (i : Fin k) (u : Fin n) (hΔ : ∀ j : Fin k, (snapshotGroups S j).card ≤ Δ) :
    deletionStepCost G pqCost S i u ≤
      3 * (k * Δ) + inducedDeg (G i) (S i) u * pqCost + k * (k + 2 * pqCost) + k + pqCost := by
  unfold deletionStepCost
  have h1 : ∑ j : Fin k, (snapshotGroups S j).card ≤ k * Δ := by
    calc ∑ j : Fin k, (snapshotGroups S j).card
        ≤ ∑ _j : Fin k, Δ := Finset.sum_le_sum fun j _ => hΔ j
      _ = k * Δ := by simp
  have h2 : ∑ j ∈ Finset.univ.erase i, (snapshotGroups S j).card ≤ k * Δ :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset i Finset.univ)) h1
  have h3 : (k - 1) * (snapshotGroups S i).card ≤ k * Δ :=
    Nat.mul_le_mul (Nat.sub_le k 1) (hΔ i)
  have h4 : ((Finset.univ.erase i).filter fun j => u ∈ S j).card ≤ k := by
    calc ((Finset.univ.erase i).filter fun j => u ∈ S j).card
        ≤ (Finset.univ.erase i).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = k := Fintype.card_fin k
  have h5 : ((Finset.univ.erase i).filter fun j => u ∈ S j).card * (k + 2 * pqCost) ≤
      k * (k + 2 * pqCost) := Nat.mul_le_mul_right _ h4
  omega

private theorem log_add_one_le_self {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n := by
  have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  omega

/-- General inclusion of the refined bound into the worst-case bound (`main.tex:904, 941`):
when `1 ≤ n` and `Δ ≤ n`,
`n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1) ≤ 3 (n² k² + m (log₂ n + 1) + k³ n)`. -/
theorem runtime_bound_le_worstCase {k n m Δ : ℕ} (hn : 1 ≤ n) (hΔ : Δ ≤ n) :
    n * k ^ 2 * Δ + m * (Nat.log 2 n + 1) + k ^ 2 * n * (k + (Nat.log 2 n + 1)) ≤
      3 * (n ^ 2 * k ^ 2 + m * (Nat.log 2 n + 1) + k ^ 3 * n) := by
  have hlog : Nat.log 2 n + 1 ≤ n := log_add_one_le_self hn
  have h1 : n * k ^ 2 * Δ ≤ n ^ 2 * k ^ 2 := by
    have : n * k ^ 2 * Δ ≤ n * k ^ 2 * n := Nat.mul_le_mul_left _ hΔ
    have heq : n * k ^ 2 * n = n ^ 2 * k ^ 2 := by ring
    omega
  have h2 : k ^ 2 * n * (Nat.log 2 n + 1) ≤ n ^ 2 * k ^ 2 := by
    have : k ^ 2 * n * (Nat.log 2 n + 1) ≤ k ^ 2 * n * n := Nat.mul_le_mul_left _ hlog
    have heq : k ^ 2 * n * n = n ^ 2 * k ^ 2 := by ring
    omega
  have h3 : k ^ 2 * n * (k + (Nat.log 2 n + 1)) = k ^ 3 * n + k ^ 2 * n * (Nat.log 2 n + 1) := by
    ring
  omega

/-- **Proposition 2 (`prop:soft1`, `main.tex:898-907`, exact non-asymptotic bound)**: instantiated
with the verified `O(log n)` binary heap cost `BinaryHeap.Memory.opCost n` (`≤ 14 (log₂ n + 1)`),
the total running time of `Grd` is bounded by
`43 * (n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))`. -/
theorem grd_runningTime_le {k n : ℕ} (hk : 1 ≤ k) (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdTotalCost G lam (BinaryHeap.Memory.opCost n) ≤
      43 * (n * k ^ 2 * grdMaxGroupCount G lam +
        totalEdges G * (Nat.log 2 n + 1) +
        k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
  let pq := BinaryHeap.Memory.opCost n
  let Δ := grdMaxGroupCount G lam
  have hpq : pq ≤ 14 * (Nat.log 2 n + 1) := BinaryHeap.Memory.opCost_le n
  have hstep_le : ∀ step ∈ grdDeletionSteps G lam,
      deletionStepCost G pq step.1 step.2.1 step.2.2 ≤
        (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) +
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2 * pq := by
    intro step hstep
    have hΔ : ∀ j : Fin k, (snapshotGroups step.1 j).card ≤ Δ := fun j =>
      le_trans (Finset.le_sup (f := fun j' : Fin k => (snapshotGroups step.1 j').card)
          (Finset.mem_univ j))
        (foldl_max_ge_mem (grdDeletionSteps G lam)
          (fun s => Finset.univ.sup fun j' : Fin k => (snapshotGroups s.1 j').card) 0 hstep)
    have h := deletionStepCost_le G pq Δ step.1 step.2.1 step.2.2 hΔ
    omega
  have hsum_le : grdTotalCost G lam pq ≤
      (grdDeletionSteps G lam).length * (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) +
        ((grdDeletionSteps G lam).map fun step =>
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum * pq := by
    unfold grdTotalCost
    have haux : ∀ (l : List ((Fin k → Finset (Fin n)) × Fin k × Fin n)) (C : ℕ),
        (∀ s ∈ l, deletionStepCost G pq s.1 s.2.1 s.2.2 ≤
          C + inducedDeg (G s.2.1) (s.1 s.2.1) s.2.2 * pq) →
        (l.map fun s => deletionStepCost G pq s.1 s.2.1 s.2.2).sum ≤
          l.length * C + (l.map fun s => inducedDeg (G s.2.1) (s.1 s.2.1) s.2.2).sum * pq := by
      intro l C
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hmem
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ha := hmem a List.mem_cons_self
        have ht := ih fun s hs => hmem s (List.mem_cons_of_mem a hs)
        omega
    exact haux _ _ hstep_le
  rw [grdDeletionSteps_length, sum_inducedDeg_grdDeletionSteps] at hsum_le
  have hk_le_k2 : k ≤ k ^ 2 := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk
      _ = k ^ 2 := (sq k).symm
  have hterm1 : k * n * (3 * (k * Δ)) = 3 * (n * k ^ 2 * Δ) := by ring
  have hterm2 : k * n * (k * (k + 2 * pq)) = k ^ 2 * n * k + 2 * (k ^ 2 * n * pq) := by ring
  have hterm3 : k * n * k ≤ k ^ 2 * n * k := by
    calc k * n * k = k ^ 2 * n * 1 := by ring
      _ ≤ k ^ 2 * n * k := Nat.mul_le_mul_left _ hk
  have hterm4 : k * n * pq ≤ k ^ 2 * n * pq := by
    calc k * n * pq = k * (n * pq) := by ring
      _ ≤ k ^ 2 * (n * pq) := Nat.mul_le_mul_right _ hk_le_k2
      _ = k ^ 2 * n * pq := by ring
  have hpq1 : totalEdges G * pq ≤ 14 * (totalEdges G * (Nat.log 2 n + 1)) := by
    have := Nat.mul_le_mul_left (totalEdges G) hpq
    linarith
  have hpq2 : k ^ 2 * n * pq ≤ 14 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
    have := Nat.mul_le_mul_left (k ^ 2 * n) hpq
    linarith
  have hexpand : k ^ 2 * n * (k + (Nat.log 2 n + 1)) =
      k ^ 2 * n * k + k ^ 2 * n * (Nat.log 2 n + 1) := by ring
  have hdist : k * n * (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) =
      k * n * (3 * (k * Δ)) + k * n * (k * (k + 2 * pq)) + k * n * k + k * n * pq := by ring
  change grdTotalCost G lam pq ≤
    43 * (n * k ^ 2 * Δ + totalEdges G * (Nat.log 2 n + 1) +
      k ^ 2 * n * (k + (Nat.log 2 n + 1)))
  omega

/-- **Proposition 2 (`prop:soft1`, `main.tex:904`, worst-case bound)**:
`grdTotalCost ≤ 129 * (n² k² + m (log₂ n + 1) + k³ n)`. -/
theorem grd_runningTime_le_worstCase {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdTotalCost G lam (BinaryHeap.Memory.opCost n) ≤
      129 * (n ^ 2 * k ^ 2 + totalEdges G * (Nat.log 2 n + 1) + k ^ 3 * n) := by
  have h1 := grd_runningTime_le hk G lam
  have h2 :=
    runtime_bound_le_worstCase (k := k) (m := totalEdges G) hn (grdMaxGroupCount_le_n G lam)
  omega

/-- Initial heap and cache setup cost for `Grd` starting from `S_i = V`: inserting all `k * n`
vertices into the `k` initial queues (`k * n * pqCost`), initializing pairwise intersection/union
cardinalities (`k ^ 2`), and computing initial vertex degrees and edge counts (`k * n + 2 * m`). -/
def grdInitCost {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (pqCost : ℕ) : ℕ :=
  k * n * pqCost + k ^ 2 + k * n + 2 * totalEdges G

/-- Explicit formula for `grdInitCost`. -/
theorem grdInitCost_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (pqCost : ℕ) :
    grdInitCost G pqCost = k * n * pqCost + k ^ 2 + k * n + 2 * totalEdges G := by
  rfl

/-- Total running-time cost of `Grd` including initial heap and cache setup. -/
def grdFullTotalCost {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (lam : ℚ) (pqCost : ℕ) : ℕ :=
  grdInitCost G pqCost + grdTotalCost G lam pqCost

/-- Explicit formula for `grdFullTotalCost`. -/
theorem grdFullTotalCost_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (pqCost : ℕ) :
    grdFullTotalCost G lam pqCost = grdInitCost G pqCost + grdTotalCost G lam pqCost := by
  rfl

/-- **Proposition 2 (`prop:soft1`, with initial setup)**: `grdFullTotalCost` using
`BinaryHeap.Memory.opCost n` satisfies the same `O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))`
non-asymptotic bound. -/
theorem grdFull_runningTime_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdFullTotalCost G lam (BinaryHeap.Memory.opCost n) ≤
      59 * (n * k ^ 2 * grdMaxGroupCount G lam +
        totalEdges G * (Nat.log 2 n + 1) +
        k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
  have hpeel := grd_runningTime_le hk G lam
  have hop : BinaryHeap.Memory.opCost n ≤ 14 * (Nat.log 2 n + 1) := BinaryHeap.Memory.opCost_le n
  have hkn_op : k * n * BinaryHeap.Memory.opCost n ≤ 14 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
    have hk_le : k ≤ k ^ 2 := by nlinarith
    calc k * n * BinaryHeap.Memory.opCost n
        ≤ k * n * (14 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left _ hop
      _ = 14 * (k * n * (Nat.log 2 n + 1)) := by ring
      _ ≤ 14 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
          exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hk_le))
  have hk2_le : k ^ 2 ≤ k ^ 2 * n * k := by
    have h1 : k ^ 2 * 1 * 1 ≤ k ^ 2 * n * k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (k ^ 2) hn) hk
    simpa using h1
  have hkn_le : k * n ≤ k ^ 2 * n * k := by
    have h1 : 1 * (k * n) ≤ k * (k * n) := Nat.mul_le_mul_right (k * n) hk
    calc k * n = 1 * (k * n) := by ring
      _ ≤ k * (k * n) := h1
      _ ≤ k * (k * n) * k := Nat.le_mul_of_pos_right _ hk
      _ = k ^ 2 * n * k := by ring
  have hm_le : 2 * totalEdges G ≤ 2 * (totalEdges G * (Nat.log 2 n + 1)) := by
    have h1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ h1)
  have hinit : grdInitCost G (BinaryHeap.Memory.opCost n) ≤
      16 * (totalEdges G * (Nat.log 2 n + 1) + k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
    unfold grdInitCost
    have hadd : k ^ 2 * n * (k + (Nat.log 2 n + 1)) =
        k ^ 2 * n * k + k ^ 2 * n * (Nat.log 2 n + 1) := by ring
    rw [hadd]
    omega
  unfold grdFullTotalCost
  omega

/-- **Proposition 2 (`prop:soft1`, with initial setup, worst-case bound)**:
`grdFullTotalCost ≤ 177 * (n² k² + m (log₂ n + 1) + k³ n)`. -/
theorem grdFull_runningTime_le_worstCase {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    grdFullTotalCost G lam (BinaryHeap.Memory.opCost n) ≤
      177 * (n ^ 2 * k ^ 2 + totalEdges G * (Nat.log 2 n + 1) + k ^ 3 * n) := by
  have h1 := grdFull_runningTime_le hk hn G lam
  have h2 :=
    runtime_bound_le_worstCase (k := k) (m := totalEdges G) hn (grdMaxGroupCount_le_n G lam)
  omega

/-! ### Proposition 3 (`prop:soft2`): Single Iteration of `Itr` (`main.tex:931-944`) -/

/-- Deletion steps executed during the inner peeling of snapshot `i` in `Itr`
(`alg:soft-1`, lines 840–846): peels `C` starting from `Finset.univ` for `s` steps. -/
def itrSnapshotStepsAux {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) :
    ℕ → Finset (Fin n) → List ((Fin k → Finset (Fin n)) × Fin k × Fin n)
  | 0, _ => []
  | s + 1, C =>
    match bestVertexInSnapshot G S lam i C with
    | none => []
    | some u =>
      (Function.update S i C, i, u) :: itrSnapshotStepsAux G S lam i s (C.erase u)

/-- Deletion steps executed while peeling snapshot `i` in `itrUpdateSnapshot`. -/
def itrSnapshotSteps {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) :
    List ((Fin k → Finset (Fin n)) × Fin k × Fin n) :=
  itrSnapshotStepsAux G S lam i (n - 1) Finset.univ

/-- Concatenated list of all deletion steps performed across one full outer pass of `Itr`
(`i = 0, …, k - 1`) starting from `S₀`. -/
def itrPassStepsAux {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) :
    List (Fin k) → (Fin k → Finset (Fin n)) → List ((Fin k → Finset (Fin n)) × Fin k × Fin n)
  | [], _ => []
  | i :: t, cur =>
    itrSnapshotSteps G cur lam i ++ itrPassStepsAux G lam t (itrUpdateSnapshot G lam cur i)

/-- All deletion steps executed during one full outer iteration of `Itr` from `S₀`. -/
def itrPassSteps {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    List ((Fin k → Finset (Fin n)) × Fin k × Fin n) :=
  itrPassStepsAux G lam (List.finRange k) S₀

/-- Maximum group count `Δ = max_{r, j} |P_{jr}|` across all steps of one iteration of `Itr`. -/
def itrPassMaxGroupCount {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) : ℕ :=
  (itrPassSteps G lam S₀).foldl
    (fun acc step => max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0

/-- Explicit fold formula for `itrPassMaxGroupCount`. -/
theorem itrPassMaxGroupCount_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPassMaxGroupCount G lam S₀ =
      (itrPassSteps G lam S₀).foldl
        (fun acc step =>
          max acc (Finset.univ.sup fun j : Fin k => (snapshotGroups step.1 j).card)) 0 := by
  rfl

/-- Total running-time cost of a single outer iteration of `Itr` with queue operation cost `pqCost`:
the sum of `deletionStepCost` over all inner peeling steps plus `k * n * (k + 2 * pqCost)` for
resetting/restoring `S_i` between consecutive snapshots. -/
def itrPassTotalCost {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) (pqCost : ℕ) : ℕ :=
  ((itrPassSteps G lam S₀).map fun step => deletionStepCost G pqCost step.1 step.2.1 step.2.2).sum +
    k * n * (k + 2 * pqCost)

/-- Explicit sum formula for `itrPassTotalCost`. -/
theorem itrPassTotalCost_eq {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) (pqCost : ℕ) :
    itrPassTotalCost G lam S₀ pqCost =
      ((itrPassSteps G lam S₀).map fun step =>
        deletionStepCost G pqCost step.1 step.2.1 step.2.2).sum +
        k * n * (k + 2 * pqCost) := by
  rfl

/-- `itrPassMaxGroupCount G lam S₀ ≤ n`. -/
theorem itrPassMaxGroupCount_le_n {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPassMaxGroupCount G lam S₀ ≤ n := by
  unfold itrPassMaxGroupCount
  refine foldl_max_le _ _ 0 n (Nat.zero_le n) fun step _ => ?_
  exact Finset.sup_le fun j _ => by
    simpa only [Fintype.card_fin] using card_snapshotGroups_le step.1 j

private theorem itrSnapshotStepsAux_length_and_deg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (lam : ℚ) (i : Fin k) :
    ∀ s C, s ≤ C.card →
      (itrSnapshotStepsAux G S lam i s C).length = s ∧
        ((itrSnapshotStepsAux G S lam i s C).map fun step =>
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤ inducedEdgeCount (G i) C
  | 0, _, _ => ⟨rfl, Nat.zero_le _⟩
  | s + 1, C, hs => by
    unfold itrSnapshotStepsAux
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huC, hbest, _⟩ := bestVertexInSnapshot_spec G S lam i hne
    rw [hbest]
    have hs' : s ≤ (C.erase u).card := by rw [Finset.card_erase_of_mem huC]; omega
    obtain ⟨hlen, hdeg⟩ := itrSnapshotStepsAux_length_and_deg G S lam i s (C.erase u) hs'
    refine ⟨by simp [hlen], ?_⟩
    simp only [List.map_cons, List.sum_cons, Function.update_self]
    have hstep := inducedEdgeCount_erase_add_deg (G i) huC
    omega

private theorem itrPassStepsAux_length_and_deg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (l : List (Fin k)) (S : Fin k → Finset (Fin n)) :
    (itrPassStepsAux G lam l S).length ≤ l.length * n ∧
      ((itrPassStepsAux G lam l S).map fun step =>
        inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤
        (l.map fun i => (G i).edgeFinset.card).sum := by
  induction l generalizing S with
  | nil => simp [itrPassStepsAux]
  | cons i t ih =>
    unfold itrPassStepsAux
    have hsnap := itrSnapshotStepsAux_length_and_deg G S lam i (n - 1) Finset.univ
      (by simp)
    have htail := ih (itrUpdateSnapshot G lam S i)
    simp only [List.length_append, List.map_append, List.sum_append, List.length_cons,
      List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have hsnap_edges : inducedEdgeCount (G i) Finset.univ = (G i).edgeFinset.card :=
      inducedEdgeCount_univ (G i)
    unfold itrSnapshotSteps
    rw [hsnap_edges] at hsnap
    exact ⟨by omega, by omega⟩

/-- One outer iteration of `Itr` performs at most `k * n` deletion steps. -/
theorem itrPassSteps_length_le {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    (itrPassSteps G lam S₀).length ≤ k * n := by
  have h := (itrPassStepsAux_length_and_deg G lam (List.finRange k) S₀).1
  simpa [itrPassSteps, List.length_finRange] using h

/-- Total neighbor degree updates across one full outer iteration of `Itr` are at most `m`. -/
theorem sum_inducedDeg_itrPassSteps_le {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    ((itrPassSteps G lam S₀).map fun step =>
      inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum ≤ totalEdges G := by
  have h := (itrPassStepsAux_length_and_deg G lam (List.finRange k) S₀).2
  have hsum : ((List.finRange k).map fun i => (G i).edgeFinset.card).sum = totalEdges G := by
    unfold totalEdges
    rw [← Fin.sum_univ_def]
  rw [hsum] at h
  exact h

/-- **Proposition 3 (`prop:soft2`, `main.tex:935-944`, exact non-asymptotic bound)**:
a single outer iteration of `Itr` using `BinaryHeap.Memory.opCost n` has running time bounded by
`72 * (n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))`. -/
theorem itrPass_runningTime_le {k n : ℕ} (hk : 1 ≤ k) (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (lam : ℚ) (S₀ : Fin k → Finset (Fin n)) :
    itrPassTotalCost G lam S₀ (BinaryHeap.Memory.opCost n) ≤
      72 * (n * k ^ 2 * itrPassMaxGroupCount G lam S₀ +
        totalEdges G * (Nat.log 2 n + 1) +
        k ^ 2 * n * (k + (Nat.log 2 n + 1))) := by
  let pq := BinaryHeap.Memory.opCost n
  let Δ := itrPassMaxGroupCount G lam S₀
  have hpq : pq ≤ 14 * (Nat.log 2 n + 1) := BinaryHeap.Memory.opCost_le n
  have hstep_le : ∀ step ∈ itrPassSteps G lam S₀,
      deletionStepCost G pq step.1 step.2.1 step.2.2 ≤
        (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) +
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2 * pq := by
    intro step hstep
    have hΔ : ∀ j : Fin k, (snapshotGroups step.1 j).card ≤ Δ := fun j =>
      le_trans (Finset.le_sup (f := fun j' : Fin k => (snapshotGroups step.1 j').card)
          (Finset.mem_univ j))
        (foldl_max_ge_mem (itrPassSteps G lam S₀)
          (fun s => Finset.univ.sup fun j' : Fin k => (snapshotGroups s.1 j').card) 0 hstep)
    have h := deletionStepCost_le G pq Δ step.1 step.2.1 step.2.2 hΔ
    omega
  have hsum_le : ((itrPassSteps G lam S₀).map fun step =>
        deletionStepCost G pq step.1 step.2.1 step.2.2).sum ≤
      (itrPassSteps G lam S₀).length * (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) +
        ((itrPassSteps G lam S₀).map fun step =>
          inducedDeg (G step.2.1) (step.1 step.2.1) step.2.2).sum * pq := by
    have haux : ∀ (l : List ((Fin k → Finset (Fin n)) × Fin k × Fin n)) (C : ℕ),
        (∀ s ∈ l, deletionStepCost G pq s.1 s.2.1 s.2.2 ≤
          C + inducedDeg (G s.2.1) (s.1 s.2.1) s.2.2 * pq) →
        (l.map fun s => deletionStepCost G pq s.1 s.2.1 s.2.2).sum ≤
          l.length * C + (l.map fun s => inducedDeg (G s.2.1) (s.1 s.2.1) s.2.2).sum * pq := by
      intro l C
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hmem
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ha := hmem a List.mem_cons_self
        have ht := ih fun s hs => hmem s (List.mem_cons_of_mem a hs)
        omega
    exact haux _ _ hstep_le
  have hlen_le := itrPassSteps_length_le G lam S₀
  have hdeg_le := sum_inducedDeg_itrPassSteps_le G lam S₀
  have h1 := Nat.mul_le_mul_right (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) hlen_le
  have h2 := Nat.mul_le_mul_right pq hdeg_le
  unfold itrPassTotalCost
  have hk_le_k2 : k ≤ k ^ 2 := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk
      _ = k ^ 2 := (sq k).symm
  have hterm1 : k * n * (3 * (k * Δ)) = 3 * (n * k ^ 2 * Δ) := by ring
  have hterm2 : k * n * (k * (k + 2 * pq)) = k ^ 2 * n * k + 2 * (k ^ 2 * n * pq) := by ring
  have hterm3 : k * n * k ≤ k ^ 2 * n * k := by
    calc k * n * k = k ^ 2 * n * 1 := by ring
      _ ≤ k ^ 2 * n * k := Nat.mul_le_mul_left _ hk
  have hterm4 : k * n * pq ≤ k ^ 2 * n * pq := by
    calc k * n * pq = k * (n * pq) := by ring
      _ ≤ k ^ 2 * (n * pq) := Nat.mul_le_mul_right _ hk_le_k2
      _ = k ^ 2 * n * pq := by ring
  have hreset : k * n * (k + 2 * pq) = k * n * k + 2 * (k * n * pq) := by ring
  have hpq1 : totalEdges G * pq ≤ 14 * (totalEdges G * (Nat.log 2 n + 1)) := by
    have := Nat.mul_le_mul_left (totalEdges G) hpq
    linarith
  have hpq2 : k ^ 2 * n * pq ≤ 14 * (k ^ 2 * n * (Nat.log 2 n + 1)) := by
    have := Nat.mul_le_mul_left (k ^ 2 * n) hpq
    linarith
  have hexpand : k ^ 2 * n * (k + (Nat.log 2 n + 1)) =
      k ^ 2 * n * k + k ^ 2 * n * (Nat.log 2 n + 1) := by ring
  have hdist : k * n * (3 * (k * Δ) + k * (k + 2 * pq) + k + pq) =
      k * n * (3 * (k * Δ)) + k * n * (k * (k + 2 * pq)) + k * n * k + k * n * pq := by ring
  change ((itrPassSteps G lam S₀).map fun step =>
      deletionStepCost G pq step.1 step.2.1 step.2.2).sum + k * n * (k + 2 * pq) ≤
    72 * (n * k ^ 2 * Δ + totalEdges G * (Nat.log 2 n + 1) +
      k ^ 2 * n * (k + (Nat.log 2 n + 1)))
  omega

/-- **Proposition 3 (`prop:soft2`, `main.tex:941`, worst-case bound)**:
`itrPassTotalCost ≤ 216 * (n² k² + m (log₂ n + 1) + k³ n)`. -/
theorem itrPass_runningTime_le_worstCase {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] (lam : ℚ)
    (S₀ : Fin k → Finset (Fin n)) :
    itrPassTotalCost G lam S₀ (BinaryHeap.Memory.opCost n) ≤
      216 * (n ^ 2 * k ^ 2 + totalEdges G * (Nat.log 2 n + 1) + k ^ 3 * n) := by
  have h1 := itrPass_runningTime_le hk G lam S₀
  have h2 := runtime_bound_le_worstCase (k := k) (m := totalEdges G) hn
    (itrPassMaxGroupCount_le_n G lam S₀)
  omega

/-! ### Asymptotic `IsBigO` Formulations of Propositions 2 and 3 -/

/-- A valid nonempty JWDS graph sequence input `(k, n, G, λ, S₀)` with `k ≥ 1`, `n ≥ 1` for
stating Mathlib `Asymptotics.IsBigO` bounds uniformly over all inputs. -/
structure JWDSRuntimeInput where
  /-- Number of graph snapshots `k ≥ 1`. -/
  k : ℕ
  /-- Number of vertices `n ≥ 1`. -/
  n : ℕ
  /-- Nonempty snapshot count hypothesis `1 ≤ k`. -/
  hk : 1 ≤ k
  /-- Nonempty vertex count hypothesis `1 ≤ n`. -/
  hn : 1 ≤ n
  /-- Snapshot graph sequence `G : Fin k → SimpleGraph (Fin n)`. -/
  graphs : Fin k → SimpleGraph (Fin n)
  /-- Decidable adjacency on every snapshot. -/
  decAdj : ∀ i, DecidableRel (graphs i).Adj
  /-- Rational Jaccard weight `λ`. -/
  lam : ℚ
  /-- Initial subgraph sequence `S₀` for `Itr`. -/
  initSubsets : Fin k → Finset (Fin n)

attribute [local instance] JWDSRuntimeInput.decAdj

/-- **Proposition 2 (`prop:soft1`, `IsBigO` form)**: `Grd` runs in
`O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` uniformly over all nonempty instances. -/
theorem grd_runningTime_isBigO :
    (fun x : JWDSRuntimeInput =>
      (grdTotalCost x.graphs x.lam (BinaryHeap.Memory.opCost x.n) : ℝ)) =O[⊤]
    (fun x : JWDSRuntimeInput =>
      ((x.n * x.k ^ 2 * grdMaxGroupCount x.graphs x.lam +
        totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 2 * x.n * (x.k + (Nat.log 2 x.n + 1)) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨43, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast grd_runningTime_le x.hk x.graphs x.lam

/-- **Proposition 2 (`prop:soft1`, worst-case `IsBigO` form)**: `Grd` runs in
`O(n² k² + m (log₂ n + 1) + k³ n)` uniformly over all nonempty instances. -/
theorem grd_runningTime_isBigO_worstCase :
    (fun x : JWDSRuntimeInput =>
      (grdTotalCost x.graphs x.lam (BinaryHeap.Memory.opCost x.n) : ℝ)) =O[⊤]
    (fun x : JWDSRuntimeInput =>
      ((x.n ^ 2 * x.k ^ 2 + totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 3 * x.n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨129, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast grd_runningTime_le_worstCase x.hk x.hn x.graphs x.lam

/-- **Proposition 2 (`prop:soft1`, with initial setup, `IsBigO` form)**: `Grd` including initial
heap setup runs in `O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` uniformly over all
nonempty instances. -/
theorem grdFull_runningTime_isBigO :
    (fun x : JWDSRuntimeInput =>
      (grdFullTotalCost x.graphs x.lam (BinaryHeap.Memory.opCost x.n) : ℝ)) =O[⊤]
    (fun x : JWDSRuntimeInput =>
      ((x.n * x.k ^ 2 * grdMaxGroupCount x.graphs x.lam +
        totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 2 * x.n * (x.k + (Nat.log 2 x.n + 1)) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨59, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast grdFull_runningTime_le x.hk x.hn x.graphs x.lam

/-- **Proposition 2 (`prop:soft1`, with initial setup, worst-case `IsBigO` form)**: `Grd`
including initial heap setup runs in `O(n² k² + m (log₂ n + 1) + k³ n)` uniformly over all
nonempty instances. -/
theorem grdFull_runningTime_isBigO_worstCase :
    (fun x : JWDSRuntimeInput =>
      (grdFullTotalCost x.graphs x.lam (BinaryHeap.Memory.opCost x.n) : ℝ)) =O[⊤]
    (fun x : JWDSRuntimeInput =>
      ((x.n ^ 2 * x.k ^ 2 + totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 3 * x.n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨177, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast grdFull_runningTime_le_worstCase x.hk x.hn x.graphs x.lam

/-- **Proposition 3 (`prop:soft2`, `IsBigO` form)**: a single outer iteration of `Itr` runs in
`O(n k² Δ + m (log₂ n + 1) + k² n (k + log₂ n + 1))` uniformly over all nonempty instances. -/
theorem itrPass_runningTime_isBigO :
    (fun x : JWDSRuntimeInput =>
      (itrPassTotalCost x.graphs x.lam x.initSubsets (BinaryHeap.Memory.opCost x.n) : ℝ)) =O[⊤]
    (fun x : JWDSRuntimeInput =>
      ((x.n * x.k ^ 2 * itrPassMaxGroupCount x.graphs x.lam x.initSubsets +
        totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 2 * x.n * (x.k + (Nat.log 2 x.n + 1)) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨72, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast itrPass_runningTime_le x.hk x.graphs x.lam x.initSubsets

/-- **Proposition 3 (`prop:soft2`, worst-case `IsBigO` form)**: a single outer iteration of `Itr`
runs in `O(n² k² + m (log₂ n + 1) + k³ n)` uniformly over all nonempty instances. -/
theorem itrPass_runningTime_isBigO_worstCase :
    (fun x : JWDSRuntimeInput =>
      (itrPassTotalCost x.graphs x.lam x.initSubsets (BinaryHeap.Memory.opCost x.n) : ℝ)) =O[⊤]
    (fun x : JWDSRuntimeInput =>
      ((x.n ^ 2 * x.k ^ 2 + totalEdges x.graphs * (Nat.log 2 x.n + 1) +
        x.k ^ 3 * x.n : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨216, Filter.eventually_top.mpr fun x => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast itrPass_runningTime_le_worstCase x.hk x.hn x.graphs x.lam x.initSubsets

/-! ### Unconditional Non-Degenerate Joint Witness on Example 1 (`toyGraphs`) -/

/-- Non-degenerate witness on Example 1 (`k = 3`, `n = 6`, `λ = 3/10`) confirming that
`GroupedPQState.Inv`, `GroupedPQState.selectGlobal_optimal`, `GroupedPQState.deleteVertex_inv`,
and `JWDSRuntimeInput` are jointly inhabited on the paper's concrete toy graph sequence. -/
theorem toyGraphs_groupedPQ_witness :
    ∃ st : GroupedPQState 3 6,
      st.Inv ToyExample.toyGraphs ∧
      (∃ i u δ, st.selectGlobal (3 / 10) = some ((i, u), δ) ∧
        u ∈ st.subsets i ∧
        (st.deleteVertex ToyExample.toyGraphs i u).Inv ToyExample.toyGraphs) := by
  let st := GroupedPQState.init ToyExample.toyGraphs ToyExample.toySubsets
  have hinv : st.Inv ToyExample.toyGraphs := GroupedPQState.init_inv _ _
  have hne : ∃ i : Fin 3, (st.subsets i).Nonempty :=
    ⟨0, ⟨0, ToyExample.zero_mem_toySubsets_zero⟩⟩
  obtain ⟨i, u, δ, hsel, huS, _⟩ := st.selectGlobal_optimal hinv (3 / 10) hne
  exact ⟨st, hinv, i, u, δ, hsel, huS, st.deleteVertex_inv hinv huS⟩

end Papers.arxiv_2308_15936
