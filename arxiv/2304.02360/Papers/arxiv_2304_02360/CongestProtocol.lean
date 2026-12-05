module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2304_02360.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CONGEST Protocol Implementation, 1-Sided Exactness, and Monte-Carlo Semantics

This module implements thresholded `color-BFS` as a concrete synchronous CONGEST protocol on
`Cslib.Distributed.LocalGraph.BroadcastProtocol` with message alphabet `Option V` (one vertex
identifier per edge per round, i.e., `O(log n)` bits), proves exact round-by-round equivalence
with `receivedIdsLayer` / `colorBFSDetects`, establishes 1-sided exactness (zero false positives)
and Eq. (1) (`eq:colBFS`) for unbounded `color-BFS`, and provides `PMF`-based Monte-Carlo
decision semantics (`DecidesCycleFamily`), independent repetition amplification, and reverse
Markov inequalities.

## Main definitions

* `Papers.arxiv_2304_02360.roundStart`: cumulative CONGEST round budget `∑ j < i, T j`.
* `Papers.arxiv_2304_02360.layeredBFSProtocol`: synchronous CONGEST `BroadcastProtocol` with
  message type `Option V` executing one thresholded layered BFS phase in `roundStart T k` rounds.
* `Papers.arxiv_2304_02360.DecidesCycleFamily`: 1-sided Monte-Carlo decision specification
  (Section 2.1 of `arXiv:2304.02360`).

## Main results

* `Papers.arxiv_2304_02360.layeredBFSProtocol_state_ids`: exact CONGEST simulation proving that
  `layeredBFSProtocol` computes `receivedIdsLayer G W layer T` in `∑ i < k, T i` rounds.
* `Papers.arxiv_2304_02360.colorBFSDetects_implies_hasCycle`: 1-sided exactness (zero false
  positives for all `k ≥ 2`).
* `Papers.arxiv_2304_02360.colorBFSRejectsAt_of_wellColored_cycle_no_abort`: completeness on a
  well-colored `2k`-cycle when no cycle vertex aborts.
* `Papers.arxiv_2304_02360.unboundedColorBFS_rounds_le`: Eq. (1) (`eq:colBFS`), bounding
  unbounded `color-BFS(k, W)` rounds by `2 * min (k * |W|) (∑ i < k, Δ ^ i)`.
* `Papers.arxiv_2304_02360.repeatDetect_true_ge_two_thirds`: Monte-Carlo repetition
  amplification via `Cslib.Probability.PMF.pi`.
-/

public section

namespace Papers.arxiv_2304_02360

open SimpleGraph Finset Cslib.Distributed.LocalGraph Cslib.Probability

/-! ### Cycle construction from a simple list of vertices -/

section CycleFromList

variable {V : Type*}

/-- Construct a `SimpleGraph.Copy (SimpleGraph.cycleGraph m) G` from an injective map
`f : Fin m → V` (`m ≥ 3`) whose cyclically adjacent vertices are adjacent in `G`. -/
def cycleCopyOfFn {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m) (f : Fin m → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph m) G where
  toHom := {
    toFun := f
    map_rel' := by
      intro a b hab
      rcases m with _ | _ | n
      · omega
      · omega
      · rw [SimpleGraph.cycleGraph_adj] at hab
        have hsucc : ∀ x y : Fin (n + 2), y - x = 1 →
            y = ⟨(x.val + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
          intro x y hyx
          have hy : y = x + 1 := by
            have h1 : y = 1 + x := eq_add_of_sub_eq hyx
            rw [add_comm 1 x] at h1
            exact h1
          subst hy
          ext
          dsimp only
          simp only [Fin.val_add, Fin.val_one']
          have h1 : 1 % (n + 2) = 1 := Nat.mod_eq_of_lt (by omega)
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        rcases hab with h | h
        · have ha := hsucc b a h
          rw [ha]
          exact (hadj b).symm
        · have hb := hsucc a b h
          rw [hb]
          exact hadj a
  }
  injective' := hinj

lemma cycleCopyOfFn_apply {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m) (f : Fin m → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (i : Fin m) :
    cycleCopyOfFn hm f hinj hadj i = f i := by
  rfl

/-- Construct a `SimpleGraph.Copy (SimpleGraph.cycleGraph L.length) G` from a `Nodup` list `L`
of length `≥ 3` with cyclic adjacency. -/
def cycleCopyOfList {G : SimpleGraph V} (L : List V) (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin L.length,
      G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩)) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph L.length) G :=
  cycleCopyOfFn hlen (fun i ↦ L.get i) (List.nodup_iff_injective_get.mp hnodup) hadj

lemma inCycle_of_list {G : SimpleGraph V} (L : List V) {m : ℕ} (hm : 3 ≤ m)
    (hlen : L.length = m) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin L.length,
      G.Adj (L.get i) (L.get ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by omega)⟩))
    {v : V} (hv : v ∈ L) :
    InCycle G m v := by
  subst hlen
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  exact inCycle_of_copy (cycleCopyOfList L hm hnodup hadj) ⟨i, rfl⟩

end CycleFromList

/-! ### Concrete CONGEST `BroadcastProtocol` for thresholded layered `color-BFS` -/

section CongestSchedule

/-- Cumulative CONGEST round budget prior to layer `i`: `roundStart T i = ∑ j < i, T j`. -/
def roundStart (T : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, T j

lemma roundStart_zero (T : ℕ → ℕ) : roundStart T 0 = 0 := by
  simp [roundStart]

lemma roundStart_succ (T : ℕ → ℕ) (i : ℕ) :
    roundStart T (i + 1) = roundStart T i + T i := by
  simp [roundStart, Finset.sum_range_succ]

lemma roundStart_mono (T : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    roundStart T i ≤ roundStart T j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hij)

/-- Find the active layer `i < k` transmitting in round `r`, if `r < roundStart T k`. -/
def activeLayer (T : ℕ → ℕ) (k r : ℕ) : Option ℕ :=
  (List.range k).find? fun i ↦ decide (roundStart T i ≤ r ∧ r < roundStart T (i + 1))

lemma activeLayer_eq_some_of_bounds {T : ℕ → ℕ} {k i r : ℕ} (hik : i < k)
    (hlo : roundStart T i ≤ r) (hhi : r < roundStart T (i + 1)) :
    activeLayer T k r = some i := by
  have huniq : ∀ j : ℕ, roundStart T j ≤ r ∧ r < roundStart T (j + 1) → j = i := by
    intro j ⟨hjlo, hjhi⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : roundStart T (j + 1) ≤ roundStart T i :=
        roundStart_mono T (Nat.succ_le_of_lt hlt)
      omega
    · have hle : roundStart T (i + 1) ≤ roundStart T j :=
        roundStart_mono T (Nat.succ_le_of_lt hgt)
      omega
  unfold activeLayer
  have hex : ∃ j ∈ List.range k,
      decide (roundStart T j ≤ r ∧ r < roundStart T (j + 1)) = true :=
    ⟨i, List.mem_range.mpr hik, decide_eq_true ⟨hlo, hhi⟩⟩
  cases hfind : (List.range k).find?
      (fun j ↦ decide (roundStart T j ≤ r ∧ r < roundStart T (j + 1))) with
  | none =>
    rw [List.find?_eq_none] at hfind
    obtain ⟨j, hjmem, hjtrue⟩ := hex
    exact absurd hjtrue (hfind j hjmem)
  | some j =>
    have hj_bool : decide (roundStart T j ≤ r ∧ r < roundStart T (j + 1)) = true :=
      List.find?_some (p := fun a ↦ decide (roundStart T a ≤ r ∧ r < roundStart T (a + 1))) hfind
    have hj := of_decide_eq_true hj_bool
    rw [huniq j hj]

/-- Deterministic canonical ordering of a `Finset V` induced by a bijection
`e : V ≃ Fin (Fintype.card V)`. -/
def finsetToOrderedList {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V)) (s : Finset V) :
    List V :=
  ((s.image e).sort (· ≤ ·)).map e.symm

lemma length_finsetToOrderedList {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V))
    (s : Finset V) :
    (finsetToOrderedList e s).length = s.card := by
  simp [finsetToOrderedList, Finset.length_sort, Finset.card_image_of_injective _ e.injective]

lemma mem_finsetToOrderedList_iff {V : Type*} [Fintype V] (e : V ≃ Fin (Fintype.card V))
    (s : Finset V) (v : V) :
    v ∈ finsetToOrderedList e s ↔ v ∈ s := by
  simp only [finsetToOrderedList, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩
    simpa using hu
  · intro hv
    exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩

end CongestSchedule

section CongestProtocol

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initial local input of a vertex in `layeredBFSProtocol`. -/
@[ext]
structure LayeredBFSInput (V : Type*) where
  /-- Unique vertex identifier. -/
  id : V
  /-- Whether the vertex belongs to the initiating source set `W`. -/
  inSource : Bool
  /-- Assigned layer color (`some 0`, ..., `some k`, or `none`). -/
  layer : Option ℕ

/-- Local state of a vertex during `layeredBFSProtocol`. -/
@[ext]
structure LayeredBFSState (V : Type*) where
  /-- Assigned layer color (constant throughout the execution). -/
  layer : Option ℕ
  /-- Set of source identifiers accumulated so far. -/
  ids : Finset V

/-- Synchronous CONGEST `BroadcastProtocol` (message type `Option V`, i.e., one vertex ID per
edge per round) executing one thresholded layered `color-BFS` phase for `k` layers with
thresholds `T`. -/
def layeredBFSProtocol (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ) (k : ℕ) :
    BroadcastProtocol (LayeredBFSInput V) (LayeredBFSState V) (Option V) (Finset V) where
  init inp :=
    { layer := inp.layer
      ids := if inp.layer = some 0 ∧ inp.inSource then {inp.id} else ∅ }
  send r st :=
    match activeLayer T k r with
    | none => none
    | some i =>
        if st.layer = some i ∧ st.ids.card ≤ T i then
          (finsetToOrderedList e st.ids)[r - roundStart T i]?
        else none
  recv r st msgs :=
    match activeLayer T k r with
    | none => st
    | some i =>
        if st.layer = some (i + 1) then
          { layer := st.layer
            ids := st.ids ∪ (msgs.filterMap id).toFinset }
        else st
  output st := st.ids

/-- Input profile for `layeredBFSProtocol` determined by source set `W` and layer map `layer`. -/
def layeredBFSInputOf (W : Finset V) (layer : V → Option ℕ) (v : V) : LayeredBFSInput V :=
  { id := v, inSource := decide (v ∈ W), layer := layer v }

private lemma layeredBFSProtocol_recv_layer (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ) (k : ℕ)
    (r : ℕ) (st : LayeredBFSState V) (msgs : Multiset (Option V)) :
    ((layeredBFSProtocol e T k).recv r st msgs).layer = st.layer := by
  dsimp only [layeredBFSProtocol]
  cases activeLayer T k r with
  | none => rfl
  | some i =>
    dsimp only
    split_ifs <;> rfl

private lemma layeredBFSProtocol_state_layer (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ) (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (layer : V → Option ℕ)
    (r : ℕ) (v : V) :
    ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer) r v).layer = layer v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, layeredBFSProtocol_recv_layer]
    exact ih v

private lemma layeredBFSProtocol_recv_ids_of_active (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ)
    (k r i : ℕ) (hact : activeLayer T k r = some i) (st : LayeredBFSState V)
    (msgs : Multiset (Option V)) :
    ((layeredBFSProtocol e T k).recv r st msgs).ids =
      if st.layer = some (i + 1) then st.ids ∪ (msgs.filterMap id).toFinset else st.ids := by
  dsimp only [layeredBFSProtocol]
  rw [hact]
  dsimp only
  split_ifs <;> rfl

private lemma layeredBFSProtocol_send_of_active (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ)
    (k r i : ℕ) (hact : activeLayer T k r = some i) (st : LayeredBFSState V) :
    (layeredBFSProtocol e T k).send r st =
      if st.layer = some i ∧ st.ids.card ≤ T i then
        (finsetToOrderedList e st.ids)[r - roundStart T i]?
      else none := by
  dsimp only [layeredBFSProtocol]
  rw [hact]

private lemma layeredBFSProtocol_window_step (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ) (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (layer : V → Option ℕ)
    {i : ℕ} (hik : i < k)
    (hstart : ∀ v : V,
      ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer) (roundStart T i) v).ids =
        if ∃ j ≤ i, layer v = some j then
          match layer v with
          | some j => receivedIdsLayer G W layer T j v
          | none => ∅
        else ∅) :
    ∀ t ≤ T i, ∀ v : V,
      ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
          (roundStart T i + t) v).ids =
        if layer v = some (i + 1) then
          ((G.neighborFinset v).filter fun u ↦ layer u = some i).biUnion fun u ↦
            ((finsetToOrderedList e (forwardedIdsLayer G W layer T i u)).take t).toFinset
        else
          ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
            (roundStart T i) v).ids := by
  intro t ht
  induction t with
  | zero =>
    intro v
    simp only [Nat.add_zero, List.take_zero, List.toFinset_nil]
    split_ifs with hv
    · rw [hstart v]
      have hnot : ¬ ∃ j ≤ i, layer v = some j := by
        rintro ⟨j, hjle, hj⟩
        rw [hv] at hj
        have := Option.some.inj hj
        omega
      simp only [hnot, ↓reduceIte]
      ext x
      simp
    · rfl
  | succ t ih =>
    intro v
    have ht_lt : t < T i := Nat.lt_of_succ_le ht
    have ht_le : t ≤ T i := Nat.le_of_lt ht_lt
    have hact : activeLayer T k (roundStart T i + t) = some i :=
      activeLayer_eq_some_of_bounds hik (Nat.le_add_right _ _)
        (by rw [roundStart_succ]; omega)
    have hlayer_v : ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
        (roundStart T i + t) v).layer = layer v :=
      layeredBFSProtocol_state_layer e T k G W layer (roundStart T i + t) v
    rw [show roundStart T i + (t + 1) = (roundStart T i + t) + 1 by omega]
    rw [BroadcastProtocol.state_succ,
      layeredBFSProtocol_recv_ids_of_active e T k (roundStart T i + t) i hact, hlayer_v]
    split_ifs with hv
    · have ihv := ih ht_le v
      simp only [hv, ↓reduceIte] at ihv
      rw [ihv]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Multiset.mem_toFinset, Multiset.mem_filterMap, Multiset.mem_map, id_eq]
      constructor
      · rintro (⟨u, hu, hxu⟩ | ⟨m, ⟨u, hu_mem, hsend⟩, rfl⟩)
        · refine ⟨u, hu, ?_⟩
          rw [List.mem_toFinset] at hxu ⊢
          rw [List.mem_take_iff_getElem] at hxu ⊢
          obtain ⟨idx, hidx, hget⟩ := hxu
          exact ⟨idx, by omega, hget⟩
        · have hlayer_u : ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
              (roundStart T i + t) u).layer = layer u :=
            layeredBFSProtocol_state_layer e T k G W layer (roundStart T i + t) u
          rw [layeredBFSProtocol_send_of_active e T k (roundStart T i + t) i hact, hlayer_u]
            at hsend
          split_ifs at hsend with hcond
          · rcases hcond with ⟨hu_layer, hu_card⟩
            have ihu := ih ht_le u
            have hne : layer u ≠ some (i + 1) := by rw [hu_layer]; simp
            simp only [hne, ↓reduceIte] at ihu
            have hu_ids : ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
                (roundStart T i + t) u).ids = receivedIdsLayer G W layer T i u := by
              rw [ihu, hstart u]
              simp [hu_layer]
            rw [hu_ids] at hsend hu_card
            have hfwd : forwardedIdsLayer G W layer T i u = receivedIdsLayer G W layer T i u := by
              rw [forwardedIdsLayer_eq_ite]
              simp [hu_card]
            rw [← hfwd, Nat.add_sub_cancel_left] at hsend
            refine ⟨u, ⟨hu_mem, hu_layer⟩, ?_⟩
            rw [List.mem_toFinset, List.mem_take_iff_getElem]
            obtain ⟨hslot, hval⟩ := List.getElem?_eq_some_iff.mp hsend
            exact ⟨t, by omega, hval⟩
      · rintro ⟨u, ⟨hu_mem, hu_layer⟩, hxu⟩
        rw [List.mem_toFinset, List.mem_take_iff_getElem] at hxu
        obtain ⟨idx, hidx, hval⟩ := hxu
        by_cases hidx_lt : idx < t
        · left
          refine ⟨u, ⟨hu_mem, hu_layer⟩, ?_⟩
          rw [List.mem_toFinset, List.mem_take_iff_getElem]
          exact ⟨idx, by omega, hval⟩
        · right
          have hidx_eq : idx = t := by omega
          subst idx
          refine ⟨some x, ⟨u, hu_mem, ?_⟩, rfl⟩
          have hlayer_u : ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
              (roundStart T i + t) u).layer = layer u :=
            layeredBFSProtocol_state_layer e T k G W layer (roundStart T i + t) u
          have ihu := ih ht_le u
          have hne : layer u ≠ some (i + 1) := by rw [hu_layer]; simp
          simp only [hne, ↓reduceIte] at ihu
          have hu_ids : ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer)
              (roundStart T i + t) u).ids = receivedIdsLayer G W layer T i u := by
            rw [ihu, hstart u]
            simp [hu_layer]
          have hcard_pos : 0 < (forwardedIdsLayer G W layer T i u).card := by
            rw [← length_finsetToOrderedList e]
            omega
          have hu_card : (receivedIdsLayer G W layer T i u).card ≤ T i := by
            by_contra hgt
            rw [forwardedIdsLayer_eq_ite] at hcard_pos
            simp [hgt] at hcard_pos
          have hfwd : forwardedIdsLayer G W layer T i u = receivedIdsLayer G W layer T i u := by
            rw [forwardedIdsLayer_eq_ite]
            simp [hu_card]
          rw [layeredBFSProtocol_send_of_active e T k (roundStart T i + t) i hact, hlayer_u, hu_ids]
          simp only [hu_layer, hu_card, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [← hfwd]
          exact List.getElem?_eq_some_iff.mpr ⟨by omega, hval⟩
    · have ihv := ih ht_le v
      simp only [hv, ↓reduceIte] at ihv
      exact ihv

/-- Exact CONGEST simulation theorem: after `roundStart T i = ∑ j < i, T j` rounds of
`layeredBFSProtocol` (passing at most one vertex ID per edge per round), every vertex at layer
`j ≤ i` holds `receivedIdsLayer G W layer T j v`, and every vertex at layer `> i` holds `∅`. -/
theorem layeredBFSProtocol_state_ids (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ) (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (layer : V → Option ℕ)
    {i : ℕ} (hik : i ≤ k) (v : V) :
    ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer) (roundStart T i) v).ids =
      if ∃ j ≤ i, layer v = some j then
        match layer v with
        | some j => receivedIdsLayer G W layer T j v
        | none => ∅
      else ∅ := by
  induction i generalizing v with
  | zero =>
    rw [roundStart_zero, BroadcastProtocol.state_zero]
    dsimp only [layeredBFSProtocol, layeredBFSInputOf]
    by_cases hv : layer v = some 0
    · simp [hv, receivedIdsLayer_zero]
    · simp [hv]
  | succ i ih =>
    rw [roundStart_succ]
    have hwin := layeredBFSProtocol_window_step e T k G W layer
      (Nat.lt_of_succ_le hik) (ih (Nat.le_of_lt (Nat.lt_of_succ_le hik))) (T i) le_rfl v
    rw [hwin]
    by_cases hv : layer v = some (i + 1)
    · have hex : ∃ j ≤ i + 1, some (i + 1) = some j := ⟨i + 1, le_rfl, rfl⟩
      simp only [hv, ↓reduceIte, receivedIdsLayer_succ, hex]
      refine Finset.biUnion_congr rfl fun u _ ↦ ?_
      have hlen : (finsetToOrderedList e (forwardedIdsLayer G W layer T i u)).length ≤ T i := by
        rw [length_finsetToOrderedList]
        exact card_forwardedIdsLayer_le G W layer T i u
      rw [List.take_of_length_le hlen]
      ext x
      simp [mem_finsetToOrderedList_iff]
    · simp only [hv, ↓reduceIte]
      rw [ih (Nat.le_of_lt (Nat.lt_of_succ_le hik)) v]
      have heqv : (∃ j ≤ i, layer v = some j) ↔ (∃ j ≤ i + 1, layer v = some j) := by
        constructor
        · rintro ⟨j, hjle, hj⟩
          exact ⟨j, by omega, hj⟩
        · rintro ⟨j, hjle, hj⟩
          by_cases hjeq : j = i + 1
          · subst hjeq
            exact absurd hj hv
          · exact ⟨j, by omega, hj⟩
      simp [heqv]

/-- At the end of `roundStart T k = ∑ i < k, T i` CONGEST rounds, `layeredBFSProtocol` outputs
`receivedIdsLayer G W layer T k v` at every vertex `v` of layer `k`. -/
theorem layeredBFSProtocol_run_eq (e : V ≃ Fin (Fintype.card V)) (T : ℕ → ℕ) (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (layer : V → Option ℕ)
    {v : V} (hv : layer v = some k) :
    (layeredBFSProtocol e T k).run G (layeredBFSInputOf W layer) (roundStart T k) v =
      receivedIdsLayer G W layer T k v := by
  change ((layeredBFSProtocol e T k).state G (layeredBFSInputOf W layer) (roundStart T k) v).ids =
    receivedIdsLayer G W layer T k v
  rw [layeredBFSProtocol_state_ids e T k G W layer le_rfl v]
  simp [hv]

end CongestProtocol

/-! ### 1-Sided exactness (zero false positives) and completeness on well-colored cycles -/

section ColorBFSExactness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every identifier `w` received by `v` at layer `i` arrives along a non-aborted well-colored
chain `c : Fin (i + 1) → V` starting at `c 0 = w ∈ W` and ending at `c i = v`. -/
theorem exists_nonAborted_chain_of_mem_receivedIdsLayer {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {layer : V → Option ℕ} {T : ℕ → ℕ} {i : ℕ} {v w : V}
    (hw : w ∈ receivedIdsLayer G W layer T i v) :
    ∃ c : Fin (i + 1) → V,
      c 0 = w ∧
      c ⟨i, by omega⟩ = v ∧
      w ∈ W ∧
      (∀ j : Fin (i + 1), layer (c j) = some j.val) ∧
      (∀ (j : ℕ) (h : j < i), G.Adj (c ⟨j, by omega⟩) (c ⟨j + 1, by omega⟩)) ∧
      (∀ (j : ℕ) (h : j < i),
        (receivedIdsLayer G W layer T j (c ⟨j, by omega⟩)).card ≤ T j ∧
        w ∈ forwardedIdsLayer G W layer T j (c ⟨j, by omega⟩)) := by
  induction i generalizing v with
  | zero =>
    rw [receivedIdsLayer_zero] at hw
    split_ifs at hw with hcond
    · rw [Finset.mem_singleton] at hw
      subst hw
      refine ⟨fun _ ↦ w, rfl, rfl, hcond.2, ?_, ?_, ?_⟩
      · intro j
        have hj : j.val = 0 := by omega
        rw [hj, hcond.1]
      · intro j h; omega
      · intro j h; omega
    · simp at hw
  | succ i ih =>
    rw [receivedIdsLayer_succ] at hw
    split_ifs at hw with hv
    · rw [Finset.mem_biUnion] at hw
      obtain ⟨u, hu_mem, hwu_fwd⟩ := hw
      obtain ⟨hu_adj, _⟩ := Finset.mem_filter.mp hu_mem
      have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu_adj).symm
      have hcard_u : (receivedIdsLayer G W layer T i u).card ≤ T i := by
        by_contra hgt
        rw [forwardedIdsLayer_eq_ite] at hwu_fwd
        simp [hgt] at hwu_fwd
      have hwu_rec : w ∈ receivedIdsLayer G W layer T i u :=
        forwardedIdsLayer_subset_receivedIdsLayer G W layer T i u hwu_fwd
      obtain ⟨c, hc0, hci, hwW, hcol, hstep, hno⟩ := ih hwu_rec
      let c' : Fin (i + 2) → V := fun j ↦
        if h : j.val ≤ i then c ⟨j.val, by omega⟩ else v
      refine ⟨c', ?_, ?_, hwW, ?_, ?_, ?_⟩
      · simpa [c'] using hc0
      · simp [c']
      · intro j
        dsimp only [c']
        split_ifs with h
        · exact hcol ⟨j.val, by omega⟩
        · have hj : j.val = i + 1 := by omega
          rw [hj, hv]
      · intro j hj
        dsimp only [c']
        by_cases hji : j < i
        · have h1 : j ≤ i := by omega
          have h2 : j + 1 ≤ i := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hstep j hji
        · have hjeq : j = i := by omega
          subst hjeq
          have h1 : j ≤ j := le_rfl
          have h2 : ¬ (j + 1 ≤ j) := by omega
          simp only [h1, h2, ↓reduceDIte, hci]
          exact hadj
      · intro j hj
        dsimp only [c']
        have h1 : j ≤ i := by omega
        simp only [h1, ↓reduceDIte]
        by_cases hji : j < i
        · exact hno j hji
        · have hjeq : j = i := by omega
          subst hjeq
          rw [hci]
          exact ⟨hcard_u, hwu_fwd⟩
    · simp at hw

/-- 1-sided exactness at a rejecting vertex: if `colorBFSRejectsAt G k W col T v` (`k ≥ 2`), then
there exists `w ∈ W` and a `2k`-cycle passing through `w` (at `0`) and `v` (at `k`). -/
theorem colorBFSRejectsAt_implies_exists_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {W : Finset V} {col : V → Option (Fin (2 * k))} {T : ℕ → ℕ} {v : V}
    (hrej : colorBFSRejectsAt G k W col T v) :
    ∃ (w : V) (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G),
      w ∈ W ∧ f ⟨0, by omega⟩ = w ∧ f ⟨k, by omega⟩ = v := by
  obtain ⟨w, hw⟩ := hrej
  obtain ⟨hwL, hwR⟩ := Finset.mem_inter.mp hw
  obtain ⟨cL, hcL0, hcLk, hwW, hcolL, hadjL, _⟩ :=
    exists_nonAborted_chain_of_mem_receivedIdsLayer hwL
  obtain ⟨cR, hcR0, hcRk, _, hcolR, hadjR, _⟩ :=
    exists_nonAborted_chain_of_mem_receivedIdsLayer hwR
  let f : Fin (2 * k) → V := fun j ↦
    if h : j.val ≤ k then cL ⟨j.val, by omega⟩
    else cR ⟨2 * k - j.val, by omega⟩
  have hf_col : ∀ j : Fin (2 * k), col (f j) = some j := by
    intro j
    have hjlt := j.isLt
    dsimp only [f]
    split_ifs with h
    · have hl := (leftLayer_eq_some_iff (k := k) (col := col) (v := cL ⟨j.val, by omega⟩) h).mp
        (hcolL ⟨j.val, by omega⟩)
      obtain ⟨j', hj', hval⟩ := hl
      have : j' = j := Fin.ext hval
      rwa [this] at hj'
    · have hi0 : 0 < 2 * k - j.val := by omega
      have hik : 2 * k - j.val ≤ k := by omega
      have hr := (rightLayer_eq_some_of_pos hi0 hik).mp (hcolR ⟨2 * k - j.val, by omega⟩)
      have heq : (⟨2 * k - (2 * k - j.val), by omega⟩ : Fin (2 * k)) = j := by
        ext; dsimp only; omega
      rwa [heq] at hr
  have hinj : Function.Injective f := by
    intro a b hab
    have hc := congrArg col hab
    rw [hf_col a, hf_col b] at hc
    exact Option.some.inj hc
  have hadj : ∀ i : Fin (2 * k),
      G.Adj (f i) (f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hilt := i.isLt
    by_cases hlt : i.val < k
    · have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : i.val ≤ k := by omega
      have h2 : (i.val + 1) % (2 * k) ≤ k := by omega
      dsimp only [f]
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (⟨(i.val + 1) % (2 * k), by omega⟩ : Fin (k + 1)) = ⟨i.val + 1, by omega⟩ := by
        ext; dsimp only; exact hmod
      rw [hidx]
      exact hadjL i.val hlt
    · by_cases heq : i.val = k
      · have hmod : (i.val + 1) % (2 * k) = k + 1 := by
          rw [heq]
          exact Nat.mod_eq_of_lt (by omega)
        have h1 : i.val ≤ k := by omega
        have h2 : ¬ ((i.val + 1) % (2 * k) ≤ k) := by omega
        dsimp only [f]
        simp only [h1, h2, ↓reduceDIte]
        have hidx1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by
          ext; dsimp only; exact heq
        have hidx2 : (⟨2 * k - (i.val + 1) % (2 * k), by omega⟩ : Fin (k + 1)) =
            ⟨k - 1, by omega⟩ := by ext; dsimp only; omega
        rw [hidx1, hidx2, hcLk, ← hcRk]
        have hstep := hadjR (k - 1) (by omega)
        have hkk : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by
          ext; dsimp only; omega
        rw [hkk] at hstep
        exact hstep.symm
      · by_cases hlast : i.val + 1 = 2 * k
        · have hmod : (i.val + 1) % (2 * k) = 0 := by rw [hlast, Nat.mod_self]
          have h1 : ¬ (i.val ≤ k) := by omega
          have h2 : (i.val + 1) % (2 * k) ≤ k := by omega
          dsimp only [f]
          simp only [h1, h2, ↓reduceDIte]
          have hidx1 : (⟨2 * k - i.val, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ := by
            ext; dsimp only; omega
          have hidx2 : (⟨(i.val + 1) % (2 * k), by omega⟩ : Fin (k + 1)) = 0 := by
            ext; dsimp only; exact hmod
          rw [hidx1, hidx2, hcL0, ← hcR0]
          exact (hadjR 0 (by omega)).symm
        · have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : ¬ (i.val ≤ k) := by omega
          have h2 : ¬ ((i.val + 1) % (2 * k) ≤ k) := by omega
          dsimp only [f]
          simp only [h1, h2, ↓reduceDIte]
          have hstep := hadjR (2 * k - (i.val + 1)) (by omega)
          have hidx1 : (⟨2 * k - i.val, by omega⟩ : Fin (k + 1)) =
              ⟨2 * k - (i.val + 1) + 1, by omega⟩ := by ext; dsimp only; omega
          have hidx2 : (⟨2 * k - (i.val + 1) % (2 * k), by omega⟩ : Fin (k + 1)) =
              ⟨2 * k - (i.val + 1), by omega⟩ := by ext; dsimp only; omega
          rw [hidx1, hidx2]
          exact hstep.symm
  refine ⟨w, cycleCopyOfFn (by omega) f hinj hadj, hwW, ?_, ?_⟩
  · simpa [cycleCopyOfFn_apply, f] using hcL0
  · simp [cycleCopyOfFn_apply, f, hcLk]

/-- 1-sided exactness: `colorBFSDetects` implies the existence of a `2k`-cycle (`k ≥ 2`). -/
theorem colorBFSDetects_implies_hasCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {W : Finset V} {col : V → Option (Fin (2 * k))} {T : ℕ → ℕ}
    (hdet : colorBFSDetects G k W col T) :
    HasCycle G (2 * k) := by
  obtain ⟨v, hv⟩ := hdet
  obtain ⟨_, f, _, _, _⟩ := colorBFSRejectsAt_implies_exists_cycle hk hv
  exact hasCycle_of_copy f

/-- Zero false positives: on any `C_{2k}`-free graph (`k ≥ 2`), `color-BFS` never rejects. -/
theorem not_colorBFSDetects_of_cycleFree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {W : Finset V} {col : V → Option (Fin (2 * k))} {T : ℕ → ℕ}
    (hfree : CycleFree G (2 * k)) :
    ¬ colorBFSDetects G k W col T :=
  fun hdet ↦ not_hasCycle_of_cycleFree hfree (colorBFSDetects_implies_hasCycle hk hdet)

/-- Propagation along a non-aborted layered path: if `c : Fin (m + 1) → V` has `c 0 ∈ W`,
`layer (c j) = some j`, consecutive adjacencies, and none of `c 0, ..., c (m - 1)` abort, then
`c 0 ∈ receivedIdsLayer G W layer T m (c m)`. -/
theorem mem_receivedIdsLayer_of_nonAborted_chain {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {layer : V → Option ℕ} {T : ℕ → ℕ} {m : ℕ} (c : Fin (m + 1) → V)
    (h0W : c 0 ∈ W)
    (hcol : ∀ j : Fin (m + 1), layer (c j) = some j.val)
    (hadj : ∀ (j : ℕ) (h : j < m), G.Adj (c ⟨j, by omega⟩) (c ⟨j + 1, by omega⟩))
    (hno : ∀ (j : ℕ) (h : j < m),
      (receivedIdsLayer G W layer T j (c ⟨j, by omega⟩)).card ≤ T j) :
    c 0 ∈ receivedIdsLayer G W layer T m (c ⟨m, by omega⟩) := by
  induction m with
  | zero =>
    rw [receivedIdsLayer_zero]
    have hc0 : layer (c 0) = some 0 := hcol 0
    simp [hc0, h0W]
  | succ m ih =>
    let c' : Fin (m + 1) → V := fun j ↦ c ⟨j.val, by omega⟩
    have hrec : c 0 ∈ receivedIdsLayer G W layer T m (c ⟨m, by omega⟩) :=
      ih c' h0W (fun j ↦ hcol ⟨j.val, by omega⟩)
        (fun j hj ↦ hadj j (by omega)) (fun j hj ↦ hno j (by omega))
    have hfwd : c 0 ∈ forwardedIdsLayer G W layer T m (c ⟨m, by omega⟩) := by
      rw [forwardedIdsLayer_eq_ite]
      simp [hno m (by omega), hrec]
    exact forwardedIdsLayer_subset_receivedIdsLayer_succ
      (hadj m (by omega)) (hcol ⟨m, by omega⟩) (hcol ⟨m + 1, by omega⟩) hfwd

/-- Completeness on a well-colored `2k`-cycle: if `f` is a `2k`-cycle (`k ≥ 2`) with `f 0 ∈ W`,
`col (f j) = some j` for all `j`, `1 ≤ T 0`, and no intermediate cycle node `f i` or `f (2k - i)`
(`1 ≤ i ≤ k - 1`) aborts, then `f k` rejects in `color-BFS(k, W)`. -/
theorem colorBFSRejectsAt_of_wellColored_cycle_no_abort {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {W : Finset V} {col : V → Option (Fin (2 * k))} {T : ℕ → ℕ}
    (hT0 : 1 ≤ T 0) (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (hf0W : f ⟨0, by omega⟩ ∈ W)
    (hcol : ∀ j : Fin (2 * k), col (f j) = some j)
    (hnoL : ∀ (i : ℕ) (_ : 0 < i) (hik : i < k),
      (receivedIdsLayer G W (leftLayer k col) T i (f ⟨i, by omega⟩)).card ≤ T i)
    (hnoR : ∀ (i : ℕ) (hi0 : 0 < i) (hik : i < k),
      (receivedIdsLayer G W (rightLayer k col) T i (f ⟨2 * k - i, by omega⟩)).card ≤ T i) :
    colorBFSRejectsAt G k W col T (f ⟨k, by omega⟩) := by
  have hL : f ⟨0, by omega⟩ ∈
      receivedIdsLayer G W (leftLayer k col) T k (f ⟨k, by omega⟩) := by
    let cL : Fin (k + 1) → V := fun j ↦ f ⟨j.val, by omega⟩
    refine mem_receivedIdsLayer_of_nonAborted_chain cL hf0W ?_ ?_ ?_
    · intro j
      exact (leftLayer_eq_some_iff (by omega)).mpr ⟨⟨j.val, by omega⟩, hcol _, rfl⟩
    · intro j hj
      exact f.toHom.map_rel (cycleGraph_adj_succ (by omega) (by omega))
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [receivedIdsLayer_zero]
        split_ifs <;> simp [hT0]
      · exact hnoL j (by omega) hj
  have hR : f ⟨0, by omega⟩ ∈
      receivedIdsLayer G W (rightLayer k col) T k (f ⟨k, by omega⟩) := by
    let cR : Fin (k + 1) → V := fun j ↦
      if h : j.val = 0 then f ⟨0, by omega⟩ else f ⟨2 * k - j.val, by omega⟩
    have hcRk : cR ⟨k, by omega⟩ = f ⟨k, by omega⟩ := by
      dsimp only [cR]
      have hne : ¬ (k = 0) := by omega
      simp only [hne, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    have hcR0 : cR 0 = f ⟨0, by omega⟩ := by simp [cR]
    rw [← hcRk, ← hcR0]
    refine mem_receivedIdsLayer_of_nonAborted_chain cR (by simpa [hcR0] using hf0W) ?_ ?_ ?_
    · intro j
      dsimp only [cR]
      split_ifs with hj0
      · rw [hj0]
        exact (rightLayer_eq_some_zero_iff (by omega)).mpr (hcol _)
      · exact (rightLayer_eq_some_of_pos (by omega) (by omega)).mpr (hcol _)
    · intro j hj
      dsimp only [cR]
      by_cases hj0 : j = 0
      · subst hj0
        have hne : ¬ ((0 + 1 : ℕ) = 0) := by omega
        simp only [↓reduceDIte, hne]
        exact f.toHom.map_rel (cycleGraph_adj_zero_last (by omega))
      · have hne1 : ¬ (j = 0) := hj0
        have hne2 : ¬ (j + 1 = 0) := by omega
        simp only [hne1, hne2, ↓reduceDIte]
        have hadj := cycleGraph_adj_succ (m := 2 * k) (j := 2 * k - (j + 1))
          (by omega) (by omega)
        have hidx : (⟨2 * k - (j + 1) + 1, by omega⟩ : Fin (2 * k)) =
            ⟨2 * k - j, by omega⟩ := by ext; dsimp only; omega
        rw [hidx] at hadj
        exact (f.toHom.map_rel hadj).symm
    · intro j hj
      dsimp only [cR]
      split_ifs with hj0
      · subst hj0
        rw [receivedIdsLayer_zero]
        split_ifs <;> simp [hT0]
      · exact hnoR j (by omega) hj
  exact ⟨f ⟨0, by omega⟩, Finset.mem_inter.mpr ⟨hL, hR⟩⟩

end ColorBFSExactness

/-! ### Unbounded `color-BFS` and Eq. (1) (`eq:colBFS`) -/

section UnboundedColorBFS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unbounded threshold schedule `T_unb i = min |W| (Δ ^ i)` on a graph of max degree `Δ`. -/
def unboundedThresh (wCard Δ i : ℕ) : ℕ :=
  min wCard (Δ ^ i)

/-- Every vertex at layer `i` in a graph of maximum degree `Δ` receives at most
`min |W| (Δ ^ i)` identifiers in `color-BFS(k, W)` (so no vertex ever aborts under
`unboundedThresh W.card Δ`). -/
theorem card_receivedIdsLayer_le_unboundedThresh {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v : V, G.degree v ≤ Δ)
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) :
    (receivedIdsLayer G W layer T i v).card ≤ unboundedThresh W.card Δ i := by
  have hleW : (receivedIdsLayer G W layer T i v).card ≤ W.card :=
    Finset.card_le_card (receivedIdsLayer_subset_sources G W layer T i v)
  have hlePow : ∀ (j : ℕ) (x : V), (receivedIdsLayer G W layer T j x).card ≤ Δ ^ j := by
    intro j
    induction j with
    | zero =>
      intro x
      rw [receivedIdsLayer_zero, pow_zero]
      split_ifs <;> simp
    | succ j ih =>
      intro x
      rw [receivedIdsLayer_succ]
      split_ifs
      · calc (((G.neighborFinset x).filter fun u ↦ layer u = some j).biUnion
              fun u ↦ forwardedIdsLayer G W layer T j u).card
            ≤ ∑ u ∈ (G.neighborFinset x).filter fun u ↦ layer u = some j,
                (forwardedIdsLayer G W layer T j u).card := Finset.card_biUnion_le
          _ ≤ ∑ u ∈ (G.neighborFinset x).filter fun u ↦ layer u = some j, Δ ^ j := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              exact (Finset.card_le_card
                (forwardedIdsLayer_subset_receivedIdsLayer G W layer T j u)).trans (ih u)
          _ = ((G.neighborFinset x).filter fun u ↦ layer u = some j).card * Δ ^ j := by
              simp
          _ ≤ G.degree x * Δ ^ j := by
              have hsub : ((G.neighborFinset x).filter fun u ↦ layer u = some j).card ≤
                  (G.neighborFinset x).card := Finset.card_filter_le _ _
              simpa [SimpleGraph.card_neighborFinset_eq_degree] using
                Nat.mul_le_mul_right (Δ ^ j) hsub
          _ ≤ Δ * Δ ^ j := Nat.mul_le_mul_right (Δ ^ j) (hΔ x)
          _ = Δ ^ (j + 1) := by rw [pow_succ']
      · simp
  exact le_min hleW (hlePow i v)

/-- **Equation (1)** (`eq:colBFS`, Section 2.1 of `arXiv:2304.02360`): the total CONGEST round
count `2 * roundStart (unboundedThresh |W| Δ) k` of unbounded two-half `color-BFS(k, W)` is at
most `2 * k * |W|` and at most `2 * ∑ i < k, Δ ^ i` (hence `≤ 4 * Δ ^ (k - 1)` when `Δ ≥ 2`,
and `≤ 2 * k * Δ ^ (k - 1)` for all `k ≥ 1, Δ ≥ 1`). -/
theorem unboundedColorBFS_rounds_le (k wCard Δ : ℕ) :
    2 * roundStart (unboundedThresh wCard Δ) k ≤ 2 * (k * wCard) ∧
    2 * roundStart (unboundedThresh wCard Δ) k ≤ 2 * (∑ i ∈ Finset.range k, Δ ^ i) := by
  constructor
  · have h1 : roundStart (unboundedThresh wCard Δ) k ≤ k * wCard := by
      calc roundStart (unboundedThresh wCard Δ) k
          = ∑ i ∈ Finset.range k, min wCard (Δ ^ i) := rfl
        _ ≤ ∑ _i ∈ Finset.range k, wCard := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = k * wCard := by simp
    omega
  · have h2 : roundStart (unboundedThresh wCard Δ) k ≤ ∑ i ∈ Finset.range k, Δ ^ i :=
      Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    omega

/-- Geometric-series bound: for `Δ ≥ 2` and `k ≥ 1`, `∑ i < k, Δ ^ i ≤ 2 * Δ ^ (k - 1)`. -/
lemma sum_pow_le_two_mul_pow_pred {Δ k : ℕ} (hΔ : 2 ≤ Δ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range k, Δ ^ i ≤ 2 * Δ ^ (k - 1) := by
  have hgeom : (Δ - 1) * ∑ i ∈ Finset.range k, Δ ^ i + 1 = Δ ^ k := by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp; omega
      · rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih (by omega)]
        have h1 : (Δ - 1) * Δ ^ (m + 1) + Δ ^ (m + 1) = Δ * Δ ^ (m + 1) := by
          calc (Δ - 1) * Δ ^ (m + 1) + Δ ^ (m + 1)
              = (Δ - 1 + 1) * Δ ^ (m + 1) := by ring
            _ = Δ * Δ ^ (m + 1) := by rw [Nat.sub_add_cancel (by omega)]
        rw [add_comm (Δ ^ (m + 1)), h1, ← pow_succ']
  have hΔk : Δ ^ k = Δ * Δ ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmul : (Δ - 1) * ∑ i ∈ Finset.range k, Δ ^ i ≤ (Δ - 1) * (2 * Δ ^ (k - 1)) := by
    have h2 : Δ ≤ 2 * (Δ - 1) := by omega
    calc (Δ - 1) * ∑ i ∈ Finset.range k, Δ ^ i
        ≤ Δ ^ k := by omega
      _ = Δ * Δ ^ (k - 1) := hΔk
      _ ≤ (2 * (Δ - 1)) * Δ ^ (k - 1) := Nat.mul_le_mul_right _ h2
      _ = (Δ - 1) * (2 * Δ ^ (k - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- On an induced subgraph of light nodes `U`, if `f` is a light `2k`-cycle (`k ≥ 2`) and `col`
colors `f j` with `some j`, then unbounded `color-BFS` on `G[U]` detects `f`. -/
theorem colorBFSDetects_unbounded_of_wellColored_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 2 ≤ k) (hΔ : ∀ v : V, G.degree v ≤ Δ) {W : Finset V}
    {col : V → Option (Fin (2 * k))}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) G)
    (hf0W : f ⟨0, by omega⟩ ∈ W)
    (hcol : ∀ j : Fin (2 * k), col (f j) = some j) :
    colorBFSDetects G k W col (unboundedThresh W.card Δ) := by
  have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨f ⟨0, by omega⟩, hf0W⟩
  have hT0 : 1 ≤ unboundedThresh W.card Δ 0 := by
    simp [unboundedThresh, hWpos]
  refine ⟨f ⟨k, by omega⟩,
    colorBFSRejectsAt_of_wellColored_cycle_no_abort hk hT0 f hf0W hcol ?_ ?_⟩
  · intro i _ _
    exact card_receivedIdsLayer_le_unboundedThresh hΔ W _ _ i _
  · intro i _ _
    exact card_receivedIdsLayer_le_unboundedThresh hΔ W _ _ i _

end UnboundedColorBFS

/-! ### Monte-Carlo decision semantics, amplification, and reverse Markov -/

section MonteCarlo

/-- A randomized algorithm `alg` decides `L`-freeness (1-sided Monte-Carlo, Section 2.1 of
`arXiv:2304.02360`) if:
1. on every `L`-free graph `G`, all nodes accept with probability `1` (1-sided error `0`);
2. on every graph `G` containing `C_m` for some `m ∈ L`, at least one node rejects with
   probability at least `2 / 3`. -/
def DecidesCycleFamily (L : Set ℕ)
    (alg : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], PMF (V → Bool)) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (CycleFamilyFree G L →
      ((alg G).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
    ((∃ m ∈ L, HasCycle G m) →
      (2 : ℝ) / 3 ≤ ((alg G).toOuterMeasure {out | ∃ v, out v = false}).toReal)

lemma decidesCycleFamily_iff (L : Set ℕ)
    (alg : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], PMF (V → Bool)) :
    DecidesCycleFamily L alg ↔
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        (CycleFamilyFree G L →
          ((alg G).toOuterMeasure {out | ∀ v, out v = true}).toReal = 1) ∧
        ((∃ m ∈ L, HasCycle G m) →
          (2 : ℝ) / 3 ≤ ((alg G).toOuterMeasure {out | ∃ v, out v = false}).toReal) :=
  Iff.rfl

/-- Independent repetition of a `Bool`-valued randomized trial `p` (`true` = detected / reject). -/
noncomputable def repeatDetect (R : ℕ) (p : PMF Bool) : PMF Bool :=
  (PMF.pi (fun _ : Fin R ↦ p)).map fun xs ↦ decide (∃ i : Fin R, xs i = true)

lemma repeatDetect_false_eq_pow (R : ℕ) (p : PMF Bool) :
    (repeatDetect R p false).toReal = (p false).toReal ^ R := by
  have hall : (repeatDetect R p false) = (p false) ^ R := by
    rw [repeatDetect, PMF.map_apply]
    rw [tsum_eq_single (fun _ ↦ false)]
    · rw [PMF.pi_apply]
      simp
    · intro a ha
      have hex : ∃ i, a i = true := by
        by_contra h
        push Not at h
        apply ha
        funext i
        cases hi : a i
        · rfl
        · exact absurd hi (h i)
      simp [hex]
  rw [hall, ENNReal.toReal_pow]

/-- Exact probability of detecting at least once in `R` independent repetitions of `p`. -/
theorem repeatDetect_true_eq_one_sub_pow (R : ℕ) (p : PMF Bool) :
    (repeatDetect R p true).toReal = 1 - (1 - (p true).toReal) ^ R := by
  have hsum_p : (p true).toReal + (p false).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false),
      ENNReal.toReal_one] at h'
    exact h'
  have hsum_r : (repeatDetect R p true).toReal + (repeatDetect R p false).toReal = 1 := by
    have h := (repeatDetect R p).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ false),
      ENNReal.toReal_one] at h'
    exact h'
  have hpfalse : (p false).toReal = 1 - (p true).toReal := by linarith
  rw [repeatDetect_false_eq_pow, hpfalse] at hsum_r
  linarith

/-- Amplification bound: if a single trial detects with probability `≥ q` and `2 ≤ q * R`, then
`R` independent repetitions detect with probability `≥ 2 / 3`. -/
theorem repeatDetect_true_ge_two_thirds {R : ℕ} {p : PMF Bool} {q : ℝ}
    (hp : q ≤ (p true).toReal) (hR : 2 ≤ q * (R : ℝ)) :
    (2 : ℝ) / 3 ≤ (repeatDetect R p true).toReal := by
  rw [repeatDetect_true_eq_one_sub_pow]
  have hle1 : (p true).toReal ≤ 1 := by
    have h := PMF.coe_le_one p true
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
  have hbase_nn : 0 ≤ 1 - (p true).toReal := by linarith
  have hbase_le : 1 - (p true).toReal ≤ Real.exp (-q) := by
    calc 1 - (p true).toReal ≤ -q + 1 := by linarith
      _ ≤ Real.exp (-q) := Real.add_one_le_exp (-q)
  have hpow : (1 - (p true).toReal) ^ R ≤ Real.exp (-(q * (R : ℝ))) := by
    calc (1 - (p true).toReal) ^ R
        ≤ (Real.exp (-q)) ^ R := pow_le_pow_left₀ hbase_nn hbase_le R
      _ = Real.exp ((R : ℝ) * (-q)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(q * (R : ℝ))) := by ring_nf
  have hexp2 : Real.exp (-(q * (R : ℝ))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2lt3 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by simpa using h3)
  linarith

/-- If a single trial has detection probability `0`, then `R` independent repetitions also have
detection probability `0`. -/
theorem repeatDetect_true_eq_zero {R : ℕ} {p : PMF Bool} (hp : (p true).toReal = 0) :
    (repeatDetect R p true).toReal = 0 := by
  rw [repeatDetect_true_eq_one_sub_pow, hp]
  simp

/-- Uniform coloring over `V → Fin q` hits a fixed assignment on a subset `S : Finset V` with
exact probability `(q : ℝ)⁻¹ ^ S.card`. -/
theorem uniformColoring_hit_finset {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (S : Finset V) (target : V → Fin q) :
    ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
      {c | ∀ v ∈ S, c v = target v}).toReal = ((q : ℝ)⁻¹) ^ S.card := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  have hcard_all : Fintype.card (V → Fin q) = q ^ Fintype.card V := by
    simp [Fintype.card_pi]
  have hcard_good :
      (Finset.univ.filter fun c : V → Fin q ↦ ∀ v ∈ S, c v = target v).card =
        q ^ (Fintype.card V - S.card) := by
    let e : {c : V → Fin q // ∀ v ∈ S, c v = target v} ≃
        ({v : V // v ∉ S} → Fin q) :=
      { toFun := fun c x ↦ c.1 x.1
        invFun := fun g ↦
          ⟨fun v ↦ if h : v ∈ S then target v else g ⟨v, h⟩, fun v hv ↦ by simp [hv]⟩
        left_inv := fun c ↦ by
          ext v
          by_cases hv : v ∈ S
          · simp [hv, c.2 v hv]
          · simp [hv]
        right_inv := fun g ↦ by
          ext x
          simp [x.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcompl : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcompl]
  have hsum :
      (∑ c : V → Fin q,
        if c ∈ {c : V → Fin q | ∀ v ∈ S, c v = target v} then
          ((PMF.uniformOfFintype (V → Fin q)) c).toReal else 0) =
      ((Finset.univ.filter fun c : V → Fin q ↦ ∀ v ∈ S, c v = target v).card : ℝ) *
        ((Fintype.card (V → Fin q) : ℝ)⁻¹) := by
    rw [← Finset.sum_filter]
    simp only [Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (hsum.trans ?_)
  · by_cases ha : a ∈ {c : V → Fin q | ∀ v ∈ S, c v = target v} <;> simp [ha]
  · rw [hcard_good, hcard_all]
    have hqpos : (0 : ℝ) < (q : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have hScard : S.card ≤ Fintype.card V := Finset.card_le_univ S
    push_cast
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity),
      eq_inv_mul_iff_mul_eq₀ (by positivity), ← pow_add, Nat.add_sub_of_le hScard]

/-- Reverse Markov inequality on a finite `PMF`: if `X ω ≤ M` (`M > 0`) and `E[X] ≥ μ`, then
`Pr[X ≥ μ / 2] ≥ μ / (2 * M)`. -/
theorem reverse_markov_pmf {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) {M μ : ℝ}
    (hM : 0 < M) (hX_le : ∀ ω, X ω ≤ M)
    (hmean : μ ≤ ∑ ω, (p ω).toReal * X ω) :
    μ / (2 * M) ≤ (p.toOuterMeasure {ω | μ / 2 ≤ X ω}).toReal := by
  classical
  by_cases hμ : 0 ≤ μ
  · have hsum_p : ∑ ω : Ω, (p ω).toReal = 1 := by
      have h := p.tsum_coe
      rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_sum (fun ω _ ↦ PMF.apply_ne_top p ω), ENNReal.toReal_one] at h'
      exact h'
    have hsplit : ∑ ω : Ω, (p ω).toReal * X ω =
        (∑ ω ∈ Finset.univ.filter fun ω ↦ μ / 2 ≤ X ω, (p ω).toReal * X ω) +
        (∑ ω ∈ Finset.univ.filter fun ω ↦ ¬ (μ / 2 ≤ X ω), (p ω).toReal * X ω) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hhi : ∑ ω ∈ Finset.univ.filter fun ω ↦ μ / 2 ≤ X ω, (p ω).toReal * X ω ≤
        M * (p.toOuterMeasure {ω | μ / 2 ≤ X ω}).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal]
      have hprob : (∑ ω : Ω, if ω ∈ {ω | μ / 2 ≤ X ω} then (p ω).toReal else 0) =
          ∑ ω ∈ Finset.univ.filter fun ω ↦ μ / 2 ≤ X ω, (p ω).toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp
      rw [hprob, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      calc (p ω).toReal * X ω ≤ (p ω).toReal * M :=
            mul_le_mul_of_nonneg_left (hX_le ω) ENNReal.toReal_nonneg
        _ = M * (p ω).toReal := mul_comm _ _
    have hlo : ∑ ω ∈ Finset.univ.filter fun ω ↦ ¬ (μ / 2 ≤ X ω), (p ω).toReal * X ω ≤
        μ / 2 := by
      calc ∑ ω ∈ Finset.univ.filter fun ω ↦ ¬ (μ / 2 ≤ X ω), (p ω).toReal * X ω
          ≤ ∑ ω ∈ Finset.univ.filter fun ω ↦ ¬ (μ / 2 ≤ X ω), (p ω).toReal * (μ / 2) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            have hlt : X ω < μ / 2 := not_le.mp (Finset.mem_filter.mp hω).2
            exact mul_le_mul_of_nonneg_left (le_of_lt hlt) ENNReal.toReal_nonneg
        _ ≤ ∑ ω : Ω, (p ω).toReal * (μ / 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              mul_nonneg ENNReal.toReal_nonneg (by linarith)
        _ = μ / 2 := by rw [← Finset.sum_mul, hsum_p, one_mul]
    have hbound : μ / 2 ≤ M * (p.toOuterMeasure {ω | μ / 2 ≤ X ω}).toReal := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hneg : μ / (2 * M) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hneg.trans ENNReal.toReal_nonneg

end MonteCarlo

end Papers.arxiv_2304_02360
