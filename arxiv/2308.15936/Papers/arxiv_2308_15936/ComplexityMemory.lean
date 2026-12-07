/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

module

public import CslibFrontier.DataStructure.Memory.Spec
public import CslibFrontier.DataStructure.Memory.Triple
public import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Memory
public import CslibFrontier.DataStructure.PriorityQueue.Spec
public import Papers.arxiv_2308_15936.Complexity
import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Model
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imperative `BinaryHeap.Memory` Execution and Step-Counting for `Grd` and `Itr`

This module connects `GroupedPQState` (`Complexity.lean`) to an actual imperative `Memory.Prog`
execution over `Cslib.DataStructure.Memory.spec w` backed by `BinaryHeap.Memory`
(`Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory`):

- `MemInv`: memory-representation invariant linking a map of disjoint `BinaryHeap.Memory.Layout n`
  heaps in `Memory.State` to `GroupedPQState k n` (storing shifted keys `deg + 1` so `0` acts as a
  sentinel for arbitrary-handle deletion via `decreaseKey` + `extractMin`).
- `findMinProg`, `selectInSnapshotProg`, `selectGlobalProg`: imperative `Memory.Prog` priority-queue
  queries matching `GroupedPQState.selectInSnapshot` and `GroupedPQState.selectGlobal` exactly.
- `initMemProg` and `deleteVertexProg`: imperative `Memory.Prog` heap allocation, initialization,
  extract-min, neighbor `decreaseKey`, and cross-snapshot queue migration preserving `MemInv` and
  `GroupedPQState.Inv`.
- `grdMemExecProg` and `itrPassMemExecProg`: full imperative `Memory.Prog` executions of `Grd`
  (including initial heap setup) and one outer pass of `Itr` over `Memory.spec w`, proving
  `ValidHistory`, optimality of every greedy step, exact edge-peeling double-counting, and both
  non-asymptotic and `Asymptotics.IsBigO` bounds on the actual `(Memory.spec w).totalCost` under
  `Memory.charge` as well as total RAM cost.
- `toyGraphs_mem_witness`: unconditional non-degenerate witness on Example 1 (`toyGraphs`).
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM
open Filter

/-! ### Memory Representation Invariant and Framing Helpers -/

/-- Partial map associating an allocated `BinaryHeap.Memory.Layout n` to each `(i, σ)` group. -/
abbrev LayoutMap (k n : ℕ) := Fin k → (Fin k → Bool) → Option (BinaryHeap.Memory.Layout n)

/-- Insert or replace the layout for group `(i, σ)`. -/
def LayoutMap.set {k n : ℕ} (layouts : LayoutMap k n) (i : Fin k) (σ : Fin k → Bool)
    (L : BinaryHeap.Memory.Layout n) : LayoutMap k n :=
  fun j τ => if j = i ∧ τ = σ then some L else layouts j τ

@[simp]
theorem LayoutMap.set_self {k n : ℕ} (layouts : LayoutMap k n) (i : Fin k) (σ : Fin k → Bool)
    (L : BinaryHeap.Memory.Layout n) :
    (layouts.set i σ L) i σ = some L := by
  simp [LayoutMap.set]

@[simp]
theorem LayoutMap.set_of_ne {k n : ℕ} (layouts : LayoutMap k n) {i j : Fin k}
    {σ τ : Fin k → Bool} (h : (j, τ) ≠ (i, σ)) (L : BinaryHeap.Memory.Layout n) :
    (layouts.set i σ L) j τ = layouts j τ := by
  have hnot : ¬ (j = i ∧ τ = σ) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
  simp [LayoutMap.set, hnot]

/-- Memory representation invariant tying a `Memory.State` and `LayoutMap k n` to a
`GroupedPQState k n`: every active queue is backed by a valid, disjoint `BinaryHeap.Memory` layout
storing `deg + 1` keys (so `0` is strictly below all active keys), and memory is zero above
`s.frontier`. -/
structure MemInv {k n : ℕ} (w : ℕ) (s : Memory.State) (layouts : LayoutMap k n)
    (st : GroupedPQState k n) : Prop where
  /-- Memory above `s.frontier` is zero for dirty heap allocations. -/
  zeroAbove : Memory.ZeroAbove s
  /-- Vertex count `n` (and thus every key `deg + 1 ≤ n`) fits in a `w`-bit word. -/
  n_fits : Fits w n
  /-- Every group `(i, σ)` is either unallocated with an empty queue or backed by a valid binary
  heap representing `(st.queues i σ).map (· + 1)`. -/
  active : ∀ i σ,
    match layouts i σ with
    | none => st.queues i σ = IndexedMinPQ.empty n
    | some L =>
      L.Valid w n ∧ BinaryHeap.Memory.Inv L s ∧
        ∀ v : Fin n, BinaryHeap.Memory.abs L s v = (st.queues i σ v).map (· + 1)
  /-- Distinct allocated groups own disjoint memory footprints. -/
  disjoint : ∀ i₁ σ₁ L₁ i₂ σ₂ L₂,
    layouts i₁ σ₁ = some L₁ → layouts i₂ σ₂ = some L₂ → (i₁, σ₁) ≠ (i₂, σ₂) →
      Disjoint L₁.footprint L₂.footprint

/-- Composing a `Memory.Triple` prefix with a dependent execution bound yields `ValidHistory` and
a composite `totalCost` bound for `p >>= k`. -/
theorem triple_bind_run {w : ℕ} {α β : Type} {s : Memory.State}
    {p : Memory.Prog α} {k : α → Memory.Prog β} {c₁ : ℕ}
    {mid : α → Memory.State → Prop} {post : β → Memory.State → ℕ → Prop}
    (hp : Memory.Triple w s p c₁ mid)
    (hk : ∀ a s', mid a s' →
      (Memory.spec w).ValidHistory s' ((Memory.spec w).clientHistory s' (k a)) ∧
      ∃ c₂, (Memory.spec w).totalCost Memory.charge s' ((Memory.spec w).clientHistory s' (k a)) ≤
          c₂ ∧
        post ((Memory.spec w).clientResult s' (k a)) ((Memory.spec w).clientState s' (k a)) c₂) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= k)) ∧
      ∃ c, (Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s (p >>= k)) ≤
          c₁ + c ∧
        post ((Memory.spec w).clientResult s (p >>= k))
          ((Memory.spec w).clientState s (p >>= k)) c := by
  obtain ⟨hv1, hc1, hmid⟩ := Memory.triple_iff.mp hp
  obtain ⟨hv2, c2, hc2, hpost⟩ := hk _ _ hmid
  refine ⟨?_, c2, ?_, ?_⟩
  · simpa [client_simps] using ⟨hv1, hv2⟩
  · simp only [client_simps]
    omega
  · simpa [client_simps] using hpost

private theorem heap_update_preserves_zeroAbove {w n : ℕ} {L : BinaryHeap.Memory.Layout n}
    (hL : L.Valid w n) {s s' : Memory.State} (hz : Memory.ZeroAbove s)
    (hs : BinaryHeap.Memory.Inv L s) (hf : s'.frontier = s.frontier)
    (hframe : ∀ a ∉ L.footprint, s'.mem a = s.mem a) : Memory.ZeroAbove s' := by
  intro a ha
  have hnot : a ∉ L.footprint := fun hmem =>
    Nat.not_lt.mpr (hf ▸ ha) (hs.lt_frontier hL hmem)
  rw [hframe a hnot]
  exact hz a (hf ▸ ha)

/-- Updating a single allocated heap `L` at `(i, σ)` preserves `MemInv` for the other disjoint
heaps. -/
theorem memInv_of_heap_update {k n w : ℕ} {s s' : Memory.State}
    {layouts : LayoutMap k n} {st : GroupedPQState k n} (hmem : MemInv w s layouts st)
    {i : Fin k} {σ : Fin k → Bool} {L : BinaryHeap.Memory.Layout n} (hloc : layouts i σ = some L)
    (hinv' : BinaryHeap.Memory.Inv L s') (hf : s'.frontier = s.frontier)
    (hframe : ∀ a ∉ L.footprint, s'.mem a = s.mem a) (q' : IndexedMinPQ.State n)
    (habs : ∀ v : Fin n, BinaryHeap.Memory.abs L s' v = (q' v).map (· + 1)) :
    MemInv w s' layouts
      { st with queues := fun j τ => if j = i ∧ τ = σ then q' else st.queues j τ } := by
  have hact := hmem.active i σ
  rw [hloc] at hact
  obtain ⟨hL, hinvL, _⟩ := hact
  refine ⟨heap_update_preserves_zeroAbove hL hmem.zeroAbove hinvL hf hframe, hmem.n_fits,
    fun j τ => ?_, hmem.disjoint⟩
  by_cases hjt : j = i ∧ τ = σ
  · rcases hjt with ⟨rfl, rfl⟩
    rw [hloc]
    simp only [and_self, ↓reduceIte]
    exact ⟨hL, hinv', habs⟩
  · have hne : (j, τ) ≠ (i, σ) := fun h => hjt ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    simp only [hjt, ↓reduceIte]
    have hact_j := hmem.active j τ
    cases hlj : layouts j τ with
    | none =>
      rw [hlj] at hact_j
      exact hact_j
    | some L' =>
      rw [hlj] at hact_j
      obtain ⟨hL', hinvL', habs'⟩ := hact_j
      have hdisj := hmem.disjoint j τ L' i σ L hlj hloc hne
      have hframe' : ∀ a ∈ L'.footprint, s'.mem a = s.mem a := fun a ha =>
        hframe a (Finset.disjoint_left.mp hdisj ha)
      have hinvL'' : BinaryHeap.Memory.Inv L' s' :=
        hinvL'.congr hL' hframe' (le_of_eq hf.symm)
      have habs'' : BinaryHeap.Memory.abs L' s' = BinaryHeap.Memory.abs L' s :=
        BinaryHeap.Memory.abs_congr hframe'
      refine ⟨hL', hinvL'', fun v => ?_⟩
      rw [habs'']
      exact habs' v

/-- Allocating a fresh `BinaryHeap.Memory.Layout n` at `s.frontier` for an unallocated group
`(i, σ)` preserves `MemInv`. -/
theorem memInv_alloc {k n w : ℕ} {s : Memory.State}
    {layouts : LayoutMap k n} {st : GroupedPQState k n} (hmem : MemInv w s layouts st)
    {i : Fin k} {σ : Fin k → Bool} (hnone : layouts i σ = none) :
    let s' : Memory.State := ⟨s.mem, s.frontier + 1 + BinaryHeap.space n⟩
    let L := BinaryHeap.Memory.allocated n s.frontier
    MemInv w s' (layouts.set i σ L) st := by
  intro s' L
  have hact_i := hmem.active i σ
  rw [hnone] at hact_i
  have hz' : Memory.ZeroAbove s' := by
    intro a ha
    exact hmem.zeroAbove a (by simp only [s'] at ha ⊢; omega)
  have hvalidL : L.Valid w n := BinaryHeap.Memory.valid_allocated hmem.n_fits hmem.n_fits
  have hinvL : BinaryHeap.Memory.Inv L s' ∧
      BinaryHeap.Memory.abs L s' = IndexedMinPQ.empty n :=
    BinaryHeap.Memory.inv_allocated hmem.zeroAbove
  refine ⟨hz', hmem.n_fits, fun j τ => ?_, fun j₁ τ₁ L₁ j₂ τ₂ L₂ h1 h2 hne => ?_⟩
  · by_cases hjt : (j, τ) = (i, σ)
    · cases hjt
      rw [LayoutMap.set_self]
      refine ⟨hvalidL, hinvL.1, fun v => ?_⟩
      rw [hinvL.2, hact_i]
      rfl
    · rw [LayoutMap.set_of_ne layouts hjt L]
      have hact_j := hmem.active j τ
      cases hlj : layouts j τ with
      | none =>
        rw [hlj] at hact_j
        exact hact_j
      | some L' =>
        rw [hlj] at hact_j
        obtain ⟨hL', hinvL', habs'⟩ := hact_j
        have hinvL'' : BinaryHeap.Memory.Inv L' s' :=
          hinvL'.congr hL' (fun _ _ => rfl) (by dsimp [s']; omega)
        have habs'' : BinaryHeap.Memory.abs L' s' = BinaryHeap.Memory.abs L' s :=
          BinaryHeap.Memory.abs_congr (fun _ _ => rfl)
        refine ⟨hL', hinvL'', fun v => ?_⟩
        rw [habs'']
        exact habs' v
  · by_cases h1eq : (j₁, τ₁) = (i, σ)
    · cases h1eq
      rw [LayoutMap.set_self] at h1
      cases h1
      rw [LayoutMap.set_of_ne layouts hne.symm L] at h2
      have hact2 := hmem.active j₂ τ₂
      rw [h2] at hact2
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have hle := BinaryHeap.Memory.le_of_mem_footprint_allocated ha1
      have hlt := hact2.2.1.lt_frontier hact2.1 ha2
      omega
    · rw [LayoutMap.set_of_ne layouts h1eq L] at h1
      by_cases h2eq : (j₂, τ₂) = (i, σ)
      · cases h2eq
        rw [LayoutMap.set_self] at h2
        cases h2
        have hact1 := hmem.active j₁ τ₁
        rw [h1] at hact1
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have hle := BinaryHeap.Memory.le_of_mem_footprint_allocated ha2
        have hlt := hact1.2.1.lt_frontier hact1.1 ha1
        omega
      · rw [LayoutMap.set_of_ne layouts h2eq L] at h2
        exact hmem.disjoint j₁ τ₁ L₁ j₂ τ₂ L₂ h1 h2 hne

/-! ### Imperative `findMin` and Greedy Selection Programs -/

/-- Imperative `Memory.Prog` reading the minimum entry `(u, key)` of binary heap `L` in at most
`3` memory reads without modifying memory. -/
def findMinProg {n : ℕ} (L : BinaryHeap.Memory.Layout n) : Memory.Prog (Option (Fin n × ℕ)) := do
  let sz ← L.size.get 0
  if sz = 0 then pure none
  else do
    let u ← L.heap.get 1
    let key ← L.key.get u
    pure (BinaryHeap.Memory.entry n u key)

private theorem findMinProg_triple {w n : ℕ} {L : BinaryHeap.Memory.Layout n}
    (hL : L.Valid w n) {s : Memory.State} (hs : BinaryHeap.Memory.Inv L s) :
    Memory.Triple w s (findMinProg L) 3 fun res s' =>
      s' = s ∧ res = IndexedMinPQ.findMin (BinaryHeap.Memory.abs L s) := by
  unfold findMinProg
  refine Memory.Triple.read_bind (hs.size_lt hL) ?_
  simp only [Nat.add_zero]
  by_cases h0 : s.mem L.size.base = 0
  · simp only [h0, ↓reduceIte]
    exact Memory.Triple.pure ⟨rfl, (IndexedMinPQ.findMin_eq_none_iff.mpr
      (hs.heap.size_eq_zero_iff.mp (h0 ▸ rfl))).symm⟩
  · simp only [h0, ↓reduceIte]
    have hS1 : 1 ≤ s.mem L.size.base := Nat.one_le_iff_ne_zero.mpr h0
    have hroot : s.mem (L.base + n + 1) < n := hs.heap.vertex_lt 1 le_rfl hS1
    have hfind := hs.heap.findMin_eq_root hS1
    refine Memory.Triple.read_bind (BinaryHeap.Memory.heap_lt hs.arrays_allocated
      (by exact hS1.trans hs.heap.size_le)) ?_
    refine Memory.Triple.read_bind (BinaryHeap.Memory.key_lt hs.arrays_allocated hroot) ?_
    refine Memory.Triple.pure ⟨rfl, ?_⟩
    rw [BinaryHeap.Memory.entry_of_lt hroot]
    exact hfind.symm

private theorem findMin_map_add_one {n : ℕ} (q : IndexedMinPQ.State n) :
    IndexedMinPQ.findMin (fun v : Fin n => (q v).map (· + 1)) =
      (IndexedMinPQ.findMin q).map fun p => (p.1, p.2 + 1) := by
  let q1 : IndexedMinPQ.State n := fun v => (q v).map (· + 1)
  have hdom : IndexedMinPQ.dom q1 = IndexedMinPQ.dom q := by
    ext v
    simp [q1, IndexedMinPQ.mem_dom_iff]
  cases hq : IndexedMinPQ.findMin q with
  | none =>
    have hdom0 : IndexedMinPQ.dom q = ∅ := IndexedMinPQ.findMin_eq_none_iff.mp hq
    have hdom1 : IndexedMinPQ.dom q1 = ∅ := hdom.trans hdom0
    exact IndexedMinPQ.findMin_eq_none_iff.mpr hdom1
  | some p =>
    rcases p with ⟨u, k⟩
    obtain ⟨hqu, hmin⟩ := IndexedMinPQ.findMin_eq_some_iff.mp hq
    refine IndexedMinPQ.findMin_eq_some_iff.mpr ⟨?_, fun v kv hqv => ?_⟩
    · simp [hqu]
    · simp only [Option.map_eq_some_iff] at hqv
      rcases hqv with ⟨k', hqk', rfl⟩
      rcases hmin v k' hqk' with hlt | ⟨heq, hle⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, hle⟩

/-- Imperative `Memory.Prog` evaluating `GroupedPQState.groupBest` on group `(i, σ)`. -/
def groupBestProg {k n : ℕ} (st : GroupedPQState k n) (layouts : LayoutMap k n) (lam : ℚ)
    (i : Fin k) (σ : Fin k → Bool) : Memory.Prog (Option (Fin n × ℚ)) :=
  match layouts i σ with
  | none => pure none
  | some L => do
    match ← findMinProg L with
    | none => pure none
    | some (u, d1) =>
      pure (some (u, candidateDelta (st.edgeCnt i) (st.subsets i).card (d1 - 1) lam
        (st.grpGain i σ)))

private theorem groupBestProg_triple {k n w : ℕ} {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) (lam : ℚ) (i : Fin k)
    (σ : Fin k → Bool) :
    Memory.Triple w s (groupBestProg st layouts lam i σ) 3 fun res s' =>
      s' = s ∧ res = st.groupBest lam i σ := by
  unfold groupBestProg
  rw [GroupedPQState.groupBest_eq]
  have hact := hmem.active i σ
  cases hloc : layouts i σ with
  | none =>
    rw [hloc] at hact
    have hfind0 : IndexedMinPQ.findMin (st.queues i σ) = none := by
      rw [hact, IndexedMinPQ.findMin_eq_none_iff, IndexedMinPQ.dom_empty]
    simp only [hfind0]
    exact Memory.Triple.pure ⟨rfl, rfl⟩
  | some L =>
    rw [hloc] at hact
    obtain ⟨hL, hinvL, habs⟩ := hact
    have hfun : BinaryHeap.Memory.abs L s = fun v => (st.queues i σ v).map (· + 1) :=
      funext habs
    refine (Memory.Triple.bind (c₁ := 3) (c₂ := 0) ((findMinProg_triple hL hinvL).mono le_rfl
      fun res s' h => by
        rcases h with ⟨rfl, hres⟩
        rw [hfun, findMin_map_add_one] at hres
        rw [hres]
        cases hq : IndexedMinPQ.findMin (st.queues i σ) with
        | none => exact Memory.Triple.pure ⟨rfl, rfl⟩
        | some p =>
          rcases p with ⟨u, deg⟩
          exact Memory.Triple.pure ⟨rfl, rfl⟩)).mono (by omega) (fun _ _ h => h)

/-- Imperative `Memory.Prog` selecting the optimal vertex to delete from snapshot `i` by querying
`groupBestProg` across `activeGroupList st.subsets i`. -/
def selectInSnapshotProg {k n : ℕ} (st : GroupedPQState k n) (layouts : LayoutMap k n) (lam : ℚ)
    (i : Fin k) : Memory.Prog (Option (Fin n × ℚ)) :=
  (activeGroupList st.subsets i).foldlM (fun acc σ => do
    match ← groupBestProg st layouts lam i σ with
    | none => pure acc
    | some (u, δ) =>
      match acc with
      | none => pure (some (u, δ))
      | some (ub, δb) => pure (if δb < δ then some (u, δ) else some (ub, δb))) none

private theorem foldlM_selectInSnapshotProg_triple {k n w : ℕ} {s : Memory.State}
    {layouts : LayoutMap k n} {st : GroupedPQState k n} (hmem : MemInv w s layouts st)
    (lam : ℚ) (i : Fin k) (l : List (Fin k → Bool)) (init : Option (Fin n × ℚ)) :
    Memory.Triple w s
      (l.foldlM (fun acc σ => do
        match ← groupBestProg st layouts lam i σ with
        | none => pure acc
        | some (u, δ) =>
          match acc with
          | none => pure (some (u, δ))
          | some (ub, δb) => pure (if δb < δ then some (u, δ) else some (ub, δb))) init)
      (3 * l.length)
      fun res s' =>
        s' = s ∧ res = l.foldl (fun acc σ =>
          match st.groupBest lam i σ with
          | none => acc
          | some (u, δ) =>
            match acc with
            | none => some (u, δ)
            | some (ub, δb) => if δb < δ then some (u, δ) else some (ub, δb)) init := by
  induction l generalizing init with
  | nil =>
    simpa [List.foldlM] using Memory.Triple.pure ⟨rfl, rfl⟩
  | cons σ t ih =>
    simp only [List.foldlM_cons, LawfulMonad.bind_assoc, List.length_cons, List.foldl_cons]
    refine (Memory.Triple.bind (c₁ := 3) (c₂ := 3 * t.length) ?_).mono
      (by omega) (fun _ _ h => h)
    refine (groupBestProg_triple hmem lam i σ).mono le_rfl ?_
    rintro res s' ⟨rfl, rfl⟩
    cases hgb : st.groupBest lam i σ with
    | none => exact ih init
    | some p =>
      rcases p with ⟨u, δ⟩
      cases init with
      | none => exact ih (some (u, δ))
      | some p0 =>
        rcases p0 with ⟨ub, δb⟩
        exact ih (if δb < δ then some (u, δ) else some (ub, δb))

private theorem activeGroupList_length_eq {k n : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin k) :
    (activeGroupList S i).length = (snapshotGroups S i).card := by
  have hnd : (activeGroupList S i).Nodup := activeGroupList_nodup S i
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext σ
  simp only [List.mem_toFinset, mem_activeGroupList_iff]

/-- `selectInSnapshotProg` computes `st.selectInSnapshot lam i` without modifying memory in at most
`3 * |P_i|` memory reads. -/
theorem selectInSnapshotProg_triple {k n w : ℕ} {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) (lam : ℚ) (i : Fin k) :
    Memory.Triple w s (selectInSnapshotProg st layouts lam i)
      (3 * (snapshotGroups st.subsets i).card) fun res s' =>
      s' = s ∧ res = st.selectInSnapshot lam i := by
  rw [selectInSnapshotProg, GroupedPQState.selectInSnapshot_eq, ← activeGroupList_length_eq]
  exact foldlM_selectInSnapshotProg_triple hmem lam i (activeGroupList st.subsets i) none

/-- Imperative `Memory.Prog` selecting the globally optimal `(i, u)` pair across all snapshots and
active groups. -/
def selectGlobalProg {k n : ℕ} (st : GroupedPQState k n) (layouts : LayoutMap k n) (lam : ℚ) :
    Memory.Prog (Option ((Fin k × Fin n) × ℚ)) :=
  (List.finRange k).foldlM (fun acc i => do
    match ← selectInSnapshotProg st layouts lam i with
    | none => pure acc
    | some (u, δ) =>
      match acc with
      | none => pure (some ((i, u), δ))
      | some (pb, δb) => pure (if δb < δ then some ((i, u), δ) else some (pb, δb))) none

private theorem foldlM_selectGlobalProg_triple {k n w : ℕ} {s : Memory.State}
    {layouts : LayoutMap k n} {st : GroupedPQState k n} (hmem : MemInv w s layouts st)
    (lam : ℚ) (l : List (Fin k)) (init : Option ((Fin k × Fin n) × ℚ)) :
    Memory.Triple w s
      (l.foldlM (fun acc i => do
        match ← selectInSnapshotProg st layouts lam i with
        | none => pure acc
        | some (u, δ) =>
          match acc with
          | none => pure (some ((i, u), δ))
          | some (pb, δb) => pure (if δb < δ then some ((i, u), δ) else some (pb, δb))) init)
      (3 * (l.map fun i => (snapshotGroups st.subsets i).card).sum)
      fun res s' =>
        s' = s ∧ res = l.foldl (fun acc i =>
          match st.selectInSnapshot lam i with
          | none => acc
          | some (u, δ) =>
            match acc with
            | none => some ((i, u), δ)
            | some (pb, δb) => if δb < δ then some ((i, u), δ) else some (pb, δb)) init := by
  induction l generalizing init with
  | nil =>
    simpa [List.foldlM] using Memory.Triple.pure ⟨rfl, rfl⟩
  | cons i t ih =>
    simp only [List.foldlM_cons, LawfulMonad.bind_assoc, List.map_cons, List.sum_cons,
      List.foldl_cons]
    refine (Memory.Triple.bind (c₁ := 3 * (snapshotGroups st.subsets i).card)
      (c₂ := 3 * (t.map fun j => (snapshotGroups st.subsets j).card).sum) ?_).mono
      (by omega) (fun _ _ h => h)
    refine (selectInSnapshotProg_triple hmem lam i).mono le_rfl ?_
    rintro res s' ⟨rfl, rfl⟩
    cases hsel : st.selectInSnapshot lam i with
    | none => exact ih init
    | some p =>
      rcases p with ⟨u, δ⟩
      cases init with
      | none => exact ih (some ((i, u), δ))
      | some p0 =>
        rcases p0 with ⟨pb, δb⟩
        exact ih (if δb < δ then some ((i, u), δ) else some (pb, δb))

/-- `selectGlobalProg` computes `st.selectGlobal lam` without modifying memory in at most
`3 * ∑ j, |P_j|` memory reads. -/
theorem selectGlobalProg_triple {k n w : ℕ} {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) (lam : ℚ) :
    Memory.Triple w s (selectGlobalProg st layouts lam)
      (3 * ∑ j : Fin k, (snapshotGroups st.subsets j).card) fun res s' =>
      s' = s ∧ res = st.selectGlobal lam := by
  have hsum : ((List.finRange k).map fun i => (snapshotGroups st.subsets i).card).sum =
      ∑ j : Fin k, (snapshotGroups st.subsets j).card := by
    rw [← List.sum_toFinset _ (List.nodup_finRange k)]
    congr 1
    ext x
    simp
  rw [selectGlobalProg, GroupedPQState.selectGlobal_eq, ← hsum]
  exact foldlM_selectGlobalProg_triple hmem lam (List.finRange k) none

/-! ### Imperative Queue Initialization and Arbitrary-Handle Deletion -/

/-- Insert a list of vertices into heap `L` for snapshot `i` with keys `1 + inducedDeg`. -/
def insertVerticesProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (L : BinaryHeap.Memory.Layout n) (i : Fin k) (S : Finset (Fin n)) :
    List (Fin n) → Memory.Prog Unit
  | [] => pure ()
  | v :: t => do
    BinaryHeap.Memory.insert L v (1 + inducedDeg (G i) S v)
    insertVerticesProg G L i S t

private theorem insertVerticesProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {L : BinaryHeap.Memory.Layout n} (hL : L.Valid w n)
    (i : Fin k) (S : Finset (Fin n)) {s : Memory.State} (hs : BinaryHeap.Memory.Inv L s)
    (l : List (Fin n)) (hl : l.Nodup) (habs : ∀ v ∈ l, BinaryHeap.Memory.abs L s v = none)
    (hvS : ∀ v ∈ l, v ∈ S) :
    Memory.Triple w s (insertVerticesProg G L i S l) (l.length * BinaryHeap.Memory.opCost n)
      fun _ s' =>
        BinaryHeap.Memory.Inv L s' ∧ s'.frontier = s.frontier ∧
        (∀ a ∉ L.footprint, s'.mem a = s.mem a) ∧
        ∀ v : Fin n, BinaryHeap.Memory.abs L s' v =
          if v ∈ l then some (1 + inducedDeg (G i) S v) else BinaryHeap.Memory.abs L s v := by
  induction l generalizing s with
  | nil =>
    exact Memory.Triple.pure ⟨hs, rfl, fun _ _ => rfl, fun v => by simp⟩
  | cons v t ih =>
    simp only [insertVerticesProg, List.length_cons]
    have hnd : v ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
    have hkey_le : 1 + inducedDeg (G i) S v ≤ n := by
      have hlt : inducedDeg (G i) S v < S.card :=
        inducedDeg_lt_card (G i) (hvS v (by simp))
      have hcard : S.card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ S
      omega
    have hvalid : IndexedMinPQ.valid n (BinaryHeap.Memory.abs L s)
        (.insert v (1 + inducedDeg (G i) S v)) :=
      ⟨habs v (by simp), hkey_le⟩
    have hstepCost : 8 * Nat.log 2 n + 9 ≤ BinaryHeap.Memory.opCost n := by
      simp [BinaryHeap.Memory.opCost]
      omega
    refine (Memory.Triple.bind (c₁ := BinaryHeap.Memory.opCost n)
      (c₂ := t.length * BinaryHeap.Memory.opCost n)
      ((BinaryHeap.Memory.insert_triple hL hs hvalid).mono hstepCost fun _ s1 hp => by
        obtain ⟨hstep1, hinv1, hf1, hframe1⟩ := hp
        simp only [IndexedMinPQ.step] at hstep1
        have habs1 : BinaryHeap.Memory.abs L s1 =
            Function.update (BinaryHeap.Memory.abs L s) v
              (some (1 + inducedDeg (G i) S v)) :=
          (congrArg Prod.fst hstep1).symm
        refine (ih hinv1 hnd.2 (fun u hu => ?_) (fun u hu => hvS u (by simp [hu]))).mono
          le_rfl ?_
        · rw [habs1, Function.update_of_ne (fun (h : u = v) => hnd.1 (h ▸ hu))]
          exact habs u (by simp [hu])
        · rintro _ s2 ⟨hinv2, hf2, hframe2, habs2⟩
          refine ⟨hinv2, hf2.trans hf1,
            fun a ha => (hframe2 a ha).trans (hframe1 a ha), fun u => ?_⟩
          rw [habs2 u]
          by_cases hut : u ∈ t
          · simp [hut]
          · by_cases huv : u = v
            · subst huv
              simp only [List.mem_cons, true_or, ↓reduceIte, hut]
              rw [habs1, Function.update_self]
            · simp only [List.mem_cons, huv, hut, or_self, ↓reduceIte]
              rw [habs1, Function.update_of_ne huv])).mono
      (by ring_nf; omega) (fun _ _ h => h)

/-- Initialize the single initial group `(i, fun _ => true)` queue in memory by allocating a fresh
`BinaryHeap.Memory.Layout n` and inserting all `n` vertices. -/
def initSnapshotQueueProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (i : Fin k) (layouts : LayoutMap k n)
    (st : GroupedPQState k n) : Memory.Prog (GroupedPQState k n × LayoutMap k n) := do
  let L ← BinaryHeap.Memory.allocLayout n
  insertVerticesProg G L i Finset.univ (List.finRange n)
  let q' : IndexedMinPQ.State n := fun v => some (inducedDeg (G i) Finset.univ v)
  pure ({ st with queues := fun j τ => if j = i ∧ τ = (fun _ => true) then q' else st.queues j τ },
    layouts.set i (fun _ => true) L)

private theorem initSnapshotQueueProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) {i : Fin k}
    (hnone : layouts i (fun _ => true) = none)
    (hfit : Fits w (s.frontier + 1 + BinaryHeap.space n)) :
    Memory.Triple w s (initSnapshotQueueProg G i layouts st)
      (2 + n * BinaryHeap.Memory.opCost n) fun res s' =>
        MemInv w s' res.2 res.1 ∧
        s'.frontier = s.frontier + 1 + BinaryHeap.space n ∧
        res.1.subsets = st.subsets ∧ res.1.interCard = st.interCard ∧
        res.1.unionCard = st.unionCard ∧ res.1.edgeCnt = st.edgeCnt ∧
        res.1.grpGain = st.grpGain ∧
        (∀ j τ, res.1.queues j τ =
          if j = i ∧ τ = (fun _ => true) then
            fun v => some (inducedDeg (G i) Finset.univ v)
          else st.queues j τ) ∧
        (∀ j τ, (j, τ) ≠ (i, fun _ => true) → res.2 j τ = layouts j τ) ∧
        res.2 i (fun _ => true) = some (BinaryHeap.Memory.allocated n s.frontier) := by
  unfold initSnapshotQueueProg
  refine (BinaryHeap.Memory.allocLayout_bind (c := n * BinaryHeap.Memory.opCost n) hfit ?_).mono
    (by omega) (fun _ _ h => h)
  set s1 : Memory.State := ⟨s.mem, s.frontier + 1 + BinaryHeap.space n⟩
  set L : BinaryHeap.Memory.Layout n := BinaryHeap.Memory.allocated n s.frontier
  have hmem1 : MemInv w s1 (layouts.set i (fun _ => true) L) st :=
    memInv_alloc hmem hnone
  have hact1 := hmem1.active i (fun _ => true)
  rw [LayoutMap.set_self] at hact1
  obtain ⟨hL, hinvL, habs1⟩ := hact1
  have hact0 := hmem.active i (fun _ => true)
  rw [hnone] at hact0
  have hnone_v : ∀ v ∈ List.finRange n, BinaryHeap.Memory.abs L s1 v = none := fun v _ => by
    rw [habs1 v, hact0]; rfl
  refine (Memory.Triple.bind (c₁ := (List.finRange n).length * BinaryHeap.Memory.opCost n)
    (c₂ := 0)
    ((insertVerticesProg_triple G hL i Finset.univ hinvL (List.finRange n)
      (List.nodup_finRange n) hnone_v (fun v _ => Finset.mem_univ v)).mono le_rfl
      fun _ s2 ⟨hinv2, hf2, hframe2, habs2⟩ => by
        refine Memory.Triple.pure ?_
        have hmem2 : MemInv w s2 (layouts.set i (fun _ => true) L)
            { st with queues := fun j τ =>
                if j = i ∧ τ = (fun _ => true) then
                  (fun v => some (inducedDeg (G i) Finset.univ v))
                else st.queues j τ } := by
          refine memInv_of_heap_update hmem1 (LayoutMap.set_self layouts i (fun _ => true) L)
            hinv2 hf2 hframe2 _ fun v => ?_
          rw [habs2 v]
          simp [List.mem_finRange, Nat.add_comm]
        refine ⟨hmem2, ?_, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
        · simp only [s1] at hf2
          exact hf2
        · intro j τ hne
          exact LayoutMap.set_of_ne layouts hne L
        · exact LayoutMap.set_self layouts i (fun _ => true) L)).mono
    (by simp [List.length_finRange]) (fun _ _ h => h)

/-- Initialize all `k` initial group queues `(i, fun _ => true)` in memory starting from `S_i = V`.
-/
def initMemProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj] :
    Memory.Prog (GroupedPQState k n × LayoutMap k n) :=
  let st0 : GroupedPQState k n :=
    { GroupedPQState.init G (fun _ => Finset.univ) with
      queues := fun _ _ => IndexedMinPQ.empty n }
  let layouts0 : LayoutMap k n := fun _ _ => none
  (List.finRange k).foldlM (fun acc i => initSnapshotQueueProg G i acc.2 acc.1) (st0, layouts0)

private theorem foldlM_initMemProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {s : Memory.State} {st : GroupedPQState k n}
    {layouts : LayoutMap k n} (hmem : MemInv w s layouts st) (l : List (Fin k))
    (hl : l.Nodup) (hnone : ∀ i ∈ l, layouts i (fun _ => true) = none)
    (hfit : Fits w (s.frontier + l.length * (1 + BinaryHeap.space n))) :
    Memory.Triple w s
      (l.foldlM (fun acc i => initSnapshotQueueProg G i acc.2 acc.1) (st, layouts))
      (l.length * (2 + n * BinaryHeap.Memory.opCost n)) fun res s' =>
        MemInv w s' res.2 res.1 ∧
        s'.frontier = s.frontier + l.length * (1 + BinaryHeap.space n) ∧
        res.1.subsets = st.subsets ∧ res.1.interCard = st.interCard ∧
        res.1.unionCard = st.unionCard ∧ res.1.edgeCnt = st.edgeCnt ∧
        res.1.grpGain = st.grpGain ∧
        (∀ i σ, res.1.queues i σ =
          if i ∈ l ∧ σ = (fun _ => true) then
            fun v => some (inducedDeg (G i) Finset.univ v)
          else st.queues i σ) := by
  induction l generalizing s st layouts with
  | nil =>
    simp only [List.foldlM_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, List.not_mem_nil,
      false_and, ↓reduceIte]
    exact Memory.Triple.pure ⟨hmem, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons i t ih =>
    simp only [List.foldlM_cons, List.length_cons]
    have hnd : i ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
    have hfit1 : Fits w (s.frontier + 1 + BinaryHeap.space n) := by
      have hle : s.frontier + 1 + BinaryHeap.space n ≤
          s.frontier + (i :: t).length * (1 + BinaryHeap.space n) := by
        simp only [List.length_cons]
        nlinarith
      exact hfit.of_le hle
    refine (Memory.Triple.bind (c₁ := 2 + n * BinaryHeap.Memory.opCost n)
      (c₂ := t.length * (2 + n * BinaryHeap.Memory.opCost n)) ?_).mono
      (by ring_nf; omega) (fun _ _ h => h)
    refine (initSnapshotQueueProg_triple G hmem (hnone i (by simp)) hfit1).mono le_rfl ?_
    rintro ⟨st1, layouts1⟩ s1 hres1
    dsimp only at hres1
    obtain ⟨hmem1, hf1, hsub1, hinter1, hunion1, hedge1, hgrp1, hq1, hother1, _⟩ := hres1
    have hnone1 : ∀ j ∈ t, layouts1 j (fun _ => true) = none := fun j hj => by
      have hne : (j, fun _ : Fin k => true) ≠ (i, fun _ : Fin k => true) := by
        intro h
        have hji : j = i := (Prod.ext_iff.mp h).1
        exact hnd.1 (hji ▸ hj)
      rw [hother1 j _ hne]
      exact hnone j (by simp [hj])
    have hfit2 : Fits w (s1.frontier + t.length * (1 + BinaryHeap.space n)) := by
      rw [hf1]
      have hle : s.frontier + 1 + BinaryHeap.space n + t.length * (1 + BinaryHeap.space n) ≤
          s.frontier + (i :: t).length * (1 + BinaryHeap.space n) := by
        simp only [List.length_cons]
        ring_nf
        omega
      exact hfit.of_le hle
    refine (ih hmem1 hnd.2 hnone1 hfit2).mono le_rfl ?_
    rintro ⟨st2, layouts2⟩ s2 hres2
    dsimp only at hres2
    obtain ⟨hmem2, hf2, hsub2, hinter2, hunion2, hedge2, hgrp2, hq2⟩ := hres2
    refine ⟨hmem2, ?_, hsub2.trans hsub1, hinter2.trans hinter1, hunion2.trans hunion1,
      hedge2.trans hedge1, hgrp2.trans hgrp1, fun j τ => ?_⟩
    · rw [hf2, hf1]; ring
    · rw [hq2 j τ, hq1 j τ]
      simp only [List.mem_cons]
      by_cases hτ : τ = (fun _ => true)
      · subst hτ
        by_cases hjt : j ∈ t
        · simp [hjt]
        · by_cases hji : j = i <;> simp [hjt, hji]
      · simp [hτ]

/-- `initMemProg` allocates `k` binary heaps and inserts all `k * n` vertices in at most
`k * (2 + n * opCost n)` memory units, establishing `MemInv` for `GroupedPQState.init G univ`. -/
theorem initMemProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {s : Memory.State} (hz : Memory.ZeroAbove s)
    (hn : Fits w n) (hfit : Fits w (s.frontier + k * (1 + BinaryHeap.space n))) :
    Memory.Triple w s (initMemProg G) (k * (2 + n * BinaryHeap.Memory.opCost n))
      fun res s' =>
        MemInv w s' res.2 res.1 ∧
        res.1 = GroupedPQState.init G (fun _ => Finset.univ) ∧
        s'.frontier = s.frontier + k * (1 + BinaryHeap.space n) := by
  let st0 : GroupedPQState k n :=
    { GroupedPQState.init G (fun _ => Finset.univ) with
      queues := fun _ _ => IndexedMinPQ.empty n }
  let layouts0 : LayoutMap k n := fun _ _ => none
  have hmem0 : MemInv w s layouts0 st0 :=
    ⟨hz, hn, fun _ _ => rfl, fun _ _ _ _ _ _ h1 _ _ => by simp [layouts0] at h1⟩
  have hfit' : Fits w (s.frontier + (List.finRange k).length * (1 + BinaryHeap.space n)) := by
    simpa [List.length_finRange] using hfit
  refine (foldlM_initMemProg_triple G hmem0 (List.finRange k) (List.nodup_finRange k)
    (fun _ _ => rfl) hfit').mono (by simp [List.length_finRange]) ?_
  rintro ⟨st', layouts'⟩ s' hres'
  dsimp only at hres'
  obtain ⟨hmem', hf', hsub', hinter', hunion', hedge', hgrp', hq'⟩ := hres'
  have hst_eq : st' = GroupedPQState.init G (fun _ => Finset.univ) := by
    have hq_eq : st'.queues = (GroupedPQState.init G (fun _ => Finset.univ)).queues := by
      funext i σ v
      rw [hq' i σ, GroupedPQState.init_queues]
      by_cases hσ : σ = (fun _ => true)
      · subst hσ
        have hmem_gm : v ∈ groupMembers (fun _ : Fin k => (Finset.univ : Finset (Fin n))) i
            (fun _ => true) := by
          rw [mem_groupMembers_iff]
          exact ⟨Finset.mem_univ v, by rw [membershipSig_eq]; funext j; simp⟩
        simp [List.mem_finRange, hmem_gm]
      · have hnot_gm : v ∉ groupMembers (fun _ : Fin k => (Finset.univ : Finset (Fin n))) i σ := by
          intro h
          have heq : membershipSig (fun _ : Fin k => (Finset.univ : Finset (Fin n))) v = σ :=
            ((mem_groupMembers_iff _ _ _ _).mp h).2
          apply hσ
          ext j
          rw [← heq, membershipSig_eq]
          simp
        simp [hσ, hnot_gm, st0, IndexedMinPQ.empty]
    cases st'
    dsimp only at hsub' hinter' hunion' hedge' hgrp' hq_eq
    rw [hsub', hq_eq, hinter', hunion', hedge', hgrp']
  refine ⟨hst_eq ▸ hmem', hst_eq, ?_⟩
  simpa [List.length_finRange] using hf'

/-- Delete an arbitrary handle `u` from binary heap `L` whose active keys are all `≥ 1` by
lowering `u`'s key to `0` (`decreaseKey`) and extracting the minimum (`extractMin`), costing at
most `2 * opCost n` memory units. -/
def deleteArbitraryProg {n : ℕ} (L : BinaryHeap.Memory.Layout n) (u : Fin n) :
    Memory.Prog Unit := do
  BinaryHeap.Memory.decreaseKey L u 0
  let _ ← BinaryHeap.Memory.extractMin L
  pure ()

private theorem deleteArbitraryProg_triple {w n : ℕ} {L : BinaryHeap.Memory.Layout n}
    (hL : L.Valid w n) {s : Memory.State} (hs : BinaryHeap.Memory.Inv L s) {u : Fin n}
    {ku : ℕ} (hu : BinaryHeap.Memory.abs L s u = some ku)
    (hpos : ∀ v : Fin n, v ≠ u → ∀ kv, BinaryHeap.Memory.abs L s v = some kv → 1 ≤ kv) :
    Memory.Triple w s (deleteArbitraryProg L u) (2 * BinaryHeap.Memory.opCost n) fun _ s' =>
      BinaryHeap.Memory.Inv L s' ∧ s'.frontier = s.frontier ∧
      (∀ a ∉ L.footprint, s'.mem a = s.mem a) ∧
      BinaryHeap.Memory.abs L s' = Function.update (BinaryHeap.Memory.abs L s) u none := by
  unfold deleteArbitraryProg
  have hvalid : IndexedMinPQ.valid n (BinaryHeap.Memory.abs L s) (.decreaseKey u 0) :=
    ⟨⟨ku, hu, Nat.zero_le _⟩, Nat.zero_le _⟩
  have hdecCost : 8 * Nat.log 2 n + 6 ≤ BinaryHeap.Memory.opCost n := by
    simp [BinaryHeap.Memory.opCost]
    omega
  refine (Memory.Triple.bind (c₁ := BinaryHeap.Memory.opCost n)
    (c₂ := BinaryHeap.Memory.opCost n)
    ((BinaryHeap.Memory.decreaseKey_triple hL hs hvalid).mono hdecCost fun _ s1 hp1 => by
      obtain ⟨hstep1, hinv1, hf1, hframe1⟩ := hp1
      simp only [IndexedMinPQ.step] at hstep1
      have habs1 : BinaryHeap.Memory.abs L s1 =
          Function.update (BinaryHeap.Memory.abs L s) u (some 0) :=
        (congrArg Prod.fst hstep1).symm
      have hfind1 : IndexedMinPQ.findMin (BinaryHeap.Memory.abs L s1) = some (u, 0) := by
        refine IndexedMinPQ.findMin_eq_some_iff.mpr ⟨?_, fun v kv hqv => ?_⟩
        · rw [habs1, Function.update_self]
        · rw [habs1] at hqv
          by_cases hvu : v = u
          · subst hvu
            rw [Function.update_self] at hqv
            cases hqv
            exact Or.inr ⟨rfl, le_rfl⟩
          · rw [Function.update_of_ne hvu] at hqv
            have h1 : 1 ≤ kv := hpos v hvu kv hqv
            exact Or.inl (by omega)
      refine (Memory.Triple.bind (c₁ := BinaryHeap.Memory.opCost n) (c₂ := 0) ?_).mono
        (by omega) (fun _ _ h => h)
      refine (BinaryHeap.Memory.extractMin_triple hL hinv1).mono le_rfl fun _ s2 hp2 => ?_
      obtain ⟨hstep2, hinv2, hf2, hframe2⟩ := hp2
      simp only [IndexedMinPQ.step, hfind1] at hstep2
      have habs2 : BinaryHeap.Memory.abs L s2 =
          Function.update (BinaryHeap.Memory.abs L s1) u none :=
        (congrArg Prod.fst hstep2).symm
      refine Memory.Triple.pure ⟨hinv2, hf2.trans hf1,
        fun a ha => (hframe2 a ha).trans (hframe1 a ha), ?_⟩
      rw [habs2, habs1, Function.update_idem])).mono (by omega) (fun _ _ h => h)

/-- Decrease the priority keys of active neighbors `v ∈ l` of `u` inside snapshot `i`. -/
def decreaseNeighborsProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (layouts : LayoutMap k n)
    (i : Fin k) : List (Fin n) → Memory.Prog Unit
  | [] => pure ()
  | v :: t => do
    match layouts i (membershipSig S v) with
    | none => decreaseNeighborsProg G S layouts i t
    | some L =>
      BinaryHeap.Memory.decreaseKey L v (inducedDeg (G i) (S i) v)
      decreaseNeighborsProg G S layouts i t

private theorem decreaseNeighborsProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) (i : Fin k)
    {u : Fin n} (hu : u ∈ st.subsets i) (l : List (Fin n)) (hl : l.Nodup)
    (hl_adj : ∀ v ∈ l, v ∈ (st.subsets i).erase u ∧ (G i).Adj v u)
    (hq : ∀ v ∈ l, st.queues i (membershipSig st.subsets v) v =
      some (inducedDeg (G i) (st.subsets i) v)) :
    Memory.Triple w s (decreaseNeighborsProg G st.subsets layouts i l)
      (l.length * BinaryHeap.Memory.opCost n) fun _ s' =>
        MemInv w s' layouts
          { st with queues := fun j σ v =>
              if j = i ∧ v ∈ l ∧ σ = membershipSig st.subsets v then
                match st.queues i σ v with
                | none => none
                | some d => some (d - 1)
              else st.queues j σ v } ∧
        s'.frontier = s.frontier := by
  induction l generalizing s st with
  | nil =>
    simp only [decreaseNeighborsProg, List.length_nil, Nat.zero_mul, List.not_mem_nil,
      false_and, and_false, ↓reduceIte]
    exact Memory.Triple.pure ⟨hmem, rfl⟩
  | cons v t ih =>
    simp only [decreaseNeighborsProg, List.length_cons]
    have hnd : v ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
    have hv_mem : v ∈ (st.subsets i).erase u ∧ (G i).Adj v u := hl_adj v (by simp)
    have hv_S : v ∈ st.subsets i := (Finset.mem_erase.mp hv_mem.1).2
    have hqv : st.queues i (membershipSig st.subsets v) v =
        some (inducedDeg (G i) (st.subsets i) v) :=
      hq v (by simp)
    have hact := hmem.active i (membershipSig st.subsets v)
    cases hloc : layouts i (membershipSig st.subsets v) with
    | none =>
      rw [hloc] at hact
      rw [hact] at hqv
      simp [IndexedMinPQ.empty] at hqv
    | some L =>
      rw [hloc] at hact
      obtain ⟨hL, hinvL, habs⟩ := hact
      have hv_deg_pos : 1 ≤ inducedDeg (G i) (st.subsets i) v := by
        rw [inducedDeg_eq_card_filter]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hv_mem.2⟩⟩
      have hv_deg_le : inducedDeg (G i) (st.subsets i) v ≤ n := by
        have hlt : inducedDeg (G i) (st.subsets i) v < (st.subsets i).card :=
          inducedDeg_lt_card (G i) hv_S
        have hcard : (st.subsets i).card ≤ n := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (st.subsets i)
        omega
      have hvalid : IndexedMinPQ.valid n (BinaryHeap.Memory.abs L s)
          (.decreaseKey v (inducedDeg (G i) (st.subsets i) v)) := by
        refine ⟨⟨inducedDeg (G i) (st.subsets i) v + 1, ?_, by omega⟩, hv_deg_le⟩
        rw [habs v, hqv]
        rfl
      have hdecCost : 8 * Nat.log 2 n + 6 ≤ BinaryHeap.Memory.opCost n := by
        simp [BinaryHeap.Memory.opCost]
        omega
      refine (Memory.Triple.bind (c₁ := BinaryHeap.Memory.opCost n)
        (c₂ := t.length * BinaryHeap.Memory.opCost n) ?_).mono
        (by ring_nf; omega) (fun _ _ h => h)
      refine (BinaryHeap.Memory.decreaseKey_triple hL hinvL hvalid).mono hdecCost ?_
      rintro _ s1 ⟨hstep1, hinv1, hf1, hframe1⟩
      simp only [IndexedMinPQ.step] at hstep1
      have habs1 : BinaryHeap.Memory.abs L s1 =
          Function.update (BinaryHeap.Memory.abs L s) v
            (some (inducedDeg (G i) (st.subsets i) v)) :=
        (congrArg Prod.fst hstep1).symm
      let q' : IndexedMinPQ.State n :=
        Function.update (st.queues i (membershipSig st.subsets v)) v
          (some (inducedDeg (G i) (st.subsets i) v - 1))
      let st1 : GroupedPQState k n :=
        { st with queues := fun j τ =>
            if j = i ∧ τ = membershipSig st.subsets v then q' else st.queues j τ }
      have hmem1 : MemInv w s1 layouts st1 := by
        refine memInv_of_heap_update hmem hloc hinv1 hf1 hframe1 q' fun x => ?_
        rw [habs1]
        by_cases hxv : x = v
        · subst hxv
          simp [q', Nat.sub_add_cancel hv_deg_pos]
        · simp [q', hxv, habs x]
      have hq1 : ∀ x ∈ t, st1.queues i (membershipSig st.subsets x) x =
          some (inducedDeg (G i) (st1.subsets i) x) := fun x hx => by
        have hxv : x ≠ v := fun h => hnd.1 (h ▸ hx)
        dsimp only [st1]
        split_ifs with hcond
        · simp only [q', Function.update_of_ne hxv]
          rw [← hcond.2]
          exact hq x (by simp [hx])
        · exact hq x (by simp [hx])
      refine (ih hmem1 hu hnd.2 (fun x hx => hl_adj x (by simp [hx])) hq1).mono le_rfl ?_
      rintro _ s2 ⟨hmem2, hf2⟩
      refine ⟨?_, hf2.trans hf1⟩
      convert hmem2 using 2
      ext j σ x
      dsimp only [st1]
      by_cases hji : j = i
      · subst hji
        by_cases hxv : x = v
        · subst hxv
          simp only [List.mem_cons, true_or, true_and, hnd.1, false_and, ↓reduceIte]
          by_cases hσ : σ = membershipSig st.subsets x
          · subst hσ
            simp [q', hqv]
          · simp [hσ]
        · simp only [List.mem_cons, hxv, false_or, true_and]
          by_cases hxt : x ∈ t
          · by_cases hσ : σ = membershipSig st.subsets v
            · subst hσ
              simp [q', hxv, hxt]
            · simp [hσ, hxt]
          · by_cases hσ : σ = membershipSig st.subsets v
            · subst hσ
              simp [q', hxv, hxt]
            · simp [hσ, hxt]
      · simp [hji]

/-- Move vertex `u` across signature queues from `σOld` to `σNew` in each snapshot `j ∈ l`
(`j ≠ i`, `u ∈ S j`). -/
def moveOtherSnapshotsProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] (S : Fin k → Finset (Fin n)) (i : Fin k) (u : Fin n) :
    List (Fin k) → LayoutMap k n → Memory.Prog (LayoutMap k n)
  | [], layouts => pure layouts
  | j :: t, layouts => do
    let σOld := membershipSig S u
    let σNew := membershipSig (Function.update S i ((S i).erase u)) u
    match layouts j σOld with
    | none => moveOtherSnapshotsProg G S i u t layouts
    | some LOld =>
      deleteArbitraryProg LOld u
      let (LNew, layouts1) ← match layouts j σNew with
        | some LNew => pure (LNew, layouts)
        | none => do
          let LNew ← BinaryHeap.Memory.allocLayout n
          pure (LNew, layouts.set j σNew LNew)
      BinaryHeap.Memory.insert LNew u (1 + inducedDeg (G j) (S j) u)
      moveOtherSnapshotsProg G S i u t layouts1

private theorem moveOtherSnapshotsProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) (i : Fin k) (u : Fin n)
    (l : List (Fin k)) (hl : l.Nodup)
    (hl_mem : ∀ j ∈ l, j ≠ i ∧ u ∈ st.subsets j)
    (hq_old : ∀ j ∈ l, st.queues j (membershipSig st.subsets u) u =
      some (inducedDeg (G j) (st.subsets j) u))
    (hq_other : ∀ j ∈ l, ∀ τ ≠ membershipSig st.subsets u, st.queues j τ u = none)
    (hfit : Fits w (s.frontier + l.length * (1 + BinaryHeap.space n))) :
    let σOld := membershipSig st.subsets u
    let σNew := membershipSig (Function.update st.subsets i ((st.subsets i).erase u)) u
    σNew ≠ σOld →
    Memory.Triple w s (moveOtherSnapshotsProg G st.subsets i u l layouts)
      (l.length * (3 * BinaryHeap.Memory.opCost n + 2)) fun layouts' s' =>
        MemInv w s' layouts'
          { st with queues := fun j σ v =>
              if j ∈ l ∧ v = u then
                if σ = σNew then st.queues j σOld u else none
              else st.queues j σ v } ∧
        s'.frontier ≤ s.frontier + l.length * (1 + BinaryHeap.space n) := by
  intro σOld σNew hσ_ne
  induction l generalizing s layouts st with
  | nil =>
    simp only [moveOtherSnapshotsProg, List.length_nil, Nat.zero_mul, Nat.add_zero,
      List.not_mem_nil, false_and, ↓reduceIte]
    exact Memory.Triple.pure ⟨hmem, le_rfl⟩
  | cons j t ih =>
    simp only [moveOtherSnapshotsProg, List.length_cons]
    have hnd : j ∉ t ∧ t.Nodup := List.nodup_cons.mp hl
    have hj_mem : j ≠ i ∧ u ∈ st.subsets j := hl_mem j (by simp)
    have hqj : st.queues j σOld u = some (inducedDeg (G j) (st.subsets j) u) := hq_old j (by simp)
    have hq_new_j : st.queues j σNew u = none := hq_other j (by simp) σNew hσ_ne
    have hact_old := hmem.active j σOld
    cases hloc_old : layouts j σOld with
    | none =>
      rw [hloc_old] at hact_old
      rw [hact_old] at hqj
      simp [IndexedMinPQ.empty] at hqj
    | some LOld =>
      rw [hloc_old] at hact_old
      obtain ⟨hLOld, hinvLOld, habsLOld⟩ := hact_old
      have hu_abs : BinaryHeap.Memory.abs LOld s u =
          some (inducedDeg (G j) (st.subsets j) u + 1) := by
        rw [habsLOld u, hqj]
        rfl
      have hpos_all : ∀ v : Fin n, v ≠ u → ∀ kv,
          BinaryHeap.Memory.abs LOld s v = some kv → 1 ≤ kv := by
        intro v _ kv hkv
        rw [habsLOld v] at hkv
        cases hqv : st.queues j σOld v with
        | none => simp [hqv] at hkv
        | some d =>
          simp only [hqv, Option.map_some, Option.some.injEq] at hkv
          omega
      refine (Memory.Triple.bind (c₁ := 2 * BinaryHeap.Memory.opCost n)
        (c₂ := (BinaryHeap.Memory.opCost n + 2) + t.length * (3 * BinaryHeap.Memory.opCost n + 2))
        ?_).mono (by ring_nf; omega) (fun _ _ h => h)
      refine (deleteArbitraryProg_triple hLOld hinvLOld hu_abs hpos_all).mono le_rfl ?_
      rintro _ s1 ⟨hinv1, hf1, hframe1, habs1⟩
      let st1 : GroupedPQState k n :=
        { st with queues := fun a τ =>
            if a = j ∧ τ = σOld then Function.update (st.queues j σOld) u none
            else st.queues a τ }
      have hmem1 : MemInv w s1 layouts st1 := by
        refine memInv_of_heap_update hmem hloc_old hinv1 hf1 hframe1 _ fun v => ?_
        rw [habs1]
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu, habsLOld v]
      have hfit1 : Fits w (s1.frontier + 1 + BinaryHeap.space n) := by
        rw [hf1]
        have hle : s.frontier + 1 + BinaryHeap.space n ≤
            s.frontier + (j :: t).length * (1 + BinaryHeap.space n) := by
          simp only [List.length_cons]
          nlinarith
        exact hfit.of_le hle
      have hkey_le : 1 + inducedDeg (G j) (st.subsets j) u ≤ n := by
        have hlt : inducedDeg (G j) (st.subsets j) u < (st.subsets j).card :=
          inducedDeg_lt_card (G j) hj_mem.2
        have hcard : (st.subsets j).card ≤ n := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (st.subsets j)
        omega
      have hinsCost : 8 * Nat.log 2 n + 9 ≤ BinaryHeap.Memory.opCost n := by
        simp [BinaryHeap.Memory.opCost]
        omega
      have hst1_new : st1.queues j σNew u = none := by
        dsimp only [st1]
        simp [hσ_ne, hq_new_j]
      have hcont : ∀ (LNew : BinaryHeap.Memory.Layout n) (layouts1 : LayoutMap k n)
          (s2 : Memory.State),
          MemInv w s2 layouts1 st1 →
          layouts1 j σNew = some LNew →
          s2.frontier ≤ s1.frontier + (1 + BinaryHeap.space n) →
          Memory.Triple w s2
            (do
              BinaryHeap.Memory.insert LNew u (1 + inducedDeg (G j) (st.subsets j) u)
              moveOtherSnapshotsProg G st.subsets i u t layouts1)
            (BinaryHeap.Memory.opCost n + t.length * (3 * BinaryHeap.Memory.opCost n + 2))
            fun layouts' s' =>
              MemInv w s' layouts'
                { st with queues := fun a τ v =>
                    if a ∈ j :: t ∧ v = u then
                      if τ = σNew then st.queues a σOld u else none
                    else st.queues a τ v } ∧
              s'.frontier ≤ s.frontier + (t.length + 1) * (1 + BinaryHeap.space n) := by
        intro LNew layouts1 s2 hmem2 hloc_new1 hf2
        have hact_new := hmem2.active j σNew
        rw [hloc_new1] at hact_new
        obtain ⟨hLNew, hinvLNew, habsLNew⟩ := hact_new
        have hu_abs_new : BinaryHeap.Memory.abs LNew s2 u = none := by
          rw [habsLNew u, hst1_new]
          rfl
        have hvalid_ins : IndexedMinPQ.valid n (BinaryHeap.Memory.abs LNew s2)
            (.insert u (1 + inducedDeg (G j) (st.subsets j) u)) :=
          ⟨hu_abs_new, hkey_le⟩
        refine Memory.Triple.bind (c₁ := BinaryHeap.Memory.opCost n)
          (c₂ := t.length * (3 * BinaryHeap.Memory.opCost n + 2)) ?_
        refine (BinaryHeap.Memory.insert_triple hLNew hinvLNew hvalid_ins).mono hinsCost ?_
        rintro _ s3 ⟨hstep3, hinv3, hf3, hframe3⟩
        simp only [IndexedMinPQ.step] at hstep3
        have habs3 : BinaryHeap.Memory.abs LNew s3 =
            Function.update (BinaryHeap.Memory.abs LNew s2) u
              (some (1 + inducedDeg (G j) (st.subsets j) u)) :=
          (congrArg Prod.fst hstep3).symm
        let st2 : GroupedPQState k n :=
          { st1 with queues := fun a τ =>
              if a = j ∧ τ = σNew then
                Function.update (st1.queues j σNew) u (some (inducedDeg (G j) (st.subsets j) u))
              else st1.queues a τ }
        have hmem3 : MemInv w s3 layouts1 st2 := by
          refine memInv_of_heap_update hmem2 hloc_new1 hinv3 hf3 hframe3 _ fun v => ?_
          rw [habs3]
          by_cases hvu : v = u
          · subst hvu; simp [Nat.add_comm]
          · simp [hvu, habsLNew v]
        have hfit3 : Fits w (s3.frontier + t.length * (1 + BinaryHeap.space n)) := by
          have hfr : s3.frontier ≤ s.frontier + (1 + BinaryHeap.space n) := by omega
          have hle : s3.frontier + t.length * (1 + BinaryHeap.space n) ≤
              s.frontier + (j :: t).length * (1 + BinaryHeap.space n) := by
            simp only [List.length_cons]
            ring_nf at hfr ⊢
            omega
          exact hfit.of_le hle
        have hq_old3 : ∀ a ∈ t, st2.queues a σOld u =
            some (inducedDeg (G a) (st2.subsets a) u) := by
          intro a ha
          have haj : a ≠ j := fun h => hnd.1 (h ▸ ha)
          have hst2a : st2.queues a σOld u = st.queues a σOld u := by
            dsimp only [st2, st1]
            simp [haj]
          rw [hst2a]
          exact hq_old a (by simp [ha])
        have hq_oth3 : ∀ a ∈ t, ∀ τ ≠ membershipSig st2.subsets u, st2.queues a τ u = none := by
          intro a ha τ hτ
          have haj : a ≠ j := fun h => hnd.1 (h ▸ ha)
          have hst2a : st2.queues a τ u = st.queues a τ u := by
            dsimp only [st2, st1]
            simp [haj]
          rw [hst2a]
          exact hq_other a (by simp [ha]) τ hτ
        refine (ih hmem3 hnd.2 (fun a ha => hl_mem a (by simp [ha])) hq_old3 hq_oth3
          hfit3 hσ_ne).mono le_rfl ?_
        rintro layouts4 s4 ⟨hmem4, hf4⟩
        let stGoal : GroupedPQState k n :=
          { st with queues := fun a τ v =>
              if a ∈ j :: t ∧ v = u then
                if τ = σNew then st.queues a σOld u else none
              else st.queues a τ v }
        have hq_eq : (fun a τ v =>
            if a ∈ t ∧ v = u then
              if τ = σNew then st2.queues a σOld u else none
            else st2.queues a τ v) = stGoal.queues := by
          funext a τ v
          dsimp only [stGoal, st2, st1]
          by_cases hau : v = u
          · subst hau
            by_cases hat : a ∈ t
            · have haj : a ≠ j := fun h => hnd.1 (h ▸ hat)
              simp [hat, haj]
            · by_cases haj : a = j
              · subst haj
                simp only [List.mem_cons, true_or, and_self, ↓reduceIte, hat, false_and]
                by_cases hτ : τ = σNew
                · subst hτ
                  simp [hσ_ne, hqj]
                · by_cases hτo : τ = σOld
                  · subst hτo
                    simp [hσ_ne.symm]
                  · simp only [true_and, hτ, hτo, ↓reduceIte]
                    exact hq_other a (by simp) τ hτo
              · simp [hat, haj]
          · by_cases hat : a ∈ t
            · have haj : a ≠ j := fun h => hnd.1 (h ▸ hat)
              simp [hau, haj]
            · by_cases haj : a = j
              · subst haj
                simp only [List.mem_cons, true_or, hau, and_false, ↓reduceIte, hat]
                by_cases hτn : τ = σNew <;> by_cases hτo : τ = σOld
                · exact False.elim (hσ_ne (hτn.symm.trans hτo))
                · simp [hτn, hau, hσ_ne]
                · simp [hτo, hau, hσ_ne.symm]
                · simp [hτn, hτo]
              · simp [hau, hat, haj]
        refine ⟨⟨hmem4.zeroAbove, hmem4.n_fits, fun a τ => by
          have hact := hmem4.active a τ
          change match layouts4 a τ with
            | none => _ = IndexedMinPQ.empty n
            | some L => L.Valid w n ∧ BinaryHeap.Memory.Inv L s4 ∧
                ∀ v : Fin n, BinaryHeap.Memory.abs L s4 v = Option.map (· + 1) _ at hact
          have hslice := congrFun (congrFun hq_eq a) τ
          rw [← hslice]
          exact hact, hmem4.disjoint⟩, ?_⟩
        have hmul : (t.length + 1) * (1 + BinaryHeap.space n) =
            (1 + BinaryHeap.space n) + t.length * (1 + BinaryHeap.space n) := by ring
        omega
      cases hloc_new : layouts j σNew with
      | some LNew =>
        simp only [LawfulMonad.pure_bind]
        refine (hcont LNew layouts s1 hmem1 hloc_new (by omega)).mono (by omega) (fun _ _ h => h)
      | none =>
        simp only [LawfulMonad.pure_bind]
        refine (BinaryHeap.Memory.allocLayout_bind
          (c := BinaryHeap.Memory.opCost n + t.length * (3 * BinaryHeap.Memory.opCost n + 2))
          hfit1 ?_).mono (by omega) (fun _ _ h => h)
        exact hcont _ _ _ (memInv_alloc hmem1 hloc_new) (LayoutMap.set_self layouts j σNew _)
          (by dsimp only; omega)

/-- Imperative `Memory.Prog` executing `GroupedPQState.deleteVertex G st i u` on the underlying
`BinaryHeap.Memory` heaps. -/
def deleteVertexProg {k n : ℕ} (G : Fin k → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
    (st : GroupedPQState k n) (layouts : LayoutMap k n) (i : Fin k) (u : Fin n) :
    Memory.Prog (GroupedPQState k n × LayoutMap k n) := do
  let σOld := membershipSig st.subsets u
  match layouts i σOld with
  | none => pure ()
  | some L => deleteArbitraryProg L u
  let nbrs := (List.finRange n).filter fun v => v ∈ (st.subsets i).erase u ∧ (G i).Adj v u
  decreaseNeighborsProg G st.subsets layouts i nbrs
  let others := (List.finRange k).filter fun j => j ≠ i ∧ u ∈ st.subsets j
  let layouts' ← moveOtherSnapshotsProg G st.subsets i u others layouts
  pure (st.deleteVertex G i u, layouts')

/-- `deleteVertexProg` executes `GroupedPQState.deleteVertex G st i u` in `Memory.spec w`,
preserving `MemInv` and `GroupedPQState.Inv`, in at most
`2 * opCost n + inducedDeg (G i) (st.subsets i) u * opCost n +
((Finset.univ.erase i).filter (fun j => u ∈ st.subsets j)).card * (3 * opCost n + 2)` memory
units, advancing `frontier` by at most `k * (1 + BinaryHeap.space n)`. -/
theorem deleteVertexProg_triple {k n w : ℕ} (G : Fin k → SimpleGraph (Fin n))
    [∀ i, DecidableRel (G i).Adj] {s : Memory.State} {layouts : LayoutMap k n}
    {st : GroupedPQState k n} (hmem : MemInv w s layouts st) (hinv : st.Inv G)
    {i : Fin k} {u : Fin n} (hu : u ∈ st.subsets i)
    (hfit : Fits w (s.frontier + k * (1 + BinaryHeap.space n))) :
    Memory.Triple w s (deleteVertexProg G st layouts i u)
      (2 * BinaryHeap.Memory.opCost n +
        inducedDeg (G i) (st.subsets i) u * BinaryHeap.Memory.opCost n +
        ((Finset.univ.erase i).filter fun j => u ∈ st.subsets j).card *
          (3 * BinaryHeap.Memory.opCost n + 2))
      fun res s' =>
        MemInv w s' res.2 res.1 ∧
        res.1 = st.deleteVertex G i u ∧
        res.1.Inv G ∧
        s'.frontier ≤ s.frontier + k * (1 + BinaryHeap.space n) := by
  unfold deleteVertexProg
  set σOld := membershipSig st.subsets u
  set S' := Function.update st.subsets i ((st.subsets i).erase u)
  set σNew := membershipSig S' u
  have hu_gm : u ∈ groupMembers st.subsets i σOld := (mem_groupMembers_iff _ _ _ _).mpr ⟨hu, rfl⟩
  have hqu : st.queues i σOld u = some (inducedDeg (G i) (st.subsets i) u) :=
    hinv.queue_key i σOld u hu_gm
  have hact_i := hmem.active i σOld
  cases hloc_i : layouts i σOld with
  | none =>
    rw [hloc_i] at hact_i
    rw [hact_i] at hqu
    simp [IndexedMinPQ.empty] at hqu
  | some Li =>
    rw [hloc_i] at hact_i
    obtain ⟨hLi, hinvLi, habsLi⟩ := hact_i
    have hu_abs : BinaryHeap.Memory.abs Li s u =
        some (inducedDeg (G i) (st.subsets i) u + 1) := by
      rw [habsLi u, hqu]
      rfl
    have hpos_i : ∀ v : Fin n, v ≠ u → ∀ kv,
        BinaryHeap.Memory.abs Li s v = some kv → 1 ≤ kv := by
      intro v _ kv hkv
      rw [habsLi v] at hkv
      cases hqv : st.queues i σOld v with
      | none => simp [hqv] at hkv
      | some d =>
        simp only [hqv, Option.map_some, Option.some.injEq] at hkv
        omega
    let nbrs := (List.finRange n).filter fun v => v ∈ (st.subsets i).erase u ∧ (G i).Adj v u
    let others := (List.finRange k).filter fun j => j ≠ i ∧ u ∈ st.subsets j
    have hnbrs_nd : nbrs.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
    have hnbrs_len : nbrs.length = inducedDeg (G i) (st.subsets i) u := by
      rw [inducedDeg_eq_card_filter, ← List.toFinset_card_of_nodup hnbrs_nd]
      congr 1
      ext v
      simp only [nbrs, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hvS⟩, hadj⟩ => ⟨hvS, hadj.symm⟩,
        fun ⟨hvS, hadj⟩ => ⟨⟨(G i).ne_of_adj hadj.symm, hvS⟩, hadj.symm⟩⟩
    have hothers_nd : others.Nodup := List.Nodup.filter _ (List.nodup_finRange k)
    have hothers_len : others.length =
        ((Finset.univ.erase i).filter fun j => u ∈ st.subsets j).card := by
      rw [← List.toFinset_card_of_nodup hothers_nd]
      congr 1
      ext j
      simp [others]
    have hothers_le_k : others.length ≤ k := by
      rw [hothers_len]
      calc ((Finset.univ.erase i).filter fun j => u ∈ st.subsets j).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    simp only [hloc_i]
    refine (Memory.Triple.bind
      (c₁ := 2 * BinaryHeap.Memory.opCost n)
      (c₂ := nbrs.length * BinaryHeap.Memory.opCost n +
        others.length * (3 * BinaryHeap.Memory.opCost n + 2)) ?_).mono
      (by rw [hnbrs_len, hothers_len]; omega) (fun _ _ h => h)
    refine (deleteArbitraryProg_triple hLi hinvLi hu_abs hpos_i).mono le_rfl ?_
    rintro _ s1 ⟨hinv1, hf1, hframe1, habs1⟩
    let st1 : GroupedPQState k n :=
      { st with queues := fun j τ =>
          if j = i ∧ τ = σOld then Function.update (st.queues i σOld) u none
          else st.queues j τ }
    have hmem1 : MemInv w s1 layouts st1 := by
      refine memInv_of_heap_update hmem hloc_i hinv1 hf1 hframe1 _ fun v => ?_
      rw [habs1]
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu, habsLi v]
    have hnbrs_adj : ∀ v ∈ nbrs, v ∈ (st1.subsets i).erase u ∧ (G i).Adj v u := fun v hv => by
      simpa [nbrs, st1] using (List.mem_filter.mp hv).2
    have hnbrs_q : ∀ v ∈ nbrs, st1.queues i (membershipSig st1.subsets v) v =
        some (inducedDeg (G i) (st1.subsets i) v) := fun v hv => by
      have hv_mem := hnbrs_adj v hv
      have hv_ne : v ≠ u := (Finset.mem_erase.mp hv_mem.1).1
      have hv_S : v ∈ st.subsets i := (Finset.mem_erase.mp hv_mem.1).2
      have hv_gm : v ∈ groupMembers st.subsets i (membershipSig st.subsets v) :=
        (mem_groupMembers_iff _ _ _ _).mpr ⟨hv_S, rfl⟩
      dsimp only [st1]
      split_ifs with hcond
      · simp only [Function.update_of_ne hv_ne]
        rw [← hcond.2]
        exact hinv.queue_key i (membershipSig st.subsets v) v hv_gm
      · exact hinv.queue_key i (membershipSig st.subsets v) v hv_gm
    refine (Memory.Triple.bind
      (c₁ := nbrs.length * BinaryHeap.Memory.opCost n)
      (c₂ := others.length * (3 * BinaryHeap.Memory.opCost n + 2)) ?_).mono
      le_rfl (fun _ _ h => h)
    refine (decreaseNeighborsProg_triple G hmem1 i hu nbrs hnbrs_nd hnbrs_adj hnbrs_q).mono
      le_rfl ?_
    rintro _ s2 ⟨hmem2, hf2⟩
    let st2 : GroupedPQState k n :=
      { st1 with queues := fun j σ v =>
          if j = i ∧ v ∈ nbrs ∧ σ = membershipSig st1.subsets v then
            match st1.queues i σ v with
            | none => none
            | some d => some (d - 1)
          else st1.queues j σ v }
    have hothers_mem : ∀ j ∈ others, j ≠ i ∧ u ∈ st2.subsets j := fun j hj => by
      simpa [others, st2, st1] using (List.mem_filter.mp hj).2
    have hothers_q_old : ∀ j ∈ others, st2.queues j (membershipSig st2.subsets u) u =
        some (inducedDeg (G j) (st2.subsets j) u) := fun j hj => by
      have hjm := hothers_mem j hj
      have hj_gm : u ∈ groupMembers st.subsets j σOld :=
        (mem_groupMembers_iff _ _ _ _).mpr ⟨hjm.2, rfl⟩
      have hst2_eq : st2.queues j σOld u = st.queues j σOld u := by
        dsimp only [st2, st1]
        simp [hjm.1]
      rw [show membershipSig st2.subsets u = σOld from rfl, hst2_eq]
      exact hinv.queue_key j σOld u hj_gm
    have hothers_q_other : ∀ j ∈ others, ∀ τ ≠ membershipSig st2.subsets u,
        st2.queues j τ u = none := fun j hj τ hτ => by
      have hjm := hothers_mem j hj
      have hst2_eq : st2.queues j τ u = st.queues j τ u := by
        dsimp only [st2, st1]
        simp [hjm.1]
      rw [hst2_eq, ← IndexedMinPQ.notMem_dom_iff, hinv.queue_dom j τ, mem_groupMembers_iff]
      rintro ⟨_, hsig⟩
      exact hτ hsig.symm
    have hσ_ne : membershipSig (Function.update st2.subsets i ((st2.subsets i).erase u)) u ≠
        membershipSig st2.subsets u := by
      intro heq
      have h1 : (membershipSig st.subsets u) i = true := by
        rw [membershipSig_eq]
        simp [hu]
      have h2 : membershipSig (Function.update st2.subsets i ((st2.subsets i).erase u)) u i =
          false := by
        rw [membershipSig_eq]
        simp [st2, st1]
      have hcontra : false = true := h2.symm.trans ((congrFun heq i).trans h1)
      exact Bool.noConfusion hcontra
    have hfit2 : Fits w (s2.frontier + others.length * (1 + BinaryHeap.space n)) := by
      have hfr : s2.frontier = s.frontier := hf2.trans hf1
      rw [hfr]
      exact hfit.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hothers_le_k) _)
    refine (Memory.Triple.bind
      (c₁ := others.length * (3 * BinaryHeap.Memory.opCost n + 2))
      (c₂ := 0) ?_).mono (by omega) (fun _ _ h => h)
    refine (moveOtherSnapshotsProg_triple G hmem2 i u others hothers_nd hothers_mem
      hothers_q_old hothers_q_other hfit2 hσ_ne).mono le_rfl ?_
    rintro layouts3 s3 ⟨hmem3, hf3⟩
    refine Memory.Triple.pure ?_
    let st3 : GroupedPQState k n :=
      { st2 with queues := fun j σ v =>
          if j ∈ others ∧ v = u then
            if σ = membershipSig (Function.update st2.subsets i ((st2.subsets i).erase u)) u then
              st2.queues j (membershipSig st2.subsets u) u
            else none
          else st2.queues j σ v }
    have hq_eq : st3.queues = (st.deleteVertex G i u).queues := by
      funext j σ v
      rw [GroupedPQState.deleteVertex_queues]
      dsimp only [st3, st2, st1]
      by_cases hji : j = i
      · subst hji
        have hnot_oth : j ∉ others := by simp [others]
        simp only [hnot_oth, false_and, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu
          by_cases hσ : σ = σOld
          · subst hσ
            have hnot_nbrs : v ∉ nbrs := by simp [nbrs]
            simp [hnot_nbrs]
          · have hnot_nbrs : v ∉ nbrs := by simp [nbrs]
            simp only [hnot_nbrs, false_and, ↓reduceIte, hσ, and_false]
            rw [← IndexedMinPQ.notMem_dom_iff, hinv.queue_dom j σ, mem_groupMembers_iff]
            intro ⟨_, hsig⟩
            exact hσ hsig.symm
        · by_cases hmem_v : v ∈ st.subsets j ∧ membershipSig st.subsets v = σ
          · have hv_gm : v ∈ groupMembers st.subsets j σ :=
              (mem_groupMembers_iff _ _ _ _).mpr hmem_v
            have hnbr : v ∈ nbrs ↔ (G j).Adj v u := by
              simp [nbrs, hvu, hmem_v.1]
            by_cases hadj : (G j).Adj v u
            · have hvn : v ∈ nbrs := hnbr.mpr hadj
              by_cases hσ : σ = σOld
              · subst hσ; simp [hvn, hmem_v.2, hvu, hadj]; cases st.queues j σOld v <;> rfl
              · simp [hvn, hmem_v.2, hvu, hadj, hσ]; cases st.queues j σ v <;> rfl
            · have hvn : v ∉ nbrs := mt hnbr.mp hadj
              by_cases hσ : σ = σOld
              · subst hσ; simp [hvn, hvu, hadj]; cases st.queues j σOld v <;> rfl
              · simp [hvn, hvu, hadj, hσ]; cases st.queues j σ v <;> rfl
          · have hv_ngm : v ∉ groupMembers st.subsets j σ := by
              rw [mem_groupMembers_iff]
              exact hmem_v
            have hqnone : st.queues j σ v = none := by
              rw [← IndexedMinPQ.notMem_dom_iff, hinv.queue_dom j σ]
              exact hv_ngm
            have hnot_cond : ¬ (v ∈ nbrs ∧ σ = membershipSig st.subsets v) := by
              rintro ⟨hvn, hσ⟩
              have hvS : v ∈ st.subsets j := by
                simp only [nbrs, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq, Finset.mem_erase] at hvn
                exact hvn.1.2
              exact hmem_v ⟨hvS, hσ.symm⟩
            by_cases hσ : σ = σOld
            · subst hσ
              simp [hnot_cond, hvu, hqnone]
            · simp [hnot_cond, hvu, hqnone, hσ]
      · have hj_oth : j ∈ others ↔ u ∈ st.subsets j := by
          simp [others, hji]
        by_cases hvu : v = u
        · subst hvu
          by_cases hvj : v ∈ st.subsets j
          · have hjo : j ∈ others := hj_oth.mpr hvj
            simp [hji, hjo, hvj]
          · have hjo : j ∉ others := mt hj_oth.mp hvj
            have hqnone : st.queues j σ v = none := by
              rw [← IndexedMinPQ.notMem_dom_iff, hinv.queue_dom j σ, mem_groupMembers_iff]
              exact fun ⟨hvS, _⟩ => hvj hvS
            simp [hji, hjo, hvj, hqnone]
        · simp [hji, hvu]
    have hmem_del : MemInv w s3 layouts3 (st.deleteVertex G i u) :=
      ⟨hmem3.zeroAbove, hmem3.n_fits, fun j σ => by
        have hact := hmem3.active j σ
        rw [← congrFun (congrFun hq_eq j) σ]
        exact hact, hmem3.disjoint⟩
    refine ⟨hmem_del, rfl, GroupedPQState.deleteVertex_inv hinv hu, ?_⟩
    have hfr2 : s2.frontier = s.frontier := hf2.trans hf1
    have hle : others.length * (1 + BinaryHeap.space n) ≤ k * (1 + BinaryHeap.space n) :=
      Nat.mul_le_mul_right _ hothers_le_k
    omega

end Papers.arxiv_2308_15936
