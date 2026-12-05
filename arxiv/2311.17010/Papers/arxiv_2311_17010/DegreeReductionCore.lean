module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.ChainDecomposition
public import Papers.arxiv_2311_17010.EdgeCover
public import Papers.arxiv_2311_17010.Factorization
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Half-Cost Partial Cover Construction for Degree Reduction

Constructs the auxiliary multigraph `G'`, bridge-pads it to a `4`-regular multigraph without
colliding with real edges, decomposes it into two `2`-regular factors via
`cor:4regularFactorization`, and extracts the cheaper half-cost partial cover `F₁ ⊆ L` covering
at least `deg(G_i) - 2` corners of every high-degree chain component (`main.tex:203-229`).

## Main definitions

* `Papers.arxiv_2311_17010.highDegComps`, `highDegCorners`, `isCutEdgeBool`,
  `cornerEdgeCoverInst`, `buildAuxMultigraph`, `safePadTo4Regular`, `extractRealEntries`.
* `Papers.arxiv_2311_17010.computePartialCover`: computes the half-cost partial cover `F₁ ⊆ L`.

## Main results

* `Papers.arxiv_2311_17010.mem_highDegCorners_iff`, `isCutEdgeBool_eq_true_iff`,
  `isCutEdgeBool_eq_false_iff`.
* `Papers.arxiv_2311_17010.computePartialCover_spec`: infeasibility characterization,
  half-optimum cost bound `2 * c(F₁) ≤ c(opt)`, and corner-coverage guarantee on every high-degree
  chain component.
-/

public section

namespace Papers.arxiv_2311_17010

open Cslib.Algorithms.Lean.Euler

/-! ### High-Degree Components, Corners, and Auxiliary Multigraph `G'` -/

/-- The list of chain components of `inst.graph` having cut degree at least `3`. -/
@[expose] def highDegComps (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    List (ChainComponent (Fin inst.n)) :=
  (findChainDecompositionData inst.graph).1.filter fun c =>
    3 ≤ componentDegree inst.graph c.verts

/-- The set `N` of corners of all chain components of cut degree at least `3` (`main.tex:204`). -/
@[expose] def highDegCorners (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    Finset (Fin inst.n) :=
  (highDegComps inst).foldl (fun acc c => acc ∪ corners inst.graph c.verts) ∅

/-- Decidable check for whether an edge `e` lies in the cut `δ(G_i)` of some chain component. -/
@[expose] def isCutEdgeBool (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (e : Sym2 (Fin inst.n)) : Bool :=
  (findChainDecompositionData inst.graph).1.any fun c => decide (e ∈ cutEdges inst.graph c.verts)

/-- Minimum `N`-Edge Cover instance on the link graph `(V, L)` requiring all high-degree corners
`highDegCorners inst` (`main.tex:206`). -/
@[expose] def cornerEdgeCoverInst (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] : NEdgeCoverInstance where
  n := inst.n
  graph := SimpleGraph.fromEdgeSet (inst.links : Set (Sym2 (Fin inst.n)))
  req := highDegCorners inst
  cost := fun e => (inst.cost e : ℤ)

/-- Decidable adjacency instance for `cornerEdgeCoverInst inst`. -/
instance instDecidableRelCornerGraph (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    DecidableRel (cornerEdgeCoverInst inst).graph.Adj := by
  unfold cornerEdgeCoverInst
  intro u v
  dsimp only
  exact decidable_of_iff (s(u, v) ∈ inst.links ∧ u ≠ v)
    (by rw [SimpleGraph.fromEdgeSet_adj]; rfl)

/-- Canonical duplicate-free list of links in a finite subset `E ⊆ inst.links` (each represented as
an ordered pair `(u, v)` with `u.1 < v.1`). -/
@[expose] def edgeFinsetToOrderedPairs {n : ℕ} (E : Finset (Sym2 (Fin n))) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.1 < v.1 ∧ s(u, v) ∈ E)).map fun v => (u, v)

/-- Index of the unique high-degree component containing `u` as a corner, if any. -/
@[expose] def highDegCompIdx (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (u : Fin inst.n) : Option ℕ :=
  let comps := highDegComps inst
  (List.range comps.length).find? fun j =>
    match comps[j]? with
    | some c => decide (u ∈ corners inst.graph c.verts)
    | none => false

/-- Recursive worker for `buildAuxMultigraph`: maps each link `(u, v)` to a labeled auxiliary
multigraph edge on `0, …, k + t`, recording newly satisfied corners. -/
@[expose] def buildAuxMultigraphGo (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (k idx : ℕ) (sat : Finset (Fin inst.n)) :
    List (Fin inst.n × Fin inst.n) →
    List ((ℕ × ℕ) × Sym2 (Fin inst.n) × Finset (Fin inst.n))
  | [] => []
  | (u, v) :: rest =>
    let cu := if u ∈ sat then none else highDegCompIdx inst u
    let cv := if v ∈ sat then none else highDegCompIdx inst v
    match cu, cv with
    | some a, some b =>
      ((a, b), s(u, v), {u, v}) :: buildAuxMultigraphGo inst k (idx +
        1) (insert u (insert v sat)) rest
    | some a, none =>
      ((a, k + idx), s(u, v), {u}) :: buildAuxMultigraphGo inst k (idx + 1) (insert u sat) rest
    | none, some b =>
      ((k + idx, b), s(u, v), {v}) :: buildAuxMultigraphGo inst k (idx + 1) (insert v sat) rest
    | none, none =>
      buildAuxMultigraphGo inst k (idx + 1) sat rest

/-- Step constructing the labeled auxiliary multigraph `H_labeled` from an ordered list of links
`pairs` of `E_C` (`main.tex:211-219`): each link satisfies any previously unsatisfied corner in
`highDegCorners inst`, adding a real edge `(a, b)` on `0, …, k + t` labeled with `s(u, v)` and
recording the newly satisfied corners. -/
@[expose] def buildAuxMultigraph (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (pairs : List (Fin inst.n × Fin inst.n)) :
    List ((ℕ × ℕ) × Sym2 (Fin inst.n) × Finset (Fin inst.n)) :=
  buildAuxMultigraphGo inst (highDegComps inst).length 0 ∅ pairs

/-- Bridge-padding a sub-`4`-regular multigraph `H` on `0, …, n₀ - 1` so that no dummy edge ever
has both endpoints `< n₀`: every deficit stub of `v < n₀` connects to a fresh dummy vertex
`n₀ + s`, and the fresh dummy vertices are then padded among themselves via `pad4DummyEdges`. -/
@[expose] def safePadTo4Regular (n₀ : ℕ) (H : List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  let stubs := (List.range n₀).flatMap fun v => List.replicate (4 - degree H v) v
  let m := stubs.length
  let bridges := (List.range m).filterMap fun s =>
    stubs[s]?.map fun v => (v, n₀ + s)
  -- Each dummy vertex `n₀ + s` has degree `1` in `bridges`, so add `3` self/paired stubs among
  -- dummy vertices using `pad4DummyEdges` shifted by `n₀`!
  let dumStubs := (List.range m).flatMap fun s => List.replicate 3 s
  let dumEdges := (pairUp dumStubs).map fun p => (n₀ + p.1, n₀ + p.2)
  -- Note: `3 * m` is even because `m = ∑ (4 - deg H v)` is even!
  (n₀ + m, H ++ bridges ++ dumEdges)

/-- Recursive worker for `extractRealEntries`: partitions labeled entries `H_lab` into those
whose undirected endpoint pair matches an occurrence in `rem` and the remaining entries. -/
@[expose] def extractRealEntriesGo {α : Type*} (rem : List (Sym2 ℕ)) :
    List ((ℕ × ℕ) × α) → List ((ℕ × ℕ) × α) × List ((ℕ × ℕ) × α)
  | [] => ([], [])
  | entry :: rest =>
    let p := undirected entry.1
    if rem.contains p then
      let (a, b) := extractRealEntriesGo (rem.erase p) rest
      (entry :: a, b)
    else
      let (a, b) := extractRealEntriesGo rem rest
      (a, entry :: b)

/-- Given an edge list `P` from `decompose4RegularList` and the original labeled real edge list
`H_lab` (whose edges all lie inside `[0, n₀)`), greedily extracts the real labeled entries whose
undirected endpoint pairs appear in `P`, matching multiplicities cleanly. -/
@[expose] def extractRealEntries {α : Type*} (n₀ : ℕ) (P : List (ℕ × ℕ))
    (H_lab : List ((ℕ × ℕ) × α)) : List ((ℕ × ℕ) × α) × List ((ℕ × ℕ) × α) :=
  let realP := P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)
  extractRealEntriesGo (realP.map undirected) H_lab

/-- **Half-cost partial cover `F₁`** (`main.tex:206-229`): solves Minimum `N`-Edge Cover on
`highDegCorners inst`, builds `G'`, pads it to `4`-regularity without colliding with real edges,
decomposes into two `2`-regular factors via `decompose4RegularList`, and returns the cheaper half
of links `F₁ ⊆ inst.links`. Returns `none` iff no `N`-edge cover of `highDegCorners inst` exists. -/
@[expose] def computePartialCover (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] : Option (Finset (Sym2 (Fin inst.n))) :=
  match solveNEdgeCover (cornerEdgeCoverInst inst) with
  | none => none
  | some E_C =>
    let pairs := edgeFinsetToOrderedPairs E_C
    let H_lab := buildAuxMultigraph inst pairs
    let k := (highDegComps inst).length
    let n₀ := k + pairs.length
    let H := H_lab.map Prod.fst
    let (N, H_pad) := safePadTo4Regular n₀ H
    let (P₁, _) := decompose4RegularList N H_pad
    let (L₁, L₂) := extractRealEntries n₀ P₁ H_lab
    let F₁ : Finset (Sym2 (Fin inst.n)) := (L₁.map fun x => x.2.1).toFinset
    let F₂ : Finset (Sym2 (Fin inst.n)) := (L₂.map fun x => x.2.1).toFinset
    if coverCost inst F₁ ≤ coverCost inst F₂ then some F₁ else some F₂


/-! ### Membership and Cut-Edge Characterizations -/

/-- A vertex belongs to `highDegCorners inst` iff it is a corner of some high-degree component. -/
theorem mem_highDegCorners_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (u : Fin inst.n) :
    u ∈ highDegCorners inst ↔
      ∃ c ∈ highDegComps inst, u ∈ corners inst.graph c.verts := by
  unfold highDegCorners
  have haux : ∀ (L : List (ChainComponent (Fin inst.n))) (init : Finset (Fin inst.n)),
      u ∈ L.foldl (fun acc c => acc ∪ corners inst.graph c.verts) init ↔
        u ∈ init ∨ ∃ c ∈ L, u ∈ corners inst.graph c.verts := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      rw [List.foldl_cons, ih, Finset.mem_union]
      simp only [List.mem_cons]
      constructor
      · rintro ((h1 | h2) | ⟨c, hc, hu⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨a, Or.inl rfl, h2⟩
        · exact Or.inr ⟨c, Or.inr hc, hu⟩
      · rintro (h1 | ⟨c, rfl | hc, hu⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hu)
        · exact Or.inr ⟨c, hc, hu⟩
  simpa using haux (highDegComps inst) ∅


/-- `isCutEdgeBool inst e = true` iff `e` lies in the cut of some chain component. -/
theorem isCutEdgeBool_eq_true_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (e : Sym2 (Fin inst.n)) :
    isCutEdgeBool inst e = true ↔
      ∃ c ∈ (findChainDecompositionData inst.graph).1, e ∈ cutEdges inst.graph c.verts := by
  simp [isCutEdgeBool]


/-- `isCutEdgeBool inst e = false` iff `e` lies in the cut of no chain component. -/
theorem isCutEdgeBool_eq_false_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (e : Sym2 (Fin inst.n)) :
    isCutEdgeBool inst e = false ↔
      ∀ c ∈ (findChainDecompositionData inst.graph).1, e ∉ cutEdges inst.graph c.verts := by
  rw [Bool.eq_false_iff, ne_eq, isCutEdgeBool_eq_true_iff]
  push Not; rfl


/-! ### Part 1: Cost and Corner-Coverage Guarantees of `computePartialCover` -/

lemma safePadTo4Regular_spec {n₀ : ℕ} {H : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ H, e.1 < n₀ ∧ e.2 < n₀)
    (hdeg : ∀ v < n₀, degree H v ≤ 4) :
    n₀ ≤ (safePadTo4Regular n₀ H).1 ∧
    (∀ e ∈ (safePadTo4Regular n₀ H).2,
      e.1 < (safePadTo4Regular n₀ H).1 ∧ e.2 < (safePadTo4Regular n₀ H).1) ∧
    (∀ v < (safePadTo4Regular n₀ H).1, degree (safePadTo4Regular n₀ H).2 v = 4) ∧
    ((safePadTo4Regular n₀ H).2.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) = H ∧
    (∀ v < n₀,
      degree ((safePadTo4Regular n₀ H).2.filter fun e => !(decide (e.1 < n₀ ∧ e.2 < n₀))) v =
        4 - degree H v) := by
  unfold safePadTo4Regular
  dsimp only
  set stubs := (List.range n₀).flatMap fun v => List.replicate (4 - degree H v) v
  set m := stubs.length
  set bridges := (List.range m).filterMap fun s => stubs[s]?.map fun v => (v, n₀ + s)
  set dumStubs := (List.range m).flatMap fun s => List.replicate 3 s
  set dumEdges := (pairUp dumStubs).map fun p => (n₀ + p.1, n₀ + p.2)
  have hstubs_lt : ∀ v ∈ stubs, v < n₀ := by
    intro v hv
    simp only [stubs, List.mem_flatMap, List.mem_range, List.mem_replicate] at hv
    obtain ⟨w, hw, _, rfl⟩ := hv; exact hw
  have hstubs_count : ∀ v < n₀, stubs.count v = 4 - degree H v := by
    intro v hv
    have haux : ∀ L : List ℕ, L.Nodup →
        (L.flatMap fun w => List.replicate (4 - degree H w) w).count v =
          if v ∈ L then 4 - degree H v else 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        obtain ⟨haL, hLnd⟩ := List.nodup_cons.mp hL
        rw [List.flatMap_cons, List.count_append, ih hLnd, List.count_replicate]
        by_cases hva : v = a
        · subst hva; simp [haL]
        · simp [hva, Ne.symm hva]
    simpa [stubs, hv] using haux (List.range n₀) List.nodup_range
  have hm_even : Even m := by
    have hlen : m = ((List.range n₀).map fun v => 4 - degree H v).sum := by
      simp [m, stubs, List.length_flatMap]
    have hsum_add : ((List.range n₀).map fun v => 4 - degree H v).sum +
        ((List.range n₀).map (degree H)).sum = 4 * n₀ := by
      have haux : ∀ L : List ℕ, (∀ v ∈ L, degree H v ≤ 4) →
          (L.map fun v => 4 - degree H v).sum + (L.map (degree H)).sum = 4 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons a L ih =>
          have ha := hL a List.mem_cons_self
          have ih' := ih fun v hv => hL v (List.mem_cons_of_mem a hv)
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      simpa using haux (List.range n₀) fun v hv => hdeg v (List.mem_range.mp hv)
    have hhand := sum_map_degree (H := H) (V := List.range n₀) List.nodup_range fun e he => by
      have := hdom e he; simp [this.1, this.2]
    refine ⟨2 * n₀ - H.length, ?_⟩
    omega
  have hbridges_eq : bridges = (List.range m).map fun s => (stubs.getD s 0, n₀ + s) := by
    have haux : ∀ (L : List ℕ), (∀ s ∈ L, s < m) →
        (L.filterMap fun s => stubs[s]?.map fun v => (v, n₀ + s)) =
          L.map fun s => (stubs.getD s 0, n₀ + s) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons s L ih =>
        have hs := hL s List.mem_cons_self
        rw [List.filterMap_cons, List.map_cons, List.getElem?_eq_getElem hs]
        simp only [Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
          Option.getD_some]
        congr 1
        exact ih fun x hx => hL x (List.mem_cons_of_mem s hx)
    exact haux (List.range m) fun s hs => List.mem_range.mp hs
  have hbridges_dom : ∀ e ∈ bridges, e.1 < n₀ ∧ n₀ ≤ e.2 ∧ e.2 < n₀ + m := by
    intro e he
    rw [hbridges_eq, List.mem_map] at he
    obtain ⟨s, hs, rfl⟩ := he
    have hs' := List.mem_range.mp hs
    have hget : stubs.getD s 0 = stubs[s]'hs' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs']
    rw [hget]
    exact ⟨hstubs_lt _ (List.getElem_mem hs'), by omega, by omega⟩
  have hbridges_deg_orig : ∀ v < n₀, degree bridges v = 4 - degree H v := by
    intro v hv
    rw [← hstubs_count v hv, hbridges_eq]
    have haux : ∀ (k : ℕ) (hk : k ≤ m),
        degree ((List.range k).map fun s => (stubs.getD s 0, n₀ + s)) v =
          (stubs.take k).count v := by
      intro k
      induction k with
      | zero => intro _; simp [degree]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, degree_append, ih (by omega),
          List.map_singleton, degree, List.map_singleton, List.sum_singleton,
          List.take_add_one, List.getElem?_eq_getElem (by omega : k < m), Option.toList_some,
          List.count_append, List.count_singleton]
        have hget : stubs.getD k 0 = stubs[k]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < m)]
        rw [hget]
        have hne2 : v ≠ n₀ + k := by omega
        dsimp only [ends]
        simp only [hne2, ↓reduceIte, Nat.add_zero]
        by_cases heq : v = stubs[k]'(by omega)
        · rw [heq]; simp
        · simp [heq, Ne.symm heq]
    simpa [m] using haux m le_rfl
  have hbridges_deg_dum : ∀ s < m, degree bridges (n₀ + s) = 1 := by
    intro s hs
    rw [hbridges_eq]
    have haux : ∀ (L : List ℕ), L.Nodup → (∀ t ∈ L, t < m) →
        degree (L.map fun t => (stubs.getD t 0, n₀ + t)) (n₀ + s) = if s ∈ L then 1 else 0 := by
      intro L hLnd hLlt
      induction L with
      | nil => simp [degree]
      | cons t L ih =>
        obtain ⟨htL, hLnd'⟩ := List.nodup_cons.mp hLnd
        have ht := hLlt t List.mem_cons_self
        have hget : stubs.getD t 0 = stubs[t]'ht := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
        have hne1 : n₀ + s ≠ stubs.getD t 0 := by
          rw [hget]; have := hstubs_lt _ (List.getElem_mem ht); omega
        rw [List.map_cons, degree_cons, ih hLnd' (fun x hx => hLlt x (List.mem_cons_of_mem t hx))]
        dsimp only [ends]
        simp only [hne1, ↓reduceIte, Nat.zero_add, List.mem_cons]
        by_cases hst : s = t
        · subst hst; simp [htL]
        · simp [hst]
    simpa [hs] using haux (List.range m) List.nodup_range (fun t ht => List.mem_range.mp ht)
  have hdum_dom : ∀ e ∈ dumEdges, n₀ ≤ e.1 ∧ e.1 < n₀ + m ∧ n₀ ≤ e.2 ∧ e.2 < n₀ + m := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hmem : ∀ x ∈ dumStubs, x < m := by
      intro x hx
      simp only [dumStubs, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
      obtain ⟨t, ht, _, rfl⟩ := hx; exact ht
    have hpair_mem : ∀ (L : List ℕ) {q : ℕ × ℕ}, q ∈ pairUp L → q.1 ∈ L ∧ q.2 ∈ L := by
      intro L
      fun_induction pairUp L with
      | case1 a b rest ih =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨by simp, by simp⟩
        · obtain ⟨h1, h2⟩ := ih hq'; exact ⟨by simp [h1], by simp [h2]⟩
      | case2 _ _ => intro q hq; cases hq
    obtain ⟨h1, h2⟩ := hpair_mem dumStubs hp
    exact ⟨by omega, by have := hmem p.1 h1; omega, by omega, by have := hmem p.2 h2; omega⟩
  have hdum_deg_orig : ∀ v < n₀, degree dumEdges v = 0 := by
    intro v hv
    have haux : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, n₀ ≤ e.1 ∧ n₀ ≤ e.2) → degree L v = 0 := by
      intro L hL
      induction L with
      | nil => simp [degree]
      | cons e L ih =>
        have he := hL e List.mem_cons_self
        rw [degree_cons, ih fun f hf => hL f (List.mem_cons_of_mem e hf)]
        dsimp only [ends]
        have h1 : v ≠ e.1 := by omega
        have h2 : v ≠ e.2 := by omega
        simp [h1, h2]
    exact haux dumEdges fun e he => let h := hdum_dom e he; ⟨h.1, h.2.2.1⟩
  have hdum_deg_dum : ∀ s < m, degree dumEdges (n₀ + s) = 3 := by
    intro s hs
    have hdum_len : Even dumStubs.length := by
      have hl : dumStubs.length = 3 * m := by
        simp [dumStubs, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
      obtain ⟨r, hr⟩ := hm_even
      exact ⟨3 * r, by omega⟩
    have hdeg_shift : ∀ L : List (ℕ × ℕ),
        degree (L.map fun p => (n₀ + p.1, n₀ + p.2)) (n₀ + s) = degree L s := by
      intro L
      induction L with
      | nil => simp [degree]
      | cons e L ih =>
        rw [List.map_cons, degree_cons, degree_cons, ih]
        dsimp only [ends]
        simp [Nat.add_left_cancel_iff]
    rw [hdeg_shift]
    have hdeg_pair : ∀ (L : List ℕ), Even L.length → degree (pairUp L) s = L.count s := by
      intro L
      fun_induction pairUp L with
      | case1 a b rest ih =>
        intro hev
        have hev' : Even rest.length := by
          rcases hev with ⟨r, hr⟩; simp at hr; exact ⟨r - 1, by omega⟩
        rw [degree_cons, ih hev', List.count_cons, List.count_cons]
        dsimp only [ends]
        rcases eq_or_ne s a with rfl | h1 <;> rcases eq_or_ne s b with rfl | h2
        · simp; omega
        · simp [h2, Ne.symm h2]; omega
        · simp [h1, Ne.symm h1]; omega
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      | case2 L hL =>
        intro hev
        cases L with
        | nil => simp [degree]
        | cons a rest =>
          cases rest with
          | nil => simp at hev
          | cons b rest' => exact absurd rfl (hL a b rest')
    rw [hdeg_pair dumStubs hdum_len]
    have hcnt : ∀ L : List ℕ, L.Nodup →
        (L.flatMap fun t => List.replicate 3 t).count s = if s ∈ L then 3 else 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        obtain ⟨haL, hLnd⟩ := List.nodup_cons.mp hL
        rw [List.flatMap_cons, List.count_append, ih hLnd, List.count_replicate]
        by_cases hsa : s = a
        · subst hsa; simp [haL]
        · simp [hsa, Ne.symm hsa]
    simpa [dumStubs, hs] using hcnt (List.range m) List.nodup_range
  have hfilt_H : (H.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) = H :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hdom e he)
  have hfilt_B : (bridges.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; have h := hbridges_dom e he
    simp [not_lt.mpr h.2.1]
  have hfilt_D : (dumEdges.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; have h := hdum_dom e he
    simp [not_lt.mpr h.1]
  have hfilt_neg_H : (H.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; simp [hdom e he]
  have hfilt_neg_B : (bridges.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) = bridges :=
    List.filter_eq_self.mpr fun e he => by
      have h := hbridges_dom e he; simp [not_lt.mpr h.2.1]
  have hfilt_neg_D : (dumEdges.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) = dumEdges :=
    List.filter_eq_self.mpr fun e he => by
      have h := hdum_dom e he; simp [not_lt.mpr h.1]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h3
    · rcases List.mem_append.mp h1 with hH | hB
      · have := hdom e hH; exact ⟨by omega, by omega⟩
      · have := hbridges_dom e hB; exact ⟨by omega, this.2.2⟩
    · have := hdum_dom e h3; exact ⟨this.2.1, this.2.2.2⟩
  · intro v hv
    rw [degree_append, degree_append]
    by_cases hv0 : v < n₀
    · rw [hbridges_deg_orig v hv0, hdum_deg_orig v hv0]
      have := hdeg v hv0; omega
    · set s := v - n₀
      have hs : s < m := by omega
      have hveq : v = n₀ + s := by omega
      rw [hveq, hbridges_deg_dum s hs, hdum_deg_dum s hs]
      have hH0 : degree H (n₀ + s) = 0 := by
        have haux : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e.1 < n₀ ∧ e.2 < n₀) → degree L (n₀ + s) = 0 := by
          intro L hL
          induction L with
          | nil => simp [degree]
          | cons e L ih =>
            have he := hL e List.mem_cons_self
            rw [degree_cons, ih fun f hf => hL f (List.mem_cons_of_mem e hf)]
            dsimp only [ends]
            have h1 : n₀ + s ≠ e.1 := by omega
            have h2 : n₀ + s ≠ e.2 := by omega
            simp [h1, h2]
        exact haux H hdom
      omega
  · rw [List.filter_append, List.filter_append, hfilt_H, hfilt_B, hfilt_D,
      List.append_nil, List.append_nil]
  · intro v hv
    rw [List.filter_append, List.filter_append, hfilt_neg_H, hfilt_neg_B, hfilt_neg_D,
      List.nil_append, degree_append, hbridges_deg_orig v hv, hdum_deg_orig v hv, Nat.add_zero]

lemma extractRealEntries_spec {α : Type*} (n₀ : ℕ) (P : List (ℕ × ℕ))
    (H_lab : List ((ℕ × ℕ) × α))
    (hsub : ∀ p : Sym2 ℕ,
      ((P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected).count p ≤
        ((H_lab.map Prod.fst).map undirected).count p) :
    ((extractRealEntries n₀ P H_lab).1 ++ (extractRealEntries n₀ P H_lab).2).Perm H_lab ∧
    (((extractRealEntries n₀ P H_lab).1.map Prod.fst).map undirected).Perm
      ((P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected) := by
  unfold extractRealEntries
  set rem0 := ((P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected)
  have haux : ∀ (L : List ((ℕ × ℕ) × α)) (rem : List (Sym2 ℕ)),
      (∀ p : Sym2 ℕ, rem.count p ≤ ((L.map Prod.fst).map undirected).count p) →
      ((extractRealEntriesGo rem L).1 ++ (extractRealEntriesGo rem L).2).Perm L ∧
      (((extractRealEntriesGo rem L).1.map Prod.fst).map undirected).Perm rem := by
    intro L
    induction L with
    | nil =>
      intro rem hle
      have hnil : rem = [] := by
        cases rem with
        | nil => rfl
        | cons x xs =>
          have h := hle x
          simp at h
      subst hnil
      exact ⟨List.Perm.refl _, List.Perm.refl _⟩
    | cons entry rest ih =>
      intro rem hle
      unfold extractRealEntriesGo
      set p := undirected entry.1
      by_cases hmem : rem.contains p = true
      · simp only [hmem, ↓reduceIte]
        have hp_in : p ∈ rem := List.contains_iff_mem.mp hmem
        have hle' : ∀ q : Sym2 ℕ,
            (rem.erase p).count q ≤ ((rest.map Prod.fst).map undirected).count q := by
          intro q
          have hq := hle q
          simp only [List.map_cons, List.count_cons, beq_iff_eq] at hq
          rw [List.count_erase]
          by_cases hqp : p = q
          · subst hqp; simp only [p, ↓reduceIte, beq_self_eq_true] at hq ⊢; omega
          · have hqp' : undirected entry.1 ≠ q := hqp
            simp only [hqp', ↓reduceIte, Nat.add_zero, beq_iff_eq, hqp] at hq ⊢; exact hq
        obtain ⟨hperm1, hperm2⟩ := ih (rem.erase p) hle'
        refine ⟨hperm1.cons entry, ?_⟩
        simp only [List.map_cons]
        exact (hperm2.cons p).trans (List.perm_cons_erase hp_in).symm
      · have hmf : rem.contains p = false := Bool.eq_false_iff.mpr hmem
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        have hp_not : p ∉ rem := fun hm => by
          have := List.contains_iff_mem.mpr hm; rw [hmf] at this; cases this
        have hle' : ∀ q : Sym2 ℕ, rem.count q ≤ ((rest.map Prod.fst).map undirected).count q := by
          intro q
          have hq := hle q
          simp only [List.map_cons, List.count_cons, beq_iff_eq] at hq
          by_cases hqp : p = q
          · subst hqp; rw [List.count_eq_zero_of_not_mem hp_not]; exact Nat.zero_le _
          · have hqp' : undirected entry.1 ≠ q := hqp
            simp only [hqp', ↓reduceIte, Nat.add_zero] at hq; exact hq
        obtain ⟨hperm1, hperm2⟩ := ih rem hle'
        refine ⟨?_, hperm2⟩
        have hmid :
            ((extractRealEntriesGo rem rest).1 ++
              entry :: (extractRealEntriesGo rem rest).2).Perm
            (entry :: ((extractRealEntriesGo rem rest).1 ++
              (extractRealEntriesGo rem rest).2)) := List.perm_middle
        exact hmid.trans (hperm1.cons entry)
  exact haux H_lab rem0 hsub

lemma foldl_union_card_eq_degree {α β : Type*} [DecidableEq β] (S : Finset β) (j : ℕ)
    (L : List ((ℕ × ℕ) × α × Finset β))
    (hpw : L.Pairwise fun x y => Disjoint x.2.2 y.2.2)
    (hc : ∀ x ∈ L, (x.2.2 ∩ S).card = ends j x.1) :
    (L.foldl (fun acc x => acc ∪ (x.2.2 ∩ S)) ∅).card = degree (L.map Prod.fst) j := by
  have haux : ∀ (M : List ((ℕ × ℕ) × α × Finset β)) (init : Finset β),
      (M.Pairwise fun x y => Disjoint x.2.2 y.2.2) → (∀ x ∈ M, Disjoint init (x.2.2 ∩ S)) →
      (∀ x ∈ M, (x.2.2 ∩ S).card = ends j x.1) →
      (M.foldl (fun acc x => acc ∪ (x.2.2 ∩ S)) init).card =
        init.card + degree (M.map Prod.fst) j := by
    intro M; induction M with
    | nil => intro init _ _ _; simp [degree]
    | cons x xs ihx =>
      intro init hpw' hdisj' hc'
      obtain ⟨hx_pw, hxs_pw⟩ := List.pairwise_cons.mp hpw'
      rw [List.foldl_cons, List.map_cons, degree_cons]
      have hdisj_next : ∀ y ∈ xs, Disjoint (init ∪ (x.2.2 ∩ S)) (y.2.2 ∩ S) := fun y hy => by
        rw [Finset.disjoint_union_left]
        exact ⟨hdisj' y (List.mem_cons_of_mem x hy),
          (hx_pw y hy).mono Finset.inter_subset_left Finset.inter_subset_left⟩
      rw [ihx (init ∪ (x.2.2 ∩ S)) hxs_pw hdisj_next
        (fun y hy => hc' y (List.mem_cons_of_mem x hy)),
        Finset.card_union_of_disjoint (hdisj' x List.mem_cons_self), hc' x List.mem_cons_self]
      omega
  simpa using haux L ∅ hpw (fun _ _ => Finset.disjoint_empty_left _) hc

lemma mem_foldl_union_iff {α β : Type*} [DecidableEq β] (S : Finset β)
    (M : List ((ℕ × ℕ) × α × Finset β)) (init : Finset β) (u : β) :
    u ∈ M.foldl (fun acc x => acc ∪ (x.2.2 ∩ S)) init ↔ u ∈ init ∨ ∃ x ∈ M, u ∈ x.2.2 ∩ S := by
  induction M generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Finset.mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]; tauto

lemma buildAuxMultigraph_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {E_C : Finset (Sym2 (Fin inst.n))}
    (hEC_sub : E_C ⊆ inst.links)
    (hEC_cov : ∀ u ∈ highDegCorners inst, ∃ e ∈ E_C, u ∈ e) :
    let pairs := edgeFinsetToOrderedPairs E_C
    let H_lab := buildAuxMultigraph inst pairs
    let comps := highDegComps inst
    let k := comps.length
    let n₀ := k + pairs.length
    (∀ x ∈ H_lab, x.1.1 < n₀ ∧ x.1.2 < n₀) ∧
    (∀ x ∈ H_lab, x.2.1 ∈ E_C ∧ ∀ u ∈ x.2.2, u ∈ x.2.1 ∧ u ∈ highDegCorners inst) ∧
    ((H_lab.map fun x => x.2.1).Nodup) ∧
    (H_lab.Pairwise fun x y => Disjoint x.2.2 y.2.2) ∧
    (∀ (j : ℕ) (hj : j < k),
      (∀ x ∈ H_lab, (x.2.2 ∩ corners inst.graph (comps[j]'hj).verts).card = ends j x.1) ∧
      degree (H_lab.map Prod.fst) j = (corners inst.graph (comps[j]'hj).verts).card) ∧
    (∀ t < pairs.length, degree (H_lab.map Prod.fst) (k + t) ≤ 1) := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  set comps := highDegComps inst
  set k := comps.length
  set pairs := edgeFinsetToOrderedPairs E_C
  -- Uniqueness of high-degree component index for every `u ∈ highDegCorners inst`:
  have hcomp_disj : ∀ (j₁ : ℕ) (hj1 : j₁ < k) (j₂ : ℕ) (hj2 : j₂ < k),
      j₁ ≠ j₂ → Disjoint (comps[j₁]'hj1).verts (comps[j₂]'hj2).verts := by
    have hpw : comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts c₂.verts := hspec.2.1.filter _
    intro j₁ hj1 j₂ hj2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw j₁ j₂ hj1 hj2 hlt
    · exact (List.pairwise_iff_getElem.mp hpw j₂ j₁ hj2 hj1 hgt).symm
  have hidx_spec : ∀ u : Fin inst.n,
      (∀ j, highDegCompIdx inst u = some j →
        ∃ hj : j < k, u ∈ corners inst.graph (comps[j]'hj).verts) ∧
      (highDegCompIdx inst u = none ↔ u ∉ highDegCorners inst) := by
    intro u
    unfold highDegCompIdx
    constructor
    · intro j hj
      have hmem := List.mem_of_find?_eq_some hj
      have hjlt : j < k := List.mem_range.mp hmem
      have hp := List.find?_some hj
      rw [List.getElem?_eq_getElem hjlt] at hp
      exact ⟨hjlt, of_decide_eq_true hp⟩
    · constructor
      · intro hnone hu
        obtain ⟨c, hc, huc⟩ := (mem_highDegCorners_iff inst u).mp hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hfalse := List.find?_eq_none.mp hnone j (List.mem_range.mpr hj)
        rw [List.getElem?_eq_getElem hj] at hfalse
        exact hfalse (decide_eq_true huc)
      · intro hnot
        cases h : ((List.range k).find? fun j =>
            match comps[j]? with
            | some c => decide (u ∈ corners inst.graph c.verts)
            | none => false) with
        | none => rfl
        | some j =>
          have hjlt : j < k := List.mem_range.mp (List.mem_of_find?_eq_some h)
          have hp := List.find?_some h
          rw [List.getElem?_eq_getElem hjlt] at hp
          exact absurd ((mem_highDegCorners_iff inst u).mpr
            ⟨comps[j]'hjlt, List.getElem_mem hjlt, of_decide_eq_true hp⟩) hnot
  have hidx_eq : ∀ (u : Fin inst.n) (j : ℕ) (hj : j < k),
      u ∈ corners inst.graph (comps[j]'hj).verts → highDegCompIdx inst u = some j := by
    intro u j hj huc
    cases h : highDegCompIdx inst u with
    | none =>
      exact absurd ((mem_highDegCorners_iff inst u).mpr ⟨comps[j]'hj, List.getElem_mem hj, huc⟩)
        ((hidx_spec u).2.mp h)
    | some j' =>
      obtain ⟨hj', huc'⟩ := (hidx_spec u).1 j' h
      by_contra hne
      have hne' : j' ≠ j := fun heq => hne (by rw [heq])
      exact Finset.disjoint_left.mp (hcomp_disj j' hj' j hj hne')
        (mem_corners_iff.mp huc').1 (mem_corners_iff.mp huc).1
  -- Properties of `pairs = edgeFinsetToOrderedPairs E_C`:
  have hpairs_spec : (∀ p ∈ pairs, p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_C) ∧
      ((pairs.map fun p => s(p.1, p.2)).Nodup) ∧
      (∀ e ∈ E_C, ∃ p ∈ pairs, s(p.1, p.2) = e) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨u, v⟩ hp
      simp only [pairs, edgeFinsetToOrderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq] at hp
      obtain ⟨a, b, ⟨hlt, hmem⟩, rfl, rfl⟩ := hp
      exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp only at *; omega, hmem⟩
    · have hnd_p : pairs.Nodup := by
        unfold pairs edgeFinsetToOrderedPairs
        refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
        · exact ((List.nodup_finRange inst.n).filter _).map fun v₁ v₂ h => (Prod.mk.inj h).2
        · exact (List.nodup_finRange inst.n).imp_of_mem fun {u₁ u₂} _ _ hne p h1 h2 => by
            simp only [List.mem_map] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (Prod.mk.inj heq).1.symm
      rw [List.nodup_map_iff_inj_on hnd_p]
      intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [pairs, edgeFinsetToOrderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq] at h1 h2
      obtain ⟨_, _, ⟨hlt1, _⟩, rfl, rfl⟩ := h1
      obtain ⟨_, _, ⟨hlt2, _⟩, rfl, rfl⟩ := h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · dsimp only at *; omega
    · intro e he
      have hne_e : ∀ u v : Fin inst.n, s(u, v) = e → u ≠ v := by
        intro u v hEq
        have hadj : inst.graph.Adj u v := by
          rw [← SimpleGraph.mem_edgeSet, hEq]; exact inst.links_subset_edges e (hEC_sub he)
        exact inst.graph.ne_of_adj hadj
      revert he hne_e
      refine Sym2.ind (fun u v he hne_e => ?_) e
      have huv : u ≠ v := hne_e u v rfl
      by_cases hlt : u.1 < v.1
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [pairs, edgeFinsetToOrderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
        exact ⟨u, v, ⟨hlt, he⟩, rfl, rfl⟩
      · have hgt : v.1 < u.1 := by have : u.1 ≠ v.1 := fun h => huv (Fin.ext h); omega
        refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [pairs, edgeFinsetToOrderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
        exact ⟨v, u, ⟨hgt, by rwa [Sym2.eq_swap]⟩, rfl, rfl⟩
  -- Inductive invariant for `buildAuxMultigraphGo`:
  have hgo : ∀ (L : List (Fin inst.n × Fin inst.n)) (idx : ℕ) (sat : Finset (Fin inst.n)),
      (∀ p ∈ L, p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_C) →
      ((L.map fun p => s(p.1, p.2)).Nodup) →
      sat ⊆ highDegCorners inst →
      let out := buildAuxMultigraphGo inst k idx sat L
      (∀ x ∈ out, x.1.1 < k + idx + L.length ∧ x.1.2 < k + idx + L.length ∧
        (x.1.1 < k ∨ k + idx ≤ x.1.1) ∧ (x.1.2 < k ∨ k + idx ≤ x.1.2)) ∧
      (∀ x ∈ out, x.2.1 ∈ L.map (fun p => s(p.1, p.2)) ∧
        ∀ u ∈ x.2.2, u ∈ x.2.1 ∧ u ∈ highDegCorners inst ∧ u ∉ sat) ∧
      ((out.map fun x => x.2.1).Nodup) ∧
      (out.Pairwise fun x y => Disjoint x.2.2 y.2.2) ∧
      (∀ u ∈ highDegCorners inst,
        (u ∈ sat ∨ ∃ p ∈ L, u = p.1 ∨ u = p.2) →
        u ∈ sat ∨ ∃ x ∈ out, u ∈ x.2.2) ∧
      (∀ (j : ℕ) (hj : j < k), ∀ x ∈ out,
        (x.2.2 ∩ corners inst.graph (comps[j]'hj).verts).card = ends j x.1) ∧
      (∀ t, t < L.length → degree (out.map Prod.fst) (k + idx + t) ≤ 1) := by
    intro L
    induction L with
    | nil =>
      intro idx sat _ _ _
      refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil, List.Pairwise.nil,
        (fun u _ hu => by rcases hu with h | ⟨_, h, _⟩ <;> [exact Or.inl h; cases h]),
        (fun _ _ _ h => by cases h), (fun _ h => by simp at h)⟩
    | cons p rest ih =>
      intro idx sat hL hLnd hsat
      rcases p with ⟨u, v⟩
      have hne_uv : u ≠ v := (hL (u, v) List.mem_cons_self).1
      have huv_EC : s(u, v) ∈ E_C := (hL (u, v) List.mem_cons_self).2
      have hrest : ∀ q ∈ rest, q.1 ≠ q.2 ∧ s(q.1, q.2) ∈ E_C :=
        fun q hq => hL q (List.mem_cons_of_mem _ hq)
      obtain ⟨huv_not_rest, hrest_nd⟩ := List.nodup_cons.mp hLnd
      have hgo_unfold : buildAuxMultigraphGo inst k idx sat ((u, v) :: rest) =
          let cu := if u ∈ sat then none else highDegCompIdx inst u
          let cv := if v ∈ sat then none else highDegCompIdx inst v
          match cu, cv with
          | some a, some b =>
            ((a, b), s(u, v), {u, v}) ::
              buildAuxMultigraphGo inst k (idx + 1) (insert u (insert v sat)) rest
          | some a, none =>
            ((a, k + idx), s(u, v), {u}) ::
              buildAuxMultigraphGo inst k (idx + 1) (insert u sat) rest
          | none, some b =>
            ((k + idx, b), s(u, v), {v}) ::
              buildAuxMultigraphGo inst k (idx + 1) (insert v sat) rest
          | none, none =>
            buildAuxMultigraphGo inst k (idx + 1) sat rest := rfl
      rw [hgo_unfold]
      dsimp only
      have hcu_info : ∀ a, (if u ∈ sat then none else highDegCompIdx inst u) = some a →
          u ∉ sat ∧ ∃ ha : a < k, u ∈ corners inst.graph (comps[a]'ha).verts := by
        intro a ha
        by_cases hus : u ∈ sat
        · simp only [hus, ↓reduceIte] at ha; cases ha
        · simp only [hus, ↓reduceIte] at ha
          exact ⟨hus, (hidx_spec u).1 a ha⟩
      have hcv_info : ∀ b, (if v ∈ sat then none else highDegCompIdx inst v) = some b →
          v ∉ sat ∧ ∃ hb : b < k, v ∈ corners inst.graph (comps[b]'hb).verts := by
        intro b hb
        by_cases hvs : v ∈ sat
        · simp only [hvs, ↓reduceIte] at hb; cases hb
        · simp only [hvs, ↓reduceIte] at hb
          exact ⟨hvs, (hidx_spec v).1 b hb⟩
      have hcu_none : (if u ∈ sat then none else highDegCompIdx inst u) = none →
          u ∈ sat ∨ u ∉ highDegCorners inst := by
        intro h
        by_cases hus : u ∈ sat
        · exact Or.inl hus
        · simp only [hus, ↓reduceIte] at h
          exact Or.inr ((hidx_spec u).2.mp h)
      have hcv_none : (if v ∈ sat then none else highDegCompIdx inst v) = none →
          v ∈ sat ∨ v ∉ highDegCorners inst := by
        intro h
        by_cases hvs : v ∈ sat
        · exact Or.inl hvs
        · simp only [hvs, ↓reduceIte] at h
          exact Or.inr ((hidx_spec v).2.mp h)
      have hdeg_zero_idx : ∀ (out' : List ((ℕ × ℕ) × Sym2 (Fin inst.n) × Finset (Fin inst.n))),
          (∀ x ∈ out', (x.1.1 < k ∨ k + (idx + 1) ≤ x.1.1) ∧
            (x.1.2 < k ∨ k + (idx + 1) ≤ x.1.2)) →
          degree (out'.map Prod.fst) (k + idx) = 0 := by
        intro out' hout'
        induction out' with
        | nil => simp [degree]
        | cons x xs ihx =>
          have hx := hout' x List.mem_cons_self
          rw [List.map_cons, degree_cons, ihx fun y hy => hout' y (List.mem_cons_of_mem x hy)]
          dsimp only [ends]
          have h1 : k + idx ≠ x.1.1 := by rcases hx.1 with h | h <;> omega
          have h2 : k + idx ≠ x.1.2 := by rcases hx.2 with h | h <;> omega
          simp [h1, h2]
      cases hcu : (if u ∈ sat then none else highDegCompIdx inst u) with
      | some a =>
        obtain ⟨hu_nsat, ha_lt, hu_c⟩ := hcu_info a hcu
        have hu_hi : u ∈ highDegCorners inst :=
          (mem_highDegCorners_iff inst u).mpr ⟨comps[a]'ha_lt, List.getElem_mem ha_lt, hu_c⟩
        cases hcv : (if v ∈ sat then none else highDegCompIdx inst v) with
        | some b =>
          dsimp only
          obtain ⟨hv_nsat, hb_lt, hv_c⟩ := hcv_info b hcv
          have hv_hi : v ∈ highDegCorners inst :=
            (mem_highDegCorners_iff inst v).mpr ⟨comps[b]'hb_lt, List.getElem_mem hb_lt, hv_c⟩
          have hsat' : insert u (insert v sat) ⊆ highDegCorners inst :=
            Finset.insert_subset hu_hi (Finset.insert_subset hv_hi hsat)
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (idx + 1) (insert u (insert v sat)) hrest
            hrest_nd hsat'
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · dsimp only; exact ⟨by omega, by omega, Or.inl ha_lt, Or.inl hb_lt⟩
            · have := h1 x hxr
              exact ⟨by simp; omega, by simp; omega,
                by rcases this.2.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)],
                by rcases this.2.2.2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · refine ⟨List.mem_cons_self, fun w hw => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact ⟨by simp, hu_hi, hu_nsat⟩
              · exact ⟨by simp, hv_hi, hv_nsat⟩
            · obtain ⟨hm, hall⟩ := h2 x hxr
              exact ⟨List.mem_cons_of_mem _ hm, fun w hw =>
                let ⟨hw1, hw2, hw3⟩ := hall w hw
                ⟨hw1, hw2, fun hs => hw3 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))⟩⟩
          · rw [List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => by
              obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
              dsimp only at hxe; have hm := (h2 x hx).1; rw [hxe] at hm
              exact huv_not_rest hm, h3⟩
          · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, h4⟩
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have hns := ((h2 y hy).2 w hw2).2.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact hns (Finset.mem_insert_self _ _)
            · exact hns (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · intro w hwhi hw_cond
            by_cases hws : w ∈ sat
            · exact Or.inl hws
            · by_cases hwu : w = u
              · subst hwu; exact Or.inr ⟨_, List.mem_cons_self, by simp⟩
              · by_cases hwv : w = v
                · subst hwv; exact Or.inr ⟨_, List.mem_cons_self, by simp⟩
                · have hcond' : w ∈ insert u (insert v sat) ∨ ∃ q ∈ rest, w = q.1 ∨ w = q.2 := by
                    rcases hw_cond with h | ⟨q, hq, hqw⟩
                    · exact absurd h hws
                    · rcases List.mem_cons.mp hq with rfl | hqr
                      · rcases hqw with rfl | rfl <;> contradiction
                      · exact Or.inr ⟨q, hqr, hqw⟩
                  rcases h5 w hwhi hcond' with hins | ⟨x, hx, hwx⟩
                  · simp [hwu, hwv, hws] at hins
                  · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hwx⟩
          · intro j hj x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · dsimp only [ends]
              have hja : j = a ↔ u ∈ corners inst.graph (comps[j]'hj).verts :=
                ⟨fun h => h ▸ hu_c, fun h => by
                  have := hidx_eq u j hj h; have := hidx_eq u a ha_lt hu_c
                  exact (Option.some.inj (‹_ = some a›.symm.trans ‹_ = some j›)).symm⟩
              have hjb : j = b ↔ v ∈ corners inst.graph (comps[j]'hj).verts :=
                ⟨fun h => h ▸ hv_c, fun h => by
                  have := hidx_eq v j hj h; have := hidx_eq v b hb_lt hv_c
                  exact (Option.some.inj (‹_ = some b›.symm.trans ‹_ = some j›)).symm⟩
              by_cases h1j : j = a <;> by_cases h2j : j = b
              · have huin := hja.mp h1j; have hvin := hjb.mp h2j
                have heq_set : ({u, v} : Finset (Fin inst.n)) ∩
                    corners inst.graph (comps[j]'hj).verts = {u, v} :=
                  Finset.inter_eq_left.mpr fun w hw => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl <;> assumption
                rw [heq_set, Finset.card_pair hne_uv]; split_ifs; omega
              · have huin := hja.mp h1j; have hvout : v ∉ corners inst.graph (comps[j]'hj).verts :=
                  fun h => h2j (hjb.mpr h)
                have heq_set : ({u, v} : Finset (Fin inst.n)) ∩
                    corners inst.graph (comps[j]'hj).verts = {u} := by
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨by rintro ⟨rfl | rfl, hw⟩ <;> [rfl; exact absurd hw hvout],
                    by rintro rfl; exact ⟨Or.inl rfl, huin⟩⟩
                rw [heq_set, Finset.card_singleton]; split_ifs; omega
              · have huout : u ∉ corners inst.graph (comps[j]'hj).verts :=
                  fun h => h1j (hja.mpr h)
                have hvin := hjb.mp h2j
                have heq_set : ({u, v} : Finset (Fin inst.n)) ∩
                    corners inst.graph (comps[j]'hj).verts = {v} := by
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨by rintro ⟨rfl | rfl, hw⟩ <;> [exact absurd hw huout; rfl],
                    by rintro rfl; exact ⟨Or.inr rfl, hvin⟩⟩
                rw [heq_set, Finset.card_singleton]; split_ifs; omega
              · have huout : u ∉ corners inst.graph (comps[j]'hj).verts :=
                  fun h => h1j (hja.mpr h)
                have hvout : v ∉ corners inst.graph (comps[j]'hj).verts :=
                  fun h => h2j (hjb.mpr h)
                have heq_set : ({u, v} : Finset (Fin inst.n)) ∩
                    corners inst.graph (comps[j]'hj).verts = ∅ := by
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                    Finset.notMem_empty, iff_false, not_and]
                  rintro (rfl | rfl) <;> assumption
                rw [heq_set, Finset.card_empty]; split_ifs; omega
            · exact h6 j hj x hxr
          · intro t ht
            rw [List.map_cons, degree_cons]
            have hne1 : k + idx + t ≠ a := by omega
            have hne2 : k + idx + t ≠ b := by omega
            dsimp only [ends]; simp only [hne1, hne2, ↓reduceIte, Nat.zero_add]
            cases t with
            | zero =>
              change degree ((buildAuxMultigraphGo inst k (idx + 1)
                (insert u (insert v sat)) rest).map Prod.fst) (k + idx) ≤ 1
              rw [hdeg_zero_idx _ (fun x hx => let hh := h1 x hx; ⟨hh.2.2.1, hh.2.2.2⟩)]
              exact Nat.zero_le 1
            | succ t' =>
              rw [show k + idx + (t' + 1) = k + (idx + 1) + t' by omega]
              exact h7 t' (by simp at ht; omega)
        | none =>
          dsimp only
          have hv_done := hcv_none hcv
          have hsat' : insert u sat ⊆ highDegCorners inst := Finset.insert_subset hu_hi hsat
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (idx + 1) (insert u sat) hrest hrest_nd hsat'
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · dsimp only; exact ⟨by simp; omega, by simp, Or.inl ha_lt, Or.inr (by omega)⟩
            · have := h1 x hxr
              exact ⟨by simp; omega, by simp; omega,
                by rcases this.2.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)],
                by rcases this.2.2.2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · refine ⟨List.mem_cons_self, fun w hw => ?_⟩
              rw [Finset.mem_singleton.mp hw]; exact ⟨by simp, hu_hi, hu_nsat⟩
            · obtain ⟨hm, hall⟩ := h2 x hxr
              exact ⟨List.mem_cons_of_mem _ hm, fun w hw =>
                let ⟨hw1, hw2, hw3⟩ := hall w hw
                ⟨hw1, hw2, fun hs => hw3 (Finset.mem_insert_of_mem hs)⟩⟩
          · rw [List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => by
              obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
              dsimp only at hxe; have hm := (h2 x hx).1; rw [hxe] at hm
              exact huv_not_rest hm, h3⟩
          · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, h4⟩
            rw [Finset.disjoint_singleton_left]
            intro hu_in; exact ((h2 y hy).2 u hu_in).2.2 (Finset.mem_insert_self _ _)
          · intro w hwhi hw_cond
            by_cases hws : w ∈ sat
            · exact Or.inl hws
            · by_cases hwu : w = u
              · subst hwu; exact Or.inr ⟨_, List.mem_cons_self, by simp⟩
              · have hcond' : w ∈ insert u sat ∨ ∃ q ∈ rest, w = q.1 ∨ w = q.2 := by
                  rcases hw_cond with h | ⟨q, hq, hqw⟩
                  · exact absurd h hws
                  · rcases List.mem_cons.mp hq with rfl | hqr
                    · rcases hqw with rfl | rfl
                      · exact absurd rfl hwu
                      · rcases hv_done with h | h
                        · exact absurd h hws
                        · exact absurd hwhi h
                    · exact Or.inr ⟨q, hqr, hqw⟩
                rcases h5 w hwhi hcond' with hins | ⟨x, hx, hwx⟩
                · simp [hwu, hws] at hins
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hwx⟩
          · intro j hj x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · dsimp only [ends]
              have hne_d : j ≠ k + idx := by omega
              simp only [hne_d, ↓reduceIte, Nat.add_zero]
              have hja : j = a ↔ u ∈ corners inst.graph (comps[j]'hj).verts :=
                ⟨fun h => h ▸ hu_c, fun h => by
                  have := hidx_eq u j hj h; have := hidx_eq u a ha_lt hu_c
                  exact (Option.some.inj (‹_ = some a›.symm.trans ‹_ = some j›)).symm⟩
              by_cases h1j : j = a
              · rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hja.mp h1j)),
                  Finset.card_singleton]; simp [h1j]
              · have huout : u ∉ corners inst.graph (comps[j]'hj).verts :=
                  fun h => h1j (hja.mpr h)
                have hemp : ({u} : Finset (Fin inst.n)) ∩
                    corners inst.graph (comps[j]'hj).verts = ∅ := by
                  ext w; simp [huout]
                rw [hemp, Finset.card_empty]; simp [h1j]
            · exact h6 j hj x hxr
          · intro t ht
            rw [List.map_cons, degree_cons]
            have hne1 : k + idx + t ≠ a := by omega
            dsimp only [ends]; simp only [hne1, ↓reduceIte, Nat.zero_add]
            cases t with
            | zero =>
              rw [Nat.add_zero,
                hdeg_zero_idx _ (fun x hx => let hh := h1 x hx; ⟨hh.2.2.1, hh.2.2.2⟩)]
              simp only [↓reduceIte, Nat.add_zero, le_rfl]
            | succ t' =>
              have hne2 : k + idx + (t' + 1) ≠ k + idx := by omega
              simp only [hne2, ↓reduceIte, Nat.zero_add]
              rw [show k + idx + (t' + 1) = k + (idx + 1) + t' by omega]
              exact h7 t' (by simp at ht; omega)
      | none =>
        have hu_done := hcu_none hcu
        cases hcv : (if v ∈ sat then none else highDegCompIdx inst v) with
        | some b =>
          dsimp only
          obtain ⟨hv_nsat, hb_lt, hv_c⟩ := hcv_info b hcv
          have hv_hi : v ∈ highDegCorners inst :=
            (mem_highDegCorners_iff inst v).mpr ⟨comps[b]'hb_lt, List.getElem_mem hb_lt, hv_c⟩
          have hsat' : insert v sat ⊆ highDegCorners inst := Finset.insert_subset hv_hi hsat
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (idx + 1) (insert v sat) hrest hrest_nd hsat'
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · dsimp only; exact ⟨by simp, by simp; omega, Or.inr (by omega), Or.inl hb_lt⟩
            · have := h1 x hxr
              exact ⟨by simp; omega, by simp; omega,
                by rcases this.2.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)],
                by rcases this.2.2.2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · refine ⟨List.mem_cons_self, fun w hw => ?_⟩
              rw [Finset.mem_singleton.mp hw]; exact ⟨by simp, hv_hi, hv_nsat⟩
            · obtain ⟨hm, hall⟩ := h2 x hxr
              exact ⟨List.mem_cons_of_mem _ hm, fun w hw =>
                let ⟨hw1, hw2, hw3⟩ := hall w hw
                ⟨hw1, hw2, fun hs => hw3 (Finset.mem_insert_of_mem hs)⟩⟩
          · rw [List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => by
              obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
              dsimp only at hxe; have hm := (h2 x hx).1; rw [hxe] at hm
              exact huv_not_rest hm, h3⟩
          · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, h4⟩
            rw [Finset.disjoint_singleton_left]
            intro hv_in; exact ((h2 y hy).2 v hv_in).2.2 (Finset.mem_insert_self _ _)
          · intro w hwhi hw_cond
            by_cases hws : w ∈ sat
            · exact Or.inl hws
            · by_cases hwv : w = v
              · subst hwv; exact Or.inr ⟨_, List.mem_cons_self, by simp⟩
              · have hcond' : w ∈ insert v sat ∨ ∃ q ∈ rest, w = q.1 ∨ w = q.2 := by
                  rcases hw_cond with h | ⟨q, hq, hqw⟩
                  · exact absurd h hws
                  · rcases List.mem_cons.mp hq with rfl | hqr
                    · rcases hqw with rfl | rfl
                      · rcases hu_done with h | h
                        · exact absurd h hws
                        · exact absurd hwhi h
                      · exact absurd rfl hwv
                    · exact Or.inr ⟨q, hqr, hqw⟩
                rcases h5 w hwhi hcond' with hins | ⟨x, hx, hwx⟩
                · simp [hwv, hws] at hins
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hwx⟩
          · intro j hj x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · dsimp only [ends]
              have hne_d : j ≠ k + idx := by omega
              simp only [hne_d, ↓reduceIte, Nat.zero_add]
              have hjb : j = b ↔ v ∈ corners inst.graph (comps[j]'hj).verts :=
                ⟨fun h => h ▸ hv_c, fun h => by
                  have := hidx_eq v j hj h; have := hidx_eq v b hb_lt hv_c
                  exact (Option.some.inj (‹_ = some b›.symm.trans ‹_ = some j›)).symm⟩
              by_cases h2j : j = b
              · rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hjb.mp h2j)),
                  Finset.card_singleton]; simp [h2j]
              · have hvout : v ∉ corners inst.graph (comps[j]'hj).verts :=
                  fun h => h2j (hjb.mpr h)
                have hemp : ({v} : Finset (Fin inst.n)) ∩
                    corners inst.graph (comps[j]'hj).verts = ∅ := by
                  ext w; simp [hvout]
                rw [hemp, Finset.card_empty]; simp [h2j]
            · exact h6 j hj x hxr
          · intro t ht
            rw [List.map_cons, degree_cons]
            have hne2 : k + idx + t ≠ b := by omega
            dsimp only [ends]; simp only [hne2, ↓reduceIte, Nat.add_zero]
            cases t with
            | zero =>
              rw [Nat.add_zero,
                hdeg_zero_idx _ (fun x hx => let hh := h1 x hx; ⟨hh.2.2.1, hh.2.2.2⟩)]
              simp only [↓reduceIte, Nat.add_zero, le_rfl]
            | succ t' =>
              have hne1 : k + idx + (t' + 1) ≠ k + idx := by omega
              simp only [hne1, ↓reduceIte, Nat.zero_add]
              rw [show k + idx + (t' + 1) = k + (idx + 1) + t' by omega]
              exact h7 t' (by simp at ht; omega)
        | none =>
          dsimp only
          have hv_done := hcv_none hcv
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (idx + 1) sat hrest hrest_nd hsat
          refine ⟨?_, ?_, h3, h4, ?_, h6, ?_⟩
          · intro x hx
            have := h1 x hx
            exact ⟨by simp; omega, by simp; omega,
              by rcases this.2.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)],
              by rcases this.2.2.2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]⟩
          · intro x hx
            obtain ⟨hm, hall⟩ := h2 x hx
            exact ⟨List.mem_cons_of_mem _ hm, hall⟩
          · intro w hwhi hw_cond
            by_cases hws : w ∈ sat
            · exact Or.inl hws
            · have hcond' : w ∈ sat ∨ ∃ q ∈ rest, w = q.1 ∨ w = q.2 := by
                rcases hw_cond with h | ⟨q, hq, hqw⟩
                · exact absurd h hws
                · rcases List.mem_cons.mp hq with rfl | hqr
                  · rcases hqw with rfl | rfl
                    · rcases hu_done with h | h
                      · exact absurd h hws
                      · exact absurd hwhi h
                    · rcases hv_done with h | h
                      · exact absurd h hws
                      · exact absurd hwhi h
                  · exact Or.inr ⟨q, hqr, hqw⟩
              exact h5 w hwhi hcond'
          · intro t ht
            cases t with
            | zero =>
              change degree ((buildAuxMultigraphGo inst k (idx + 1) sat rest).map Prod.fst)
                (k + idx) ≤ 1
              rw [hdeg_zero_idx _ (fun x hx => let hh := h1 x hx; ⟨hh.2.2.1, hh.2.2.2⟩)]
              exact Nat.zero_le 1
            | succ t' =>
              rw [show k + idx + (t' + 1) = k + (idx + 1) + t' by omega]
              exact h7 t' (by simp at ht; omega)
  dsimp only
  unfold buildAuxMultigraph
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    hgo pairs 0 ∅ hpairs_spec.1 hpairs_spec.2.1 (Finset.empty_subset _)
  refine ⟨fun x hx => let hh := h1 x hx; ⟨by simpa using hh.1, by simpa using hh.2.1⟩,
    fun x hx => ?_, h3, h4, ?_, fun t ht => by simpa using h7 t ht⟩
  · obtain ⟨hm, hall⟩ := h2 x hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    exact ⟨hpe ▸ (hpairs_spec.1 p hp).2, fun u hu => let hh := hall u hu; ⟨hh.1, hh.2.1⟩⟩
  · intro j hj
    refine ⟨h6 j hj, ?_⟩
    -- Every corner `u ∈ corners (comps[j])` lies in `x.2.2` for a unique `x ∈ H_lab`!
    set S_j := corners inst.graph (comps[j]'hj).verts
    rw [← foldl_union_card_eq_degree S_j j _ h4 (h6 j hj)]
    congr 1
    ext u
    rw [mem_foldl_union_iff]
    simp only [Finset.notMem_empty, false_or, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hu⟩; exact hu
    · intro hu
      have huhi : u ∈ highDegCorners inst :=
        (mem_highDegCorners_iff inst u).mpr ⟨comps[j]'hj, List.getElem_mem hj, hu⟩
      obtain ⟨e, heEC, hue⟩ := hEC_cov u huhi
      obtain ⟨p, hp, hpe⟩ := hpairs_spec.2.2 e heEC
      have hu_p : u = p.1 ∨ u = p.2 := by rw [← hpe] at hue; exact Sym2.mem_iff.mp hue
      rcases h5 u huhi (Or.inr ⟨p, hp, hu_p⟩) with h0 | ⟨x, hx, hux⟩
      · cases h0
      · exact ⟨x, hx, hux, hu⟩



/-! ### Semantic Characterization Lemmas -/

theorem highDegComps_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    highDegComps inst =
      (findChainDecompositionData inst.graph).1.filter fun c =>
        3 ≤ componentDegree inst.graph c.verts :=
  rfl

theorem edgeFinsetToOrderedPairs_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    edgeFinsetToOrderedPairs E =
      (List.finRange n).flatMap fun u =>
        ((List.finRange n).filter fun v => decide (u.1 < v.1 ∧ s(u, v) ∈ E)).map fun v =>
          (u, v) :=
  rfl

theorem highDegCompIdx_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (u : Fin inst.n) :
    highDegCompIdx inst u =
      let comps := highDegComps inst
      (List.range comps.length).find? fun j =>
        match comps[j]? with
        | some c => decide (u ∈ corners inst.graph c.verts)
        | none => false :=
  rfl

theorem buildAuxMultigraphGo_nil (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (k idx : ℕ) (sat : Finset (Fin inst.n)) :
    buildAuxMultigraphGo inst k idx sat [] = [] :=
  rfl

theorem buildAuxMultigraphGo_cons (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (k idx : ℕ) (sat : Finset (Fin inst.n)) (u v : Fin inst.n)
    (rest : List (Fin inst.n × Fin inst.n)) :
    buildAuxMultigraphGo inst k idx sat ((u, v) :: rest) =
      let cu := if u ∈ sat then none else highDegCompIdx inst u
      let cv := if v ∈ sat then none else highDegCompIdx inst v
      match cu, cv with
      | some a, some b =>
        ((a, b), s(u, v), {u, v}) ::
          buildAuxMultigraphGo inst k (idx + 1) (insert u (insert v sat)) rest
      | some a, none =>
        ((a, k + idx), s(u, v), {u}) :: buildAuxMultigraphGo inst k (idx + 1) (insert u sat) rest
      | none, some b =>
        ((k + idx, b), s(u, v), {v}) :: buildAuxMultigraphGo inst k (idx + 1) (insert v sat) rest
      | none, none =>
        buildAuxMultigraphGo inst k (idx + 1) sat rest :=
  rfl

theorem buildAuxMultigraph_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (pairs : List (Fin inst.n × Fin inst.n)) :
    buildAuxMultigraph inst pairs =
      buildAuxMultigraphGo inst (highDegComps inst).length 0 ∅ pairs :=
  rfl

theorem safePadTo4Regular_eq (n₀ : ℕ) (H : List (ℕ × ℕ)) :
    safePadTo4Regular n₀ H =
      let stubs := (List.range n₀).flatMap fun v => List.replicate (4 - degree H v) v
      let m := stubs.length
      let bridges := (List.range m).filterMap fun s =>
        stubs[s]?.map fun v => (v, n₀ + s)
      let dumStubs := (List.range m).flatMap fun s => List.replicate 3 s
      let dumEdges := (pairUp dumStubs).map fun p => (n₀ + p.1, n₀ + p.2)
      (n₀ + m, H ++ bridges ++ dumEdges) :=
  rfl

theorem extractRealEntriesGo_nil {α : Type*} (rem : List (Sym2 ℕ)) :
    extractRealEntriesGo (α := α) rem [] = ([], []) :=
  rfl

theorem extractRealEntriesGo_cons {α : Type*} (rem : List (Sym2 ℕ))
    (entry : (ℕ × ℕ) × α) (rest : List ((ℕ × ℕ) × α)) :
    extractRealEntriesGo rem (entry :: rest) =
      let p := undirected entry.1
      if rem.contains p then
        let (a, b) := extractRealEntriesGo (rem.erase p) rest
        (entry :: a, b)
      else
        let (a, b) := extractRealEntriesGo rem rest
        (a, entry :: b) :=
  rfl

theorem extractRealEntries_eq {α : Type*} (n₀ : ℕ) (P : List (ℕ × ℕ))
    (H_lab : List ((ℕ × ℕ) × α)) :
    extractRealEntries n₀ P H_lab =
      extractRealEntriesGo ((P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected)
        H_lab :=
  rfl

theorem computePartialCover_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    computePartialCover inst =
      match solveNEdgeCover (cornerEdgeCoverInst inst) with
      | none => none
      | some E_C =>
        let pairs := edgeFinsetToOrderedPairs E_C
        let H_lab := buildAuxMultigraph inst pairs
        let k := (highDegComps inst).length
        let n₀ := k + pairs.length
        let H := H_lab.map Prod.fst
        let (N, H_pad) := safePadTo4Regular n₀ H
        let (P₁, _) := decompose4RegularList N H_pad
        let (L₁, L₂) := extractRealEntries n₀ P₁ H_lab
        let F₁ : Finset (Sym2 (Fin inst.n)) := (L₁.map fun x => x.2.1).toFinset
        let F₂ : Finset (Sym2 (Fin inst.n)) := (L₂.map fun x => x.2.1).toFinset
        if coverCost inst F₁ ≤ coverCost inst F₂ then some F₁ else some F₂ :=
  rfl

end Papers.arxiv_2311_17010
