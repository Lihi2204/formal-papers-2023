module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Solving the recoverable robust shortest path problem in DAGs", arXiv:2309.02816,
   https://arxiv.org/abs/2309.02816. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2309_02816.CSPDAG
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Shared CSP reduction helpers for Theorems 1 and 2

This module factors the common graph-building infrastructure shared by the polynomial-time
reductions from `Rec SP` to `CSP` in layered multidigraphs (Section 2.1, Theorem 1) and general
acyclic multidigraphs (Section 2.2, Theorem 2) of `arXiv:2309.02816`:

- `ReducedArc` and `adjListGraph`: turns outgoing lists `outAdj' : V → List (ReducedArc V W)`
  into a genuine `Multidigraph V (AdjListArc outAdj')` with automatic `IsAdjRep` and exact arc
  count `∑ u, (outAdj' u).length`.
- `isTopoOrder_adjListGraph`: any topological order of `G` remains a topological order of
  `adjListGraph outAdj'` whenever every reduced arc strictly follows reachability in `G`.
- `buildMinEdgeTable`: computes `e^{(0)}` costs `min_{e : u → v} (C e + cBar e)` for all endpoint
  pairs `(u, v)` in `|V| + |A|` ticks (`TimeM ℕ`), proved exact via `IsMinCost`.
-/

public section

namespace Papers.arxiv_2309_02816

open Cslib.Algorithms.Lean
open scoped List

/-! ### Adjacency-list reduced CSP multidigraphs -/

/-- An arc in the reduced CSP multidigraph `G'`, carrying endpoints, cost, and transition time. -/
structure ReducedArc (V W : Type*) where
  /-- Source vertex of the reduced arc. -/
  src : V
  /-- Target vertex of the reduced arc. -/
  tgt : V
  /-- Cost of the reduced arc in `G'`. -/
  cost : W
  /-- Transition time of the reduced arc in `G'`. -/
  time : ℕ

section AdjListGraph

variable {V W : Type*}

/-- Canonical indexed arc type for an outgoing adjacency-list map `outAdj'`. -/
abbrev AdjListArc (outAdj' : V → List (ReducedArc V W)) : Type _ :=
  Σ u : V, Fin (outAdj' u).length

/-- Extract the underlying `ReducedArc` from an indexed `AdjListArc`. -/
def adjListArcVal (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') :
    ReducedArc V W :=
  (outAdj' a.1)[a.2]

/-- The multidigraph realized by an outgoing adjacency-list map `outAdj'`. -/
def adjListGraph (outAdj' : V → List (ReducedArc V W)) :
    Multidigraph V (AdjListArc outAdj') where
  src a := a.1
  tgt a := (adjListArcVal outAdj' a).tgt

/-- Arc cost function of `adjListGraph outAdj'`. -/
def adjListCost (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') : W :=
  (adjListArcVal outAdj' a).cost

/-- Arc transition-time function of `adjListGraph outAdj'`. -/
def adjListTime (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') : ℕ :=
  (adjListArcVal outAdj' a).time

/-- Outgoing indexed arc list at vertex `u`. -/
def adjListOutAdj (outAdj' : V → List (ReducedArc V W)) (u : V) :
    List (AdjListArc outAdj') :=
  (List.finRange (outAdj' u).length).map (Sigma.mk u)

theorem adjListArcVal_mem (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') :
    adjListArcVal outAdj' a ∈ outAdj' a.1 := by
  exact List.getElem_mem a.2.isLt

theorem adjListGraph_src (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') :
    (adjListGraph outAdj').src a = a.1 := by
  rfl

theorem adjListGraph_tgt (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') :
    (adjListGraph outAdj').tgt a = (adjListArcVal outAdj' a).tgt := by
  rfl

theorem adjListCost_eq (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') :
    adjListCost outAdj' a = (adjListArcVal outAdj' a).cost := by
  rfl

theorem adjListTime_eq (outAdj' : V → List (ReducedArc V W)) (a : AdjListArc outAdj') :
    adjListTime outAdj' a = (adjListArcVal outAdj' a).time := by
  rfl

/-- `adjListOutAdj` is automatically a faithful `IsAdjRep` of `adjListGraph outAdj'`. -/
theorem isAdjRep_adjListGraph {vs : List V} (hnd : vs.Nodup) (hmem : ∀ v : V, v ∈ vs)
    (outAdj' : V → List (ReducedArc V W)) :
    IsAdjRep (adjListGraph outAdj') vs (adjListOutAdj outAdj') := by
  refine ⟨hnd, hmem, ?_, ?_⟩
  · intro u
    exact (List.nodup_finRange _).map (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · intro u a
    simp only [adjListOutAdj, adjListGraph, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · rintro rfl
      exact ⟨a.2, rfl⟩

/-- Exact cardinality of the reduced arc set: `∑ u, (outAdj' u).length`. -/
theorem card_adjListArc [Fintype V] (outAdj' : V → List (ReducedArc V W)) :
    Fintype.card (AdjListArc outAdj') = ∑ u : V, (outAdj' u).length := by
  rw [Fintype.card_sigma]
  simp

/-- Any topological ordering of `G` is also a topological ordering of `adjListGraph outAdj'`
whenever every reduced arc `a ∈ outAdj' u` goes from `u` to a vertex strictly reachable from `u`
in `G`. -/
theorem isTopoOrder_adjListGraph {E : Type*} {G : Multidigraph V E} {ord : List V}
    (hord : IsTopoOrder G ord) (outAdj' : V → List (ReducedArc V W))
    (hreach : ∀ u, ∀ a ∈ outAdj' u, Relation.TransGen G.toDigraph.Adj u a.tgt) :
    IsTopoOrder (adjListGraph outAdj') ord := by
  classical
  refine ⟨hord.nodup, hord.mem, ?_⟩
  intro e
  have hmem_e : adjListArcVal outAdj' e ∈ outAdj' e.1 := List.getElem_mem e.2.isLt
  have hlt : ord.idxOf e.1 < ord.idxOf (adjListArcVal outAdj' e).tgt :=
    hord.idxOf_lt_of_transGen (hreach e.1 _ hmem_e)
  have hsub : ∀ {l : List V} {x y : V}, x ∈ l → y ∈ l → l.idxOf x < l.idxOf y → [x, y] <+ l := by
    intro l
    induction l with
    | nil => intro _ _ hx; simp at hx
    | cons z rest ih =>
      intro x y hx hy hidx
      by_cases hzx : z = x
      · subst hzx
        have hzy : z ≠ y := by
          intro heq
          subst heq
          exact lt_irrefl _ hidx
        have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hzy)
        exact List.Sublist.cons_cons z (List.singleton_sublist.mpr hy')
      · have hx' : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
        have hzy : z ≠ y := by
          intro heq
          subst heq
          rw [List.idxOf_cons_ne _ hzx, List.idxOf_cons_self] at hidx
          omega
        have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hzy)
        rw [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy] at hidx
        exact List.Sublist.cons z (ih hx' hy' (Nat.lt_of_succ_lt_succ hidx))
  exact hsub (hord.mem _) (hord.mem _) hlt

/-- Existential membership in `adjListGraph outAdj'` from membership in `outAdj' u`. -/
theorem exists_adjListArc_of_mem {outAdj' : V → List (ReducedArc V W)} {u : V}
    {a : ReducedArc V W} (ha : a ∈ outAdj' u) :
    ∃ e : AdjListArc outAdj',
      (adjListGraph outAdj').src e = u ∧
      (adjListGraph outAdj').tgt e = a.tgt ∧
      adjListCost outAdj' e = a.cost ∧
      adjListTime outAdj' e = a.time := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨⟨u, ⟨i, hi⟩⟩, rfl, rfl, rfl, rfl⟩

end AdjListGraph

/-! ### Computing minimum parallel-arc combined costs `e^{(0)}` in `TimeM ℕ` -/

section MinEdgeTable

variable {V E W : Type*} [DecidableEq V] [LinearOrder W] [AddCommMonoid W]

/-- Relax a single arc `e` into the minimum parallel-arc cost table `tbl`, charging 1 tick. -/
def relaxMinEdge (G : Multidigraph V E) (C cBar : E → W) (tbl : V → V → WithTop W) (e : E) :
    TimeM ℕ (V → V → WithTop W) := do
  TimeM.tick 1
  let u := G.src e
  let v := G.tgt e
  let w : WithTop W := (C e + cBar e : W)
  pure fun x y => if x = u ∧ y = v then min (tbl u v) w else tbl x y

/-- Build the `e^{(0)}` minimum parallel-arc cost table
`tbl i j = min_{e : i → j} (C e + cBar e)` in `|V| + |A|` ticks. -/
def buildMinEdgeTable (G : Multidigraph V E) (vs : List V) (outAdj : V → List E)
    (C cBar : E → W) : TimeM ℕ (V → V → WithTop W) :=
  vs.foldlM (fun tbl u => do
    TimeM.tick 1
    (outAdj u).foldlM (relaxMinEdge G C cBar) tbl) (fun _ _ => ⊤)

/-- Exact operation count of `buildMinEdgeTable`: `|V| + |A|` ticks. -/
theorem buildMinEdgeTable_time [Fintype V] [Fintype E] {G : Multidigraph V E} {vs : List V}
    {outAdj : V → List E} (hrep : IsAdjRep G vs outAdj) (C cBar : E → W) :
    (buildMinEdgeTable G vs outAdj C cBar).time = Fintype.card V + Fintype.card E := by
  have hrel : ∀ (tbl : V → V → WithTop W) (e : E), (relaxMinEdge G C cBar tbl e).time = 1 := by
    intro tbl e
    simp [relaxMinEdge, TimeM.time_tick]
  have hinner : ∀ (l : List E) (tbl : V → V → WithTop W),
      (l.foldlM (relaxMinEdge G C cBar) tbl).time = l.length := by
    intro l
    induction l with
    | nil => intro tbl; simp [TimeM.time_pure]
    | cons e rest ih =>
      intro tbl
      simp only [List.foldlM_cons, TimeM.time_bind, hrel, ih, List.length_cons]
      omega
  have houter : ∀ (l : List V) (tbl : V → V → WithTop W),
      (l.foldlM (fun tbl u => do TimeM.tick 1; (outAdj u).foldlM (relaxMinEdge G C cBar) tbl)
        tbl).time = l.length + (l.map fun u => (outAdj u).length).sum := by
    intro l
    induction l with
    | nil => intro tbl; simp [TimeM.time_pure]
    | cons u rest ih =>
      intro tbl
      simp only [List.foldlM_cons, TimeM.time_bind, TimeM.time_tick, hinner, ih,
        List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [buildMinEdgeTable, houter, hrep.length_vs,
    hrep.sum_outAdj_length hrep.vs_nodup hrep.vs_mem]

/-- Exact specification of `buildMinEdgeTable`: for every pair `(i, j)`, `tbl i j` is the exact
`IsMinCost` of `{ C e + cBar e | G.src e = i ∧ G.tgt e = j }`. -/
theorem buildMinEdgeTable_correct {G : Multidigraph V E} {vs : List V} {outAdj : V → List E}
    (hrep : IsAdjRep G vs outAdj) (C cBar : E → W) (i j : V) :
    IsMinCost { w : W | ∃ e : E, G.src e = i ∧ G.tgt e = j ∧ C e + cBar e = w }
      ((buildMinEdgeTable G vs outAdj C cBar).ret i j) := by
  have hrelax_le : ∀ (tbl : V → V → WithTop W) (e : E) (x y : V),
      (relaxMinEdge G C cBar tbl e).ret x y ≤ tbl x y := by
    intro tbl e x y
    unfold relaxMinEdge
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact min_le_left _ _
    · exact le_rfl
  have hrelax_apply : ∀ (tbl : V → V → WithTop W) (e : E),
      (relaxMinEdge G C cBar tbl e).ret (G.src e) (G.tgt e) ≤ ((C e + cBar e : W) : WithTop W) := by
    intro tbl e
    simp [relaxMinEdge]
  have hrelax_att : ∀ (tbl : V → V → WithTop W) (e : E) (x y : V) (w : W),
      (relaxMinEdge G C cBar tbl e).ret x y = (w : WithTop W) →
      tbl x y = (w : WithTop W) ∨ (G.src e = x ∧ G.tgt e = y ∧ C e + cBar e = w) := by
    intro tbl e x y w hw
    unfold relaxMinEdge at hw
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hw
    split_ifs at hw with h
    · obtain ⟨rfl, rfl⟩ := h
      rcases le_total (tbl (G.src e) (G.tgt e)) ((C e + cBar e : W) : WithTop W) with hle | hle
      · rw [min_eq_left hle] at hw
        exact Or.inl hw
      · rw [min_eq_right hle] at hw
        exact Or.inr ⟨rfl, rfl, WithTop.coe_inj.mp hw⟩
    · exact Or.inl hw
  have hinner : ∀ (l : List E) (tbl : V → V → WithTop W),
      (∀ x y, (l.foldlM (relaxMinEdge G C cBar) tbl).ret x y ≤ tbl x y) ∧
      (∀ e ∈ l, (l.foldlM (relaxMinEdge G C cBar) tbl).ret (G.src e) (G.tgt e) ≤
        ((C e + cBar e : W) : WithTop W)) ∧
      (∀ (x y : V) (w : W), (l.foldlM (relaxMinEdge G C cBar) tbl).ret x y = (w : WithTop W) →
        tbl x y = (w : WithTop W) ∨ ∃ e ∈ l, G.src e = x ∧ G.tgt e = y ∧ C e + cBar e = w) := by
    intro l
    induction l with
    | nil =>
      intro tbl
      refine ⟨fun _ _ => by simp [TimeM.ret_pure], by simp, fun x y w hw =>
        Or.inl (by simpa [TimeM.ret_pure] using hw)⟩
    | cons e rest ih =>
      intro tbl
      have h2 := ih (relaxMinEdge G C cBar tbl e).ret
      simp only [List.foldlM_cons, TimeM.ret_bind]
      refine ⟨fun x y => (h2.1 x y).trans (hrelax_le tbl e x y), ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact (h2.1 (G.src a) (G.tgt a)).trans (hrelax_apply tbl a)
        · exact h2.2.1 a hrest
      · intro x y w hw
        rcases h2.2.2 x y w hw with h1 | ⟨a, ha, hsrc, htgt, hcost⟩
        · rcases hrelax_att tbl e x y w h1 with h0 | ⟨hsrc, htgt, hcost⟩
          · exact Or.inl h0
          · exact Or.inr ⟨e, List.mem_cons_self, hsrc, htgt, hcost⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem e ha, hsrc, htgt, hcost⟩
  have houter : ∀ (l : List V) (tbl : V → V → WithTop W),
      (∀ x y, (l.foldlM (fun tbl u => do
          TimeM.tick 1; (outAdj u).foldlM (relaxMinEdge G C cBar) tbl) tbl).ret x y ≤ tbl x y) ∧
      (∀ u ∈ l, ∀ e ∈ outAdj u, (l.foldlM (fun tbl u => do
          TimeM.tick 1; (outAdj u).foldlM (relaxMinEdge G C cBar) tbl) tbl).ret
          (G.src e) (G.tgt e) ≤ ((C e + cBar e : W) : WithTop W)) ∧
      (∀ (x y : V) (w : W), (l.foldlM (fun tbl u => do
          TimeM.tick 1; (outAdj u).foldlM (relaxMinEdge G C cBar) tbl) tbl).ret x y =
          (w : WithTop W) →
        tbl x y = (w : WithTop W) ∨ ∃ e : E, G.src e = x ∧ G.tgt e = y ∧ C e + cBar e = w) := by
    intro l
    induction l with
    | nil =>
      intro tbl
      refine ⟨fun _ _ => by simp [TimeM.ret_pure], by simp, fun x y w hw =>
        Or.inl (by simpa [TimeM.ret_pure] using hw)⟩
    | cons u rest ih =>
      intro tbl
      have h1 := hinner (outAdj u) tbl
      have h2 := ih ((outAdj u).foldlM (relaxMinEdge G C cBar) tbl).ret
      simp only [List.foldlM_cons, TimeM.ret_bind]
      refine ⟨fun x y => (h2.1 x y).trans (h1.1 x y), ?_, ?_⟩
      · intro v hv e he
        rcases List.mem_cons.mp hv with rfl | hrest
        · exact (h2.1 (G.src e) (G.tgt e)).trans (h1.2.1 e he)
        · exact h2.2.1 v hrest e he
      · intro x y w hw
        rcases h2.2.2 x y w hw with hmid | hex
        · rcases h1.2.2 x y w hmid with h0 | ⟨e, _, hsrc, htgt, hcost⟩
          · exact Or.inl h0
          · exact Or.inr ⟨e, hsrc, htgt, hcost⟩
        · exact Or.inr hex
  have hall := houter vs (fun _ _ => ⊤)
  rw [isMinCost_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, rfl, rfl, rfl⟩
    exact hall.2.1 (G.src e) (hrep.vs_mem _) e ((hrep.mem_outAdj_iff _ _).mpr rfl)
  · intro w hw
    rcases hall.2.2 i j w hw with htop | hex
    · exact absurd htop (by simp)
    · exact hex

end MinEdgeTable

end Papers.arxiv_2309_02816
