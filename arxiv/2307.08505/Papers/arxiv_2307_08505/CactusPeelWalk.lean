module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2307_08505.CactusDPCycle

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Cactus Ear-Peeling Walk & Cycle-Tracing Invariants (`arXiv:2307.08505`)

Defines the executable `List`-based cactus ear-peeling DP (`cactusRDomList`) and burning
approximation (`cactusBurnApproxList`), and proves the degree-2 chain tracing invariants
(`walkDeg2Aux_spec`, `traceLeafCycleFrom_sound`) and peeling state invariant (`PeelInv`).
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph


section ExecutableCactusApprox

/-- Safe entry lookup in a row-major Boolean adjacency table. -/
@[expose] def adjGet (adj : List (List Bool)) (u v : ℕ) : Bool :=
  (adj.getD u []).getD v false

/-- Active neighbors of vertex `u` in `adj` restricted to vertices marked `true` in `active`. -/
@[expose] def activeNeighbors (adj : List (List Bool)) (active : List Bool) (u : ℕ) : List ℕ :=
  (List.range adj.length).filter fun v ↦ u != v && active.getD v false && adjGet adj u v

/-- Find the first active vertex `u` of active degree `1`, returning `(u, uniqueNeighbor)`. -/
@[expose] def findLeafVertex (adj : List (List Bool)) (active : List Bool) : Option (ℕ × ℕ) :=
  (List.range adj.length).findSome? fun u ↦
    if active.getD u false then
      let ns := activeNeighbors adj active u
      if ns.length == 1 then some (u, ns.getD 0 0) else none
    else none

/-- Walk along active degree-2 vertices starting from `start` through `cur` (coming from `prev`),
accumulating visited degree-2 vertices in reverse order until returning to `start` or hitting a
vertex whose active degree is not `2`. -/
@[expose] def walkDeg2Aux (adj : List (List Bool)) (active : List Bool) (start : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, _, cur, acc => (cur, acc)
  | fuel + 1, prev, cur, acc =>
    if cur == start then (start, acc)
    else
      let ns := activeNeighbors adj active cur
      if ns.length == 2 then
        let next := if ns.getD 0 0 == prev then ns.getD 1 0 else ns.getD 0 0
        walkDeg2Aux adj active start fuel cur next (cur :: acc)
      else (cur, acc)

/-- Attempt to trace a leaf cycle (or single whole cycle) through an active degree-2 vertex `u`.
Returns `some (p, vs)` where `p` is the attachment vertex and `vs` (`vs.length ≥ 2`) lists the
remaining vertices of the cycle in order around the cycle from `p` back to `p`. -/
@[expose] def traceLeafCycleFrom (adj : List (List Bool)) (active : List Bool) (u : ℕ) :
    Option (ℕ × List ℕ) :=
  if active.getD u false then
    let ns := activeNeighbors adj active u
    if ns.length == 2 then
      let n₁ := ns.getD 0 0
      let n₂ := ns.getD 1 0
      let r₁ := walkDeg2Aux adj active u adj.length u n₁ []
      if r₁.1 == u then
        if 2 ≤ r₁.2.length then some (u, r₁.2.reverse) else none
      else
        let r₂ := walkDeg2Aux adj active u adj.length u n₂ []
        if r₁.1 == r₂.1 then
          let vs := r₁.2 ++ u :: r₂.2.reverse
          if 2 ≤ vs.length then some (r₁.1, vs) else none
        else none
    else none
  else none

/-- Find a peelable leaf cycle `(p, vs)` in the active induced subgraph. -/
@[expose] def findLeafCycle (adj : List (List Bool)) (active : List Bool) : Option (ℕ × List ℕ) :=
  (List.range adj.length).findSome? (traceLeafCycleFrom adj active)

/-- Mark every vertex index in `vs` inactive (`false`) in `active`. -/
@[expose] def deactivateList (active : List Bool) (vs : List ℕ) : List Bool :=
  vs.foldl (fun a v ↦ a.set v false) active

/-- One ear-peeling DP step: peel either an active leaf vertex or an active leaf cycle into its
attachment vertex, updating `active` and `tables`. -/
@[expose] def cactusPeelStep (adj : List (List Bool)) (r : ℕ)
    (st : List Bool × List DPTable) : List Bool × List DPTable :=
  let active := st.1
  let tables := st.2
  let n := adj.length
  if active.count true ≤ 1 then st
  else
    match findLeafVertex adj active with
    | some (u, p) =>
      let tU := tables.getD u (initVertexTable r u)
      let tP := tables.getD p (initVertexTable r p)
      let tP' := combinePointTable n r tP (shiftEdgeTable n r tU)
      (active.set u false, tables.set p tP')
    | none =>
      match findLeafCycle adj active with
      | some (p, vs) =>
        let tC := peelCycleTable n r vs tables
        let tP := tables.getD p (initVertexTable r p)
        let tP' := combinePointTable n r tP tC
        (deactivateList active vs, tables.set p tP')
      | none => st

/-- Exact minimum `r`-dominating set solver on a connected cactus adjacency matrix `adj`,
returning `(cost, centers)`. -/
@[expose] def cactusRDomList (adj : List (List Bool)) (r : ℕ) : DPEntry :=
  let n := adj.length
  let initActive := List.replicate n true
  let initTables := (List.range n).map fun i ↦ initVertexTable r i
  let finalSt := (List.range n).foldl (fun st _ ↦ cactusPeelStep adj r st) (initActive, initTables)
  match (List.range n).find? fun u ↦ finalSt.1.getD u false with
  | some root => getEntry n (finalSt.2.getD root (initVertexTable r root)).1 0
  | none => infEntry n

/-- Executable polynomial-time `2`-approximation (hence `≤ 2.75`-approximation) for graph burning
on finite connected cactus graphs (`arXiv:2307.08505`, Theorem 1). -/
@[expose] def cactusBurnApproxList (adj : List (List Bool)) : List ℕ :=
  let n := adj.length
  match (List.range n).findSome? fun k ↦
    let b := k + 1
    let res := cactusRDomList adj (b - 1)
    if res.1 ≤ b then some (res.2 ++ List.replicate (b - 1) 0) else none with
  | some seq => seq
  | none => List.range n

lemma adjGet_eq (adj : List (List Bool)) (u v : ℕ) :
    adjGet adj u v = (adj.getD u []).getD v false := rfl

lemma activeNeighbors_eq (adj : List (List Bool)) (active : List Bool) (u : ℕ) :
    activeNeighbors adj active u =
      (List.range adj.length).filter fun v ↦ u != v && active.getD v false && adjGet adj u v := rfl

lemma findLeafVertex_eq (adj : List (List Bool)) (active : List Bool) :
    findLeafVertex adj active =
      (List.range adj.length).findSome? fun u ↦
        if active.getD u false then
          let ns := activeNeighbors adj active u
          if ns.length == 1 then some (u, ns.getD 0 0) else none
        else none := rfl

lemma walkDeg2Aux_zero (adj : List (List Bool)) (active : List Bool) (start prev cur : ℕ)
    (acc : List ℕ) :
    walkDeg2Aux adj active start 0 prev cur acc = (cur, acc) := rfl

lemma walkDeg2Aux_succ (adj : List (List Bool)) (active : List Bool) (start fuel prev cur : ℕ)
    (acc : List ℕ) :
    walkDeg2Aux adj active start (fuel + 1) prev cur acc =
      if cur == start then (start, acc)
      else
        let ns := activeNeighbors adj active cur
        if ns.length == 2 then
          let next := if ns.getD 0 0 == prev then ns.getD 1 0 else ns.getD 0 0
          walkDeg2Aux adj active start fuel cur next (cur :: acc)
        else (cur, acc) := rfl

lemma traceLeafCycleFrom_eq (adj : List (List Bool)) (active : List Bool) (u : ℕ) :
    traceLeafCycleFrom adj active u =
      if active.getD u false then
        let ns := activeNeighbors adj active u
        if ns.length == 2 then
          let n₁ := ns.getD 0 0
          let n₂ := ns.getD 1 0
          let r₁ := walkDeg2Aux adj active u adj.length u n₁ []
          if r₁.1 == u then
            if 2 ≤ r₁.2.length then some (u, r₁.2.reverse) else none
          else
            let r₂ := walkDeg2Aux adj active u adj.length u n₂ []
            if r₁.1 == r₂.1 then
              let vs := r₁.2 ++ u :: r₂.2.reverse
              if 2 ≤ vs.length then some (r₁.1, vs) else none
            else none
        else none
      else none := rfl

lemma findLeafCycle_eq (adj : List (List Bool)) (active : List Bool) :
    findLeafCycle adj active =
      (List.range adj.length).findSome? (traceLeafCycleFrom adj active) := rfl

lemma deactivateList_eq (active : List Bool) (vs : List ℕ) :
    deactivateList active vs = vs.foldl (fun a v ↦ a.set v false) active := rfl

lemma cactusPeelStep_eq (adj : List (List Bool)) (r : ℕ) (st : List Bool × List DPTable) :
    cactusPeelStep adj r st =
      let active := st.1
      let tables := st.2
      let n := adj.length
      if active.count true ≤ 1 then st
      else
        match findLeafVertex adj active with
        | some (u, p) =>
          let tU := tables.getD u (initVertexTable r u)
          let tP := tables.getD p (initVertexTable r p)
          let tP' := combinePointTable n r tP (shiftEdgeTable n r tU)
          (active.set u false, tables.set p tP')
        | none =>
          match findLeafCycle adj active with
          | some (p, vs) =>
            let tC := peelCycleTable n r vs tables
            let tP := tables.getD p (initVertexTable r p)
            let tP' := combinePointTable n r tP tC
            (deactivateList active vs, tables.set p tP')
          | none => st := rfl

lemma cactusRDomList_eq (adj : List (List Bool)) (r : ℕ) :
    cactusRDomList adj r =
      let n := adj.length
      let initActive := List.replicate n true
      let initTables := (List.range n).map fun i ↦ initVertexTable r i
      let finalSt := (List.range n).foldl (fun st _ ↦ cactusPeelStep adj r st)
        (initActive, initTables)
      match (List.range n).find? fun u ↦ finalSt.1.getD u false with
      | some root => getEntry n (finalSt.2.getD root (initVertexTable r root)).1 0
      | none => infEntry n := rfl

lemma cactusBurnApproxList_eq (adj : List (List Bool)) :
    cactusBurnApproxList adj =
      let n := adj.length
      match (List.range n).findSome? fun k ↦
        let b := k + 1
        let res := cactusRDomList adj (b - 1)
        if res.1 ≤ b then some (res.2 ++ List.replicate (b - 1) 0) else none with
      | some seq => seq
      | none => List.range n := rfl

end ExecutableCactusApprox

/-! ### Correctness of the ear-peeling invariant and exactness of `cactusRDomList` -/

section CactusDPProof

variable {n : ℕ}

/-- Adjacency matrix `adj` faithfully represents `G : SimpleGraph (Fin n)`. -/
@[expose]
def MatchesAdjMatrix (adj : List (List Bool)) (G : SimpleGraph (Fin n)) : Prop :=
  adj.length = n ∧ ∀ u v : Fin n, adjGet adj u.val v.val = true ↔ G.Adj u v

/-- Finset of active vertices in `Fin n` indicated by `active : List Bool`. -/
def activeSet (n : ℕ) (active : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ active.getD v.val false = true

lemma mem_activeSet {active : List Bool} {v : Fin n} :
    v ∈ activeSet n active ↔ active.getD v.val false = true := by
  simp [activeSet]

lemma activeSet_card_eq_count {active : List Bool} (hlen : active.length = n) :
    (activeSet n active).card = active.count true := by
  have h1 : active.count true = ((List.finRange n).filter fun v : Fin n ↦
      active.getD v.val false = true).length := by
    rw [List.count_eq_length_filter]
    have hact : active = (List.finRange n).map fun v : Fin n ↦ active.getD v.val false := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange]
        simp [List.getD_eq_getElem?_getD, hi1]
    conv_lhs => rw [hact]
    rw [List.filter_map, List.length_map]
    congr 1
  rw [h1]
  have hnod : ((List.finRange n).filter fun v : Fin n ↦ active.getD v.val false = true).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1
  ext v
  simp [mem_activeSet]

lemma activeSet_replicate_true : activeSet n (List.replicate n true) = Finset.univ := by
  ext v
  simp [mem_activeSet, List.getD_eq_getElem?_getD, v.isLt]

lemma activeSet_set_false {active : List Bool} (hlen : active.length = n) (u : Fin n) :
    activeSet n (active.set u.val false) = (activeSet n active).erase u := by
  ext v
  simp only [mem_activeSet, Finset.mem_erase, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hvu : v = u
  · subst hvu
    have hlt : v.val < active.length := hlen.symm ▸ v.isLt
    simp [hlt]
  · have hne : u.val ≠ v.val := fun h ↦ hvu (Fin.ext h.symm)
    simp [hne, hvu]

lemma length_deactivateList (active : List Bool) (vs : List ℕ) :
    (deactivateList active vs).length = active.length := by
  unfold deactivateList
  induction vs generalizing active with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, ih]

private lemma getD_deactivateList {active : List Bool} {vs : List ℕ} {i : ℕ}
    (hi : i < active.length) :
    (deactivateList active vs).getD i false = if i ∈ vs then false else active.getD i false := by
  unfold deactivateList
  induction vs generalizing active with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (by simp [hi])]
    by_cases hix : i = x
    · subst hix
      simp only [true_or, ↓reduceIte]
      split_ifs
      · rfl
      · simp [List.getD_eq_getElem?_getD, hi]
    · simp only [hix, false_or]
      split_ifs
      · rfl
      · simp [List.getD_eq_getElem?_getD, Ne.symm hix]

lemma activeSet_deactivateList {active : List Bool} (hlen : active.length = n)
    {vs : List ℕ} :
    activeSet n (deactivateList active vs) =
      (activeSet n active).filter fun v ↦ v.val ∉ vs := by
  ext v
  simp only [mem_activeSet, Finset.mem_filter]
  rw [getD_deactivateList (hlen.symm ▸ v.isLt)]
  split_ifs with hv <;> simp [hv]

lemma mem_activeNeighbors_iff {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hadj : MatchesAdjMatrix adj G) {active : List Bool} {u : Fin n} {v : ℕ} :
    v ∈ activeNeighbors adj active u.val ↔
      ∃ hv : v < n, (⟨v, hv⟩ : Fin n) ∈ activeSet n active ∧ G.Adj u ⟨v, hv⟩ := by
  simp only [activeNeighbors, List.mem_filter, List.mem_range, hadj.1, Bool.and_eq_true,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hv, ⟨hne, hact⟩, hget⟩
    refine ⟨hv, mem_activeSet.mpr hact, (hadj.2 u ⟨v, hv⟩).mp hget⟩
  · rintro ⟨hv, hact, hg⟩
    refine ⟨hv, ⟨fun h ↦ hg.ne (Fin.ext h), mem_activeSet.mp hact⟩, (hadj.2 u ⟨v, hv⟩).mpr hg⟩

lemma nodup_activeNeighbors (adj : List (List Bool)) (active : List Bool) (u : ℕ) :
    (activeNeighbors adj active u).Nodup :=
  (List.nodup_range).filter _

lemma activeNeighbors_length_eq_card {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hadj : MatchesAdjMatrix adj G) {active : List Bool} (u : Fin n) :
    (activeNeighbors adj active u.val).length =
      ((activeSet n active).filter fun v : Fin n ↦ G.Adj u v).card := by
  have hnod := nodup_activeNeighbors adj active u.val
  rw [← List.toFinset_card_of_nodup hnod]
  refine Finset.card_bij (fun x hx ↦
    ⟨x, ((mem_activeNeighbors_iff hadj).mp (List.mem_toFinset.mp hx)).1⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxlt, hact, hg⟩ := (mem_activeNeighbors_iff hadj).mp (List.mem_toFinset.mp hx)
    exact Finset.mem_filter.mpr ⟨hact, hg⟩
  · intro a _ b _ heq
    exact congrArg Fin.val heq
  · intro v hv
    obtain ⟨hact, hg⟩ := Finset.mem_filter.mp hv
    exact ⟨v.val, List.mem_toFinset.mpr ((mem_activeNeighbors_iff hadj).mpr ⟨v.isLt, hact, hg⟩),
      Fin.ext rfl⟩

/-- Core peeling invariant maintained across every step of `cactusRDomList`. -/
structure PeelInv (G : SimpleGraph (Fin n)) (r : ℕ) (active : List Bool)
    (tables : List DPTable) : Prop where
  active_len : active.length = n
  tables_len : tables.length = n
  active_nonempty : (activeSet n active).Nonempty
  induce_conn : (G.induce (activeSet n active : Set (Fin n))).Connected
  exists_regions : ∃ R : Fin n → Finset (Fin n),
    (∀ v ∈ activeSet n active, v ∈ R v) ∧
    (∀ u ∈ activeSet n active, ∀ v ∈ activeSet n active, u ≠ v → Disjoint (R u) (R v)) ∧
    (∀ w : Fin n, ∃ v ∈ activeSet n active, w ∈ R v) ∧
    (∀ v ∈ activeSet n active, ∀ x ∈ R v, ∀ y : Fin n, y ∉ R v → Separates G v x y) ∧
    (∀ v ∈ activeSet n active,
      TableExact G r v (R v) (tables.getD v.val (initVertexTable r v.val)))

/-- Key 3-line edge-crossing lemma: under the separation invariant, any edge between two distinct
active regions `R u` and `R v` MUST connect their portals `u` and `v`. -/
lemma edge_between_regions {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {R : Fin n → Finset (Fin n)}
    (hvR : ∀ v ∈ A, v ∈ R v)
    (hdisj : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (R u) (R v))
    (hsep : ∀ v ∈ A, ∀ x ∈ R v, ∀ y : Fin n, y ∉ R v → Separates G v x y)
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    {x y : Fin n} (hx : x ∈ R u) (hy : y ∈ R v) (hadj : G.Adj x y) :
    x = u ∧ y = v := by
  have hy_not : y ∉ R u := Finset.disjoint_right.mp (hdisj u hu v hv huv) hy
  have hx_not : x ∉ R v := Finset.disjoint_left.mp (hdisj u hu v hv huv) hx
  have h1 := (hsep u hu x hx y hy_not).mem_support (Walk.cons hadj Walk.nil)
  have h2 := (hsep v hv y hy x hx_not).mem_support (Walk.cons hadj.symm Walk.nil)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h1 h2
  refine ⟨(h1.resolve_right (fun h ↦ hy_not (h ▸ hvR u hu))).symm,
    (h2.resolve_right (fun h ↦ hx_not (h ▸ hvR v hv))).symm⟩

/-- General 1-Lipschitz walk lemma: if `|f a - f b| ≤ 1` along every edge of a walk `w`, then
`|f u - f v| ≤ w.length`. -/
lemma abs_diff_le_walk_length {G : SimpleGraph (Fin n)} (f : Fin n → ℕ)
    {P : Fin n → Prop}
    (hlip : ∀ a b : Fin n, P a → P b → G.Adj a b → f a ≤ f b + 1 ∧ f b ≤ f a + 1)
    {u v : Fin n} (w : G.Walk u v) (hw : ∀ z ∈ w.support, P z) :
    f u ≤ f v + w.length ∧ f v ≤ f u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab rest ih =>
    have hPa : P a := hw a List.mem_cons_self
    have hPb : P b := hw b (List.mem_cons_of_mem a rest.start_mem_support)
    have hstep := hlip a b hPa hPb hab
    have hrest := ih fun z hz ↦ hw z (List.mem_cons_of_mem a hz)
    simp only [Walk.length_cons]
    omega

/-- Initial state satisfies `PeelInv` whenever `G` is connected and `1 ≤ n`. -/
lemma peelInv_init {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 ≤ n) (r : ℕ) :
    PeelInv G r (List.replicate n true) ((List.range n).map fun i ↦ initVertexTable r i) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · rw [activeSet_replicate_true]
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  · have hA : (activeSet n (List.replicate n true) : Set (Fin n)) = Set.univ := by
      simp [activeSet_replicate_true]
    rw [hA]
    have : Nonempty (Set.univ : Set (Fin n)) := ⟨⟨⟨0, hn⟩, trivial⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected x.1 y.1
    exact ⟨w.induce (Set.univ) (fun _ _ ↦ trivial)⟩
  · refine ⟨fun v ↦ {v}, fun _ _ ↦ Finset.mem_singleton_self _,
      fun u _ v _ huv ↦ Finset.disjoint_singleton.mpr huv,
      fun w ↦ ⟨w, by rw [activeSet_replicate_true]; exact Finset.mem_univ w,
        Finset.mem_singleton_self w⟩,
      fun v _ x hx _ _ ↦ by
        rw [Finset.mem_singleton.mp hx]; exact separates_self_left G v _,
      fun v _ ↦ ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt,
      Option.map_some, Option.getD_some]
    exact tableExact_init G r v

/-- Structural characterization of `walkDeg2Aux` on `Fin n` (`MatchesAdjMatrix`).
Every vertex in `acc` is active, has active degree `2`, is `≠ start`, and forms a simple path of
active edges from `start` through `acc.reverse` to `cur`. -/
structure WalkDeg2Inv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (active : List Bool)
    (start prev cur : Fin n) (acc : List (Fin n)) : Prop where
  start_act : start ∈ activeSet n active
  prev_act : prev ∈ activeSet n active
  cur_act : cur ∈ activeSet n active
  adj_prev_cur : G.Adj prev cur
  acc_act : ∀ x ∈ acc, x ∈ activeSet n active
  acc_deg2 : ∀ x ∈ acc, ((activeSet n active).filter fun y ↦ G.Adj x y).card = 2
  acc_ne_start : ∀ x ∈ acc, x ≠ start
  acc_nodup : acc.Nodup
  head_prev : acc = [] ∧ prev = start ∨ ∃ tl, acc = prev :: tl
  adj_chain : ∀ i (hi : i + 1 < acc.length), G.Adj acc[i + 1] acc[i]
  tail_start : ∀ (h : acc ≠ []), G.Adj start (acc.getLast h)
  prev_ne_after : ∀ x tl, acc = prev :: x :: tl → cur ≠ x
  cur_not_mem : cur ∉ acc

/-- Key step lemma: in a simple degree-2 walk, `next` cannot revisit any vertex already in
`cur :: acc`, and `cur` is distinct from `acc`. -/
lemma walkDeg2_next_spec {adj : List (List Bool)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hadj : MatchesAdjMatrix adj G) {active : List Bool} {start prev cur : Fin n}
    {acc : List (Fin n)} (hinv : WalkDeg2Inv G active start prev cur acc)
    (hcur_ne : cur ≠ start)
    (hdeg : (activeNeighbors adj active cur.val).length = 2) :
    let ns := activeNeighbors adj active cur.val
    let nextN := if ns.getD 0 0 == prev.val then ns.getD 1 0 else ns.getD 0 0
    ∃ hlt : nextN < n,
      let nxt : Fin n := ⟨nextN, hlt⟩
      nxt ≠ prev ∧ G.Adj cur nxt ∧ nxt ∈ activeSet n active ∧
      WalkDeg2Inv G active start cur nxt (cur :: acc) := by
  intro ns nextN
  have hnod : ns.Nodup := nodup_activeNeighbors adj active cur.val
  obtain ⟨a, b, hns⟩ : ∃ a b, ns = [a, b] := by
    match h : ns with
    | [a, b] => exact ⟨a, b, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ =>
      have hlen : ns.length = 2 := hdeg
      rw [h] at hlen; simp at hlen
  have hab : a ≠ b := by
    rw [hns, List.nodup_cons] at hnod
    intro h; subst h; exact hnod.1 List.mem_cons_self
  have ha_mem : a ∈ ns := by rw [hns]; exact List.mem_cons_self
  have hb_mem : b ∈ ns := by rw [hns]; exact List.mem_cons_of_mem a List.mem_cons_self
  have hprev_mem : prev.val ∈ ns :=
    (mem_activeNeighbors_iff hadj).mpr ⟨prev.isLt, hinv.prev_act, hinv.adj_prev_cur.symm⟩
  rw [hns, List.mem_cons, List.mem_singleton] at hprev_mem
  have hnextN_eq : nextN = if a = prev.val then b else a := by
    simp [nextN, hns]
  have hnext_mem : nextN ∈ ns := by
    rw [hnextN_eq]; split_ifs <;> assumption
  have hnext_ne_prev : nextN ≠ prev.val := by
    rw [hnextN_eq]
    split_ifs with h
    · exact fun heq ↦ hab (h.trans heq.symm)
    · exact h
  obtain ⟨hlt, hnxt_act, hadj_cn⟩ := (mem_activeNeighbors_iff hadj).mp hnext_mem
  let nxt : Fin n := ⟨nextN, hlt⟩
  have hnxt_ne_prev : nxt ≠ prev := fun h ↦ hnext_ne_prev (congrArg Fin.val h)
  have hcur_deg2 : ((activeSet n active).filter fun y ↦ G.Adj cur y).card = 2 := by
    rw [← activeNeighbors_length_eq_card hadj cur]; exact hdeg
  -- Prove `nxt ∉ cur :: acc`:
  have hnxt_not_cur : nxt ≠ cur := hadj_cn.ne.symm
  have hnxt_not_acc : nxt ∉ acc := by
    intro hmem
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    -- Every vertex `acc[k]` has active degree 2, and its two active neighbors are already known!
    have hdeg_k := hinv.acc_deg2 acc[k] (List.getElem_mem hk_lt)
    -- Let `nbrL` and `nbrR` be the two distinct active neighbors of `acc[k]` along the chain!
    have hpair : ∃ x y : Fin n, x ≠ y ∧ x ∈ activeSet n active ∧ y ∈ activeSet n active ∧
        G.Adj acc[k] x ∧ G.Adj acc[k] y ∧ x ≠ cur ∧ y ≠ cur := by
      -- Neighbor toward `cur` (index `k - 1`, or `cur` if `k = 0` — wait, `k = 0` means `nxt =
      -- prev`,
      -- impossible since `nxt ≠ prev`!).
      cases k with
      | zero =>
        rcases hinv.head_prev with ⟨hnil, _⟩ | ⟨tl, hcons⟩
        · simp [hnil] at hk_lt
        · simp only [hcons, List.getElem_cons_zero] at hk_eq
          exact absurd hk_eq.symm hnxt_ne_prev
      | succ k' =>
        have hprev_k : G.Adj acc[k' + 1] acc[k'] := hinv.adj_chain k' hk_lt
        have hx_act : acc[k'] ∈ activeSet n active :=
          hinv.acc_act _ (List.getElem_mem (by omega))
        have hx_ne_cur : acc[k'] ≠ cur := fun h ↦ hinv.cur_not_mem (h ▸ List.getElem_mem (by omega))
        by_cases hlast : k' + 2 < acc.length
        · have hy_adj : G.Adj acc[k' + 1] acc[k' + 2] := (hinv.adj_chain (k' + 1) hlast).symm
          have hy_act : acc[k' + 2] ∈ activeSet n active :=
            hinv.acc_act _ (List.getElem_mem hlast)
          have hy_ne_cur : acc[k' + 2] ≠ cur := fun h ↦
            hinv.cur_not_mem (h ▸ List.getElem_mem hlast)
          have hxy : acc[k'] ≠ acc[k' + 2] := fun h ↦ by
            have hinj := List.nodup_iff_injective_getElem.mp hinv.acc_nodup
            have := congrArg Fin.val (hinj (a₁ := ⟨k', by omega⟩) (a₂ := ⟨k' + 2, hlast⟩) h)
            dsimp at this; omega
          exact ⟨acc[k'], acc[k' + 2], hxy, hx_act, hy_act, hprev_k, hy_adj, hx_ne_cur, hy_ne_cur⟩
        · have hne : acc ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hgl : acc[k' + 1] = acc.getLast hne := by
            rw [List.getLast_eq_getElem]
            congr 1; omega
          have hy_adj : G.Adj acc[k' + 1] start := hgl ▸ (hinv.tail_start hne).symm
          have hxy : acc[k'] ≠ start := hinv.acc_ne_start _ (List.getElem_mem (by omega))
          exact ⟨acc[k'], start, hxy, hx_act, hinv.start_act, hprev_k, hy_adj,
            hx_ne_cur, hcur_ne.symm⟩
    obtain ⟨x, y, hxy, hx_act, hy_act, hadjx, hadjy, hx_nc, hy_nc⟩ := hpair
    have hsub : ({x, y, cur} : Finset (Fin n)) ⊆
        (activeSet n active).filter fun z ↦ G.Adj acc[k] z := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨hx_act, hadjx⟩
      · exact ⟨hy_act, hadjy⟩
      · exact ⟨hinv.cur_act, hk_eq ▸ hadj_cn.symm⟩
    have hcard3 : ({x, y, cur} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy_nc]
      · simp [hxy, hx_nc]
    have hle := Finset.card_le_card hsub
    omega
  refine ⟨hlt, hnxt_ne_prev, hadj_cn, hnxt_act, ?_⟩
  refine ⟨hinv.start_act, hinv.cur_act, hnxt_act, hadj_cn, ?_, ?_, ?_, ?_,
    Or.inr ⟨acc, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxa
    · exact hinv.cur_act
    · exact hinv.acc_act x hxa
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxa
    · exact hcur_deg2
    · exact hinv.acc_deg2 x hxa
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxa
    · exact hcur_ne
    · exact hinv.acc_ne_start x hxa
  · exact List.nodup_cons.mpr ⟨hinv.cur_not_mem, hinv.acc_nodup⟩
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rcases hinv.head_prev with ⟨hnil, _⟩ | ⟨tl, hcons⟩
      · simp [hnil] at hi
      · simp only [hcons, List.getElem_cons_zero]
        exact hinv.adj_prev_cur
    | succ i' =>
      simp only [List.getElem_cons_succ]
      exact hinv.adj_chain i' (by simpa using hi)
  · intro _
    by_cases hacc : acc = []
    · subst hacc
      rcases hinv.head_prev with ⟨_, rfl⟩ | ⟨tl, hcons⟩
      · simpa using hinv.adj_prev_cur
      · cases hcons
    · rw [List.getLast_cons hacc]
      exact hinv.tail_start hacc
  · intro x tl hcons
    injection hcons with _ htail
    rcases hinv.head_prev with ⟨hnil, _⟩ | ⟨tl', hcons'⟩
    · simp [hnil] at htail
    · rw [hcons'] at htail
      injection htail with hxp _
      exact hxp ▸ hnxt_ne_prev
  · dsimp only [nxt] at hnxt_not_cur hnxt_not_acc
    simp [hnxt_not_cur, hnxt_not_acc]

/-- Termination and full invariant output of `walkDeg2Aux` with sufficient fuel (`acc.length +
fuel ≥ n`). -/
lemma walkDeg2Aux_spec {adj : List (List Bool)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hadj : MatchesAdjMatrix adj G) {active : List Bool} {start : Fin n} :
    ∀ (fuel : ℕ) (prev cur : Fin n) (acc : List (Fin n)),
      WalkDeg2Inv G active start prev cur acc →
      n ≤ acc.length + fuel →
      ∃ (endV : Fin n) (out : List (Fin n)),
        walkDeg2Aux adj active start.val fuel prev.val cur.val (acc.map Fin.val) =
          (endV.val, out.map Fin.val) ∧
        endV ∈ activeSet n active ∧
        (endV = start ∨ ((activeSet n active).filter fun y ↦ G.Adj endV y).card ≠ 2) ∧
        out.Nodup ∧
        (∀ x ∈ out, x ∈ activeSet n active) ∧
        (∀ x ∈ out, ((activeSet n active).filter fun y ↦ G.Adj x y).card = 2) ∧
        (∀ x ∈ out, x ≠ start) ∧
        (∀ x ∈ out, x ≠ endV) ∧
        (∀ i (hi : i + 1 < out.length), G.Adj out[i + 1] out[i]) ∧
        (∀ h : out ≠ [], G.Adj start (out.getLast h) ∧ G.Adj endV (out.head h)) ∧
        (out = [] → G.Adj start endV) ∧
        (acc.Sublist out) ∧
        (∀ h : acc ≠ [], ∀ h' : out ≠ [], out.getLast h' = acc.getLast h) ∧
        (acc = [] → out ≠ [] → ∀ h : out ≠ [], out.getLast h = cur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev cur acc hinv hfuel
    -- Impossible: `start :: acc` are `acc.length + 1` distinct elements of `Fin n`, so `acc.length
    -- < n`!
    have hnod : (start :: acc).Nodup :=
      List.nodup_cons.mpr ⟨fun h ↦ hinv.acc_ne_start start h rfl, hinv.acc_nodup⟩
    have hcard : (start :: acc).length ≤ n := by
      rw [← List.toFinset_card_of_nodup hnod]
      exact card_finset_le_n _
    simp at hcard
    omega
  | succ fuel ih =>
    intro prev cur acc hinv hfuel
    unfold walkDeg2Aux
    by_cases hcs : cur = start
    · subst hcs
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨cur, acc, rfl, hinv.cur_act, Or.inl rfl, hinv.acc_nodup, hinv.acc_act, hinv.acc_deg2,
        hinv.acc_ne_start, hinv.acc_ne_start, hinv.adj_chain, fun hne ↦ ⟨hinv.tail_start hne, ?_⟩,
        fun hnil ↦ ?_, List.Sublist.refl _, fun _ _ ↦ rfl, fun hnil hne ↦ absurd hnil hne⟩
      · rcases hinv.head_prev with ⟨hnil, _⟩ | ⟨tl, hcons⟩
        · exact absurd hnil hne
        · simp only [hcons, List.head_cons]
          exact hinv.adj_prev_cur.symm
      · rcases hinv.head_prev with ⟨_, rfl⟩ | ⟨tl, hcons⟩
        · exact hinv.adj_prev_cur
        · simp [hnil] at hcons
    · have hcs_val : (cur.val == start.val) = false := beq_false_of_ne fun h ↦ hcs (Fin.ext h)
      simp only [hcs_val, Bool.false_eq_true, ↓reduceIte]
      by_cases hdeg : (activeNeighbors adj active cur.val).length = 2
      · simp only [hdeg, beq_self_eq_true, ↓reduceIte]
        obtain ⟨hlt, hnxt_ne_prev, hadj_cn, hnxt_act, hinv'⟩ :=
          walkDeg2_next_spec hadj hinv hcs hdeg
        let nxt : Fin n := ⟨if (activeNeighbors adj active cur.val).getD 0 0 == prev.val
          then (activeNeighbors adj active cur.val).getD 1 0
          else (activeNeighbors adj active cur.val).getD 0 0, hlt⟩
        have hmap : cur.val :: acc.map Fin.val = (cur :: acc).map Fin.val := rfl
        rw [hmap]
        obtain ⟨endV, out, heq, hend_act, hend_stop, hout_nod, hout_act, hout_deg, hout_ns,
          hout_ne, hout_adj, hout_ends, hout_nil, hsub, hlast_eq, -⟩ :=
          ih cur nxt (cur :: acc) hinv' (by simp; omega)
        refine ⟨endV, out, heq, hend_act, hend_stop, hout_nod, hout_act, hout_deg, hout_ns,
          hout_ne, hout_adj, hout_ends, fun hnil ↦ by simp [hnil] at hsub,
          (List.sublist_cons_self cur acc).trans hsub, fun hne hne' ↦ ?_, fun hnil _ hne' ↦ ?_⟩
        · have h1 := hlast_eq (List.cons_ne_nil cur acc) hne'
          rwa [List.getLast_cons hne] at h1
        · subst hnil
          have h1 := hlast_eq (List.cons_ne_nil cur []) hne'
          simpa using h1
      · have hdeg_b : ((activeNeighbors adj active cur.val).length == 2) = false :=
          beq_false_of_ne hdeg
        simp only [hdeg_b, Bool.false_eq_true, ↓reduceIte]
        have hdeg_card : ((activeSet n active).filter fun y ↦ G.Adj cur y).card ≠ 2 := by
          rw [← activeNeighbors_length_eq_card hadj cur]; exact hdeg
        refine ⟨cur, acc, rfl, hinv.cur_act, Or.inr hdeg_card, hinv.acc_nodup, hinv.acc_act,
          hinv.acc_deg2, hinv.acc_ne_start, fun x hx hxc ↦ hinv.cur_not_mem (hxc ▸ hx),
          hinv.adj_chain, fun hne ↦ ⟨hinv.tail_start hne, ?_⟩, fun hnil ↦ ?_,
          List.Sublist.refl _, fun _ _ ↦ rfl, fun hnil hne ↦ absurd hnil hne⟩
        · rcases hinv.head_prev with ⟨hnil, _⟩ | ⟨tl, hcons⟩
          · exact absurd hnil hne
          · simp only [hcons, List.head_cons]
            exact hinv.adj_prev_cur.symm
        · rcases hinv.head_prev with ⟨_, rfl⟩ | ⟨tl, hcons⟩
          · exact hinv.adj_prev_cur
          · simp [hnil] at hcons

/-- Structural specification of a peelable leaf cycle `(p, v)` in the active induced subgraph:
`p ∈ A`, `v : Fin m → Fin n` (`2 ≤ m`) is injective into `A \ {p}`, every `v i` has active degree
`2`, and its two active neighbors are its cycle neighbors in `(p, v 0, …, v (m - 1), p)`. -/
structure LeafCycleSpec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (active : List Bool)
    (p : Fin n) {m : ℕ} (v : Fin m → Fin n) : Prop where
  hm : 2 ≤ m
  p_act : p ∈ activeSet n active
  v_act : ∀ i : Fin m, v i ∈ activeSet n active
  v_ne_p : ∀ i : Fin m, v i ≠ p
  v_inj : Function.Injective v
  v_deg2 : ∀ i : Fin m, ((activeSet n active).filter fun y ↦ G.Adj (v i) y).card = 2
  adj_p_first : G.Adj p (v ⟨0, by omega⟩)
  adj_p_last : G.Adj p (v ⟨m - 1, by omega⟩)
  adj_step : ∀ i : Fin m, (hi : i.val + 1 < m) → G.Adj (v i) (v ⟨i.val + 1, hi⟩)

/-- Every active neighbor of `v i` in a `LeafCycleSpec` is one of its two cycle neighbors. -/
lemma leafCycleSpec_nbrs {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {active : List Bool}
    {p : Fin n} {m : ℕ} {v : Fin m → Fin n} (hc : LeafCycleSpec G active p v)
    (i : Fin m) {y : Fin n} (hy_act : y ∈ activeSet n active) (hadj : G.Adj (v i) y) :
    (y = p ∧ (i.val = 0 ∨ i.val = m - 1)) ∨
    ∃ j : Fin m, y = v j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  have h2 := hc.v_deg2 i
  have hm := hc.hm
  -- Identify the two distinct known active neighbors `a ≠ b` of `v i`:
  let a : Fin n := if h0 : i.val = 0 then p else v ⟨i.val - 1, by omega⟩
  let b : Fin n := if hl : i.val + 1 < m then v ⟨i.val + 1, hl⟩ else p
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs with h0 hl
    · exact (hc.v_ne_p _).symm
    · omega
    · exact fun h ↦ by
        have := congrArg Fin.val (hc.v_inj h)
        dsimp at this; omega
    · exact hc.v_ne_p _
  have ha_act : a ∈ activeSet n active := by
    dsimp [a]; split_ifs
    · exact hc.p_act
    · exact hc.v_act _
  have hb_act : b ∈ activeSet n active := by
    dsimp [b]; split_ifs
    · exact hc.v_act _
    · exact hc.p_act
  have ha_adj : G.Adj (v i) a := by
    dsimp [a]; split_ifs with h0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]; exact hc.adj_p_first.symm
    · have hst := hc.adj_step ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hst
      exact hst.symm
  have hb_adj : G.Adj (v i) b := by
    dsimp [b]; split_ifs with hl
    · exact hc.adj_step i hl
    · have hil : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hil]; exact hc.adj_p_last.symm
  have hsub : ({a, b} : Finset (Fin n)) ⊆ (activeSet n active).filter fun z ↦ G.Adj (v i) z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_filter]
    rcases hz with rfl | rfl
    · exact ⟨ha_act, ha_adj⟩
    · exact ⟨hb_act, hb_adj⟩
  have hcard : ({a, b} : Finset (Fin n)).card =
      ((activeSet n active).filter fun z ↦ G.Adj (v i) z).card := by
    rw [Finset.card_pair hab, h2]
  have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hy_in : y ∈ ({a, b} : Finset (Fin n)) := heq_set ▸ Finset.mem_filter.mpr ⟨hy_act, hadj⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
  rcases hy_in with rfl | rfl
  · dsimp [a]
    split_ifs with h0
    · exact Or.inl ⟨rfl, Or.inl h0⟩
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
  · dsimp [b]
    split_ifs with hl
    · exact Or.inr ⟨⟨i.val + 1, hl⟩, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (by have := i.isLt; omega)⟩

/-- Soundness of `traceLeafCycleFrom`: whenever `traceLeafCycleFrom adj active u = some (pN, vs)`,
there exist `p : Fin n` and `v : Fin vs.length → Fin n` satisfying `LeafCycleSpec` with
`p.val = pN` and `vs = (List.finRange _).map (fun i ↦ (v i).val)`. -/
lemma traceLeafCycleFrom_sound {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hadj : MatchesAdjMatrix adj G) {active : List Bool} {uN pN : ℕ}
    {vs : List ℕ} (hu_lt : uN < n)
    (hres : traceLeafCycleFrom adj active uN = some (pN, vs)) :
    ∃ (p : Fin n) (v : Fin vs.length → Fin n),
      p.val = pN ∧ vs = (List.finRange vs.length).map (fun i ↦ (v i).val) ∧
      LeafCycleSpec G active p v := by
  let u : Fin n := ⟨uN, hu_lt⟩
  unfold traceLeafCycleFrom at hres
  by_cases hu_act : active.getD uN false = true
  · simp only [hu_act, ↓reduceIte] at hres
    by_cases hdeg : (activeNeighbors adj active uN).length = 2
    · simp only [hdeg, beq_self_eq_true, ↓reduceIte] at hres
      have hnod := nodup_activeNeighbors adj active uN
      obtain ⟨n₁N, n₂N, hns⟩ : ∃ a b, activeNeighbors adj active uN = [a, b] := by
        match h : activeNeighbors adj active uN with
        | [a, b] => exact ⟨a, b, rfl⟩
        | [] | [_] | _ :: _ :: _ :: _ => rw [h] at hdeg; simp at hdeg
      have hn12 : n₁N ≠ n₂N := by
        rw [hns, List.nodup_cons] at hnod
        intro h; subst h; exact hnod.1 List.mem_cons_self
      obtain ⟨hn1_lt, hn1_act, hadj1⟩ :=
        (mem_activeNeighbors_iff hadj (u := u) (v := n₁N)).mp
          (by dsimp [u]; rw [hns]; exact List.mem_cons_self)
      obtain ⟨hn2_lt, hn2_act, hadj2⟩ :=
        (mem_activeNeighbors_iff hadj (u := u) (v := n₂N)).mp
          (by dsimp [u]; rw [hns]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      let n₁ : Fin n := ⟨n₁N, hn1_lt⟩
      let n₂ : Fin n := ⟨n₂N, hn2_lt⟩
      have hu_act' : u ∈ activeSet n active := mem_activeSet.mpr hu_act
      have hu_deg2 : ((activeSet n active).filter fun y ↦ G.Adj u y).card = 2 := by
        rw [← activeNeighbors_length_eq_card hadj u]; exact hdeg
      have hinv1 : WalkDeg2Inv G active u u n₁ [] :=
        ⟨hu_act', hu_act', hn1_act, hadj1, by simp, by simp, by simp, List.nodup_nil,
          Or.inl ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩
      have hinv2 : WalkDeg2Inv G active u u n₂ [] :=
        ⟨hu_act', hu_act', hn2_act, hadj2, by simp, by simp, by simp, List.nodup_nil,
          Or.inl ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩
      have h1get : (activeNeighbors adj active uN).getD 0 0 = n₁.val := by simp [hns, n₁]
      have h2get : (activeNeighbors adj active uN).getD 1 0 = n₂.val := by simp [hns, n₂]
      rw [h1get, h2get, hadj.1] at hres
      obtain ⟨p₁, out₁, hr1, hp1_act, hp1_stop, hout1_nod, hout1_act, hout1_deg, hout1_nu,
        hout1_np1, hout1_adj, hout1_ends, hout1_nil, -, -, hout1_last⟩ :=
        walkDeg2Aux_spec hadj n u n₁ [] hinv1 (by simp)
      have hr1' : walkDeg2Aux adj active uN n uN n₁.val [] = (p₁.val, out₁.map Fin.val) := hr1
      simp only [hr1'] at hres
      by_cases hp1u : p₁ = u
      · have hp1u_val : p₁.val = uN := congrArg Fin.val hp1u
        subst hp1u
        simp only [hp1u_val, beq_self_eq_true, ↓reduceIte] at hres
        split_ifs at hres with hlen2
        · injection hres with hpair
          injection hpair with hpN hvs_eq
          have hlen_out1 : 2 ≤ out₁.length := by simpa using hlen2
          let revOut : List (Fin n) := out₁.reverse
          have hvs_map : vs = revOut.map Fin.val := by
            rw [← hvs_eq, List.map_reverse]
          have hlen_vs : vs.length = revOut.length := by rw [hvs_map, List.length_map]
          have hlen_rev : revOut.length = out₁.length := List.length_reverse
          let v : Fin vs.length → Fin n := fun i ↦ revOut[i.val]'(by omega)
          refine ⟨u, v, hpN, ?_, ?_⟩
          · apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp [hvs_map, v]
          · refine ⟨by simpa [revOut, hlen_vs] using hlen_out1, hp1_act,
              fun i ↦ hout1_act _ (List.mem_reverse.mp (List.getElem_mem _)),
              fun i ↦ hout1_nu _ (List.mem_reverse.mp (List.getElem_mem _)),
              fun i j hij ↦ Fin.ext (by
                have hnod_rev : revOut.Nodup := List.nodup_reverse.mpr hout1_nod
                have hinj := List.nodup_iff_injective_getElem.mp hnod_rev
                have hfin : (⟨i.val, by omega⟩ : Fin revOut.length) = ⟨j.val, by omega⟩ :=
                  @hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
                exact congrArg (Fin.val : Fin revOut.length → ℕ) hfin),
              fun i ↦ hout1_deg _ (List.mem_reverse.mp (List.getElem_mem _)), ?_, ?_, ?_⟩
            · have hne : out₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
              have h0 : v ⟨0, by omega⟩ = out₁.getLast hne := by
                simp only [v, revOut, List.getElem_reverse, List.getLast_eq_getElem]
                rfl
              rw [h0]
              exact (hout1_ends hne).1
            · have hne : out₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hl : v ⟨vs.length - 1, by omega⟩ = out₁.head hne := by
                simp only [v, revOut, List.getElem_reverse, List.head_eq_getElem_zero]
                congr 1; omega
              rw [hl]
              exact (hout1_ends hne).2
            · intro i hi
              simp only [v, revOut, List.getElem_reverse]
              have hstep := hout1_adj (out₁.length - 1 - (i.val + 1)) (by omega)
              have heq1 : out₁.length - 1 - (i.val + 1) + 1 = out₁.length - 1 - i.val := by omega
              simpa [heq1] using hstep
      · have hp1u_b : (p₁.val == uN) = false := beq_false_of_ne fun h ↦ hp1u (Fin.ext h)
        simp only [hp1u_b, Bool.false_eq_true, ↓reduceIte] at hres
        obtain ⟨p₂, out₂, hr2, hp2_act, hp2_stop, hout2_nod, hout2_act, hout2_deg, hout2_nu,
          hout2_np2, hout2_adj, hout2_ends, hout2_nil, -, -, hout2_last⟩ :=
          walkDeg2Aux_spec hadj n u n₂ [] hinv2 (by simp)
        have hr2' : walkDeg2Aux adj active uN n uN n₂.val [] = (p₂.val, out₂.map Fin.val) := hr2
        simp only [hr2'] at hres
        by_cases hp12 : p₁ = p₂
        · subst hp12
          simp only [beq_self_eq_true, ↓reduceIte] at hres
          split_ifs at hres with hlen2
          · injection hres with hpair
            injection hpair with hpN hvs_eq
            let comb : List (Fin n) := out₁ ++ u :: out₂.reverse
            have hvs_map : vs = comb.map Fin.val := by
              dsimp only [comb]
              rw [← hvs_eq, List.map_append, List.map_cons, List.map_reverse]
            have hlen_vs : vs.length = comb.length := by rw [hvs_map, List.length_map]
            have hlen_vs2 : 2 ≤ vs.length := by rw [← hvs_eq]; exact hlen2
            have hp1_deg_ne2 : ((activeSet n active).filter fun y ↦ G.Adj p₁ y).card ≠ 2 :=
              hp1_stop.resolve_left hp1u
            -- Prove `out₁` and `out₂` are disjoint (since `p₁ ≠ u` has degree `≠ 2`).
            have hdisj12 : ∀ x ∈ out₂.reverse, x ∉ out₁ := by
              -- Walk along `out₂.reverse` from `n₂` to `out₂.head`: first entry into `out₁` is
              -- impossible!
              intro x hx hx1
              obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hx
              -- Pick the minimum index `k` with `out₂.reverse[k] ∈ out₁`!
              let P : ℕ → Prop := fun j ↦ ∃ hj : j < out₂.reverse.length, out₂.reverse[j]'hj ∈ out₁
              have hPex : ∃ j, P j := ⟨k, hk_lt, hk_eq ▸ hx1⟩
              let k0 := Nat.find hPex
              obtain ⟨hk0_lt, hk0_in1⟩ := Nat.find_spec hPex
              have hk0_min : ∀ j < k0, ∀ hj : j < out₂.reverse.length, out₂.reverse[j]'hj ∉ out₁ :=
                fun j hj hjlt hmem ↦ Nat.find_min hPex hj ⟨hjlt, hmem⟩
              set w := out₂.reverse[k0]'hk0_lt
              have hw_in2 : w ∈ out₂ := List.mem_reverse.mp (List.getElem_mem hk0_lt)
              have hw_deg2 : ((activeSet n active).filter fun y ↦ G.Adj w y).card = 2 :=
                hout1_deg w hk0_in1
              -- Every active neighbor of `w ∈ out₁` lies in `{u, p₁} ∪ out₁`!
              obtain ⟨m1, hm1_lt, hm1_eq⟩ := List.getElem_of_mem hk0_in1
              have hw_nbrs : ∀ y ∈ activeSet n active, G.Adj w y →
                  y = u ∨ y = p₁ ∨ y ∈ out₁ := by
                intro y hy_act hy_adj
                have hne1 : out₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
                let a : Fin n := if hm0 : m1 = 0 then p₁ else out₁[m1 - 1]'(by omega)
                let b : Fin n := if hml : m1 + 1 < out₁.length then out₁[m1 + 1]'hml else u
                have hab : a ≠ b := by
                  dsimp [a, b]
                  by_cases hm0 : m1 = 0 <;> by_cases hml : m1 + 1 < out₁.length
                  · simp only [hml, ↓reduceDIte]; simp only [hm0, ↓reduceIte]
                    exact fun h ↦ hp1_deg_ne2 (h ▸ hout1_deg _ (List.getElem_mem _))
                  · simp only [hml, ↓reduceDIte]; simp only [hm0, ↓reduceIte]
                    exact hp1u
                  · simp only [hml, ↓reduceDIte]; simp only [hm0, ↓reduceIte]
                    intro h
                    have hinj := List.nodup_iff_injective_getElem.mp hout1_nod
                    have := congrArg (Fin.val : Fin out₁.length → ℕ)
                      (@hinj ⟨m1 - 1, by omega⟩ ⟨m1 + 1, hml⟩ h)
                    dsimp at this; omega
                  · simp only [hml, ↓reduceDIte]; simp only [hm0, ↓reduceIte]
                    exact hout1_nu _ (List.getElem_mem (by omega))
                have ha_act : a ∈ activeSet n active := by
                  dsimp [a]; split_ifs
                  · exact hp1_act
                  · exact hout1_act _ (List.getElem_mem (by omega))
                have hb_act : b ∈ activeSet n active := by
                  dsimp [b]; split_ifs
                  · exact hout1_act _ (List.getElem_mem _)
                  · exact hu_act'
                have ha_adj : G.Adj w a := by
                  rw [← hm1_eq]; dsimp [a]; split_ifs with hm0
                  · subst hm0
                    simpa [List.head_eq_getElem_zero] using (hout1_ends hne1).2.symm
                  · have hst := hout1_adj (m1 - 1) (by omega)
                    have heq1 : m1 - 1 + 1 = m1 := by omega
                    simpa [heq1] using hst
                have hb_adj : G.Adj w b := by
                  rw [← hm1_eq]; dsimp [b]; split_ifs with hml
                  · exact (hout1_adj m1 hml).symm
                  · have hgl : out₁[m1] = out₁.getLast hne1 := by
                      rw [List.getLast_eq_getElem]; congr 1; omega
                    rw [hgl]; exact (hout1_ends hne1).1.symm
                have hsub : ({a, b} : Finset (Fin n)) ⊆
                    (activeSet n active).filter fun z ↦ G.Adj w z := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [Finset.mem_filter]
                  rcases hz with rfl | rfl
                  · exact ⟨ha_act, ha_adj⟩
                  · exact ⟨hb_act, hb_adj⟩
                have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab,
                  hw_deg2])
                have hy_in : y ∈ ({a, b} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_filter.mpr ⟨hy_act, hy_adj⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
                rcases hy_in with rfl | rfl
                · dsimp [a]; split_ifs
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (List.getElem_mem _))
                · dsimp [b]; split_ifs
                  · exact Or.inr (Or.inr (List.getElem_mem _))
                  · exact Or.inl rfl
              cases hk0_eq : k0 with
              | zero =>
                -- `w = out₂.reverse[0] = out₂.getLast = n₂`, so `n₂ ∈ out₁`!
                have hne2 : out₂ ≠ [] := List.ne_nil_of_length_pos
                  (by have hlt' : k0 < out₂.length := List.length_reverse (as := out₂) ▸ hk0_lt
                      omega)
                have hne1 : out₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hw_n2 : w = n₂ := by
                  have h0 : w = out₂.getLast hne2 := by
                    simp only [w, hk0_eq, List.getElem_reverse, List.getLast_eq_getElem]
                    rfl
                  rw [h0, hout2_last rfl hne2 hne2]
                -- Then `n₂` is an active neighbor of `u`, and `out₁.getLast = n₁` is also an active
                -- neighbor of `u` (`n₁ ≠ n₂`)! Check whether `m1 + 1 < out₁.length`:
                by_cases hml : m1 + 1 < out₁.length
                · -- `out₁[m1]` has two neighbors `a0` and `out₁[m1 + 1]`, plus `u` — impossible!
                  let a0 : Fin n := if hm0 : m1 = 0 then p₁ else out₁[m1 - 1]'(by omega)
                  have hu_ne_b : u ≠ out₁[m1 + 1] := (hout1_nu _ (List.getElem_mem hml)).symm
                  have hsub3 : ({a0, out₁[m1 + 1]'hml, u} : Finset (Fin n)) ⊆
                      (activeSet n active).filter fun z ↦ G.Adj w z := by
                    intro z hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [Finset.mem_filter]
                    rcases hz with rfl | rfl | rfl
                    · dsimp [a0]; split_ifs with hm0
                      · refine ⟨hp1_act, ?_⟩
                        rw [← hm1_eq]; subst hm0
                        simpa [List.head_eq_getElem_zero] using (hout1_ends hne1).2.symm
                      · refine ⟨hout1_act _ (List.getElem_mem (by omega)), ?_⟩
                        rw [← hm1_eq]
                        have hst := hout1_adj (m1 - 1) (by omega)
                        have heq1 : m1 - 1 + 1 = m1 := by omega
                        simpa [heq1] using hst
                    · exact ⟨hout1_act _ (List.getElem_mem hml), hm1_eq ▸ (hout1_adj m1 hml).symm⟩
                    · exact ⟨hu_act', hw_n2 ▸ hadj2.symm⟩
                  have hne_au : a0 ≠ u := by
                    dsimp [a0]; split_ifs
                    · exact hp1u
                    · exact hout1_nu _ (List.getElem_mem (by omega))
                  have hne_ab : a0 ≠ out₁[m1 + 1]'hml := by
                    dsimp [a0]; split_ifs
                    · exact fun h ↦ hp1_deg_ne2 (h ▸ hout1_deg _ (List.getElem_mem hml))
                    · intro h
                      have hinj := List.nodup_iff_injective_getElem.mp hout1_nod
                      have := congrArg Fin.val (@hinj ⟨m1 - 1, by omega⟩ ⟨m1 + 1, hml⟩ h)
                      dsimp at this; omega
                  have hcard3 : ({a0, out₁[m1 + 1]'hml, u} : Finset (Fin n)).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_singleton]
                    · simp [hu_ne_b.symm]
                    · simp [hne_ab, hne_au]
                  have := Finset.card_le_card hsub3
                  omega
                · -- `m1 = out₁.length - 1`, so `n₂ = w = out₁.getLast = n₁` (`n₁ ≠ n₂`)!
                  have hgl : out₁[m1] = out₁.getLast hne1 := by
                    rw [List.getLast_eq_getElem]; congr 1; omega
                  have h12 : n₂ = n₁ := by
                    rw [← hw_n2, ← hm1_eq, hgl, hout1_last rfl hne1 hne1]
                  exact hn12 (congrArg Fin.val h12.symm)
              | succ j =>
                -- `out₂.reverse[j]` is adjacent to `w`, active, not in `out₁`, `≠ u`, `≠ p₁`!
                have hj_lt : j < out₂.reverse.length := by omega
                let prev2 := out₂.reverse[j]'hj_lt
                have hprev2_in2 : prev2 ∈ out₂ := List.mem_reverse.mp (List.getElem_mem hj_lt)
                have hprev2_act : prev2 ∈ activeSet n active := hout2_act prev2 hprev2_in2
                have hprev2_not1 : prev2 ∉ out₁ := hk0_min j (by omega) hj_lt
                have hprev2_nu : prev2 ≠ u := hout2_nu prev2 hprev2_in2
                have hprev2_np1 : prev2 ≠ p₁ := hout2_np2 prev2 hprev2_in2
                have hprev2_adj : G.Adj w prev2 := by
                  simp only [w, prev2, hk0_eq, List.getElem_reverse]
                  have hlen2' : out₂.reverse.length = out₂.length := List.length_reverse
                  have hst := hout2_adj (out₂.length - 1 - (j + 1)) (by omega)
                  have heq1 : out₂.length - 1 - (j + 1) + 1 = out₂.length - 1 - j := by omega
                  simpa [heq1] using hst.symm
                rcases hw_nbrs prev2 hprev2_act hprev2_adj with h1 | h2 | h3
                · exact hprev2_nu h1
                · exact hprev2_np1 h2
                · exact hprev2_not1 h3
            have hcomb_nod : comb.Nodup := by
              dsimp only [comb]
              rw [List.nodup_append]
              refine ⟨hout1_nod,
                List.nodup_cons.mpr ⟨fun h ↦ hout2_nu u (List.mem_reverse.mp h) rfl,
                List.nodup_reverse.mpr hout2_nod⟩, fun a ha b hb hab ↦ ?_⟩
              subst b
              rcases List.mem_cons.mp hb with hau | hb2
              · exact hout1_nu a ha hau
              · exact hdisj12 a hb2 ha
            let v : Fin vs.length → Fin n := fun i ↦ comb[i.val]'(by omega)
            refine ⟨p₁, v, hpN, ?_, ?_⟩
            · apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                simp [hvs_map, v]
            · refine ⟨hlen_vs2, hp1_act, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i
                have hm := List.getElem_mem (l := comb) (n := i.val) (by omega)
                dsimp only [v]
                simp only [comb, List.mem_append, List.mem_cons, List.mem_reverse] at hm
                rcases hm with h1 | hEq | h2
                · exact hout1_act _ h1
                · rw [hEq]; exact hu_act'
                · exact hout2_act _ h2
              · intro i
                have hm := List.getElem_mem (l := comb) (n := i.val) (by omega)
                dsimp only [v]
                simp only [comb, List.mem_append, List.mem_cons, List.mem_reverse] at hm
                rcases hm with h1 | hEq | h2
                · exact hout1_np1 _ h1
                · rw [hEq]; exact Ne.symm hp1u
                · exact hout2_np2 _ h2
              · intro i j hij
                have hinj := List.nodup_iff_injective_getElem.mp hcomb_nod
                have hfin : (⟨i.val, by omega⟩ : Fin comb.length) = ⟨j.val, by omega⟩ :=
                  @hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
                exact Fin.ext (congrArg (Fin.val : Fin comb.length → ℕ) hfin)
              · intro i
                have hm := List.getElem_mem (l := comb) (n := i.val) (by omega)
                dsimp only [v]
                simp only [comb, List.mem_append, List.mem_cons, List.mem_reverse] at hm
                rcases hm with h1 | hEq | h2
                · exact hout1_deg _ h1
                · simp only [show comb[i.val]'(by omega) = u from hEq]; exact hu_deg2
                · exact hout2_deg _ h2
              · -- `G.Adj p₁ (v 0)`:
                cases ho1 : out₁ with
                | nil =>
                  have hv0 : v ⟨0, by omega⟩ = u := by simp [v, comb, ho1]
                  rw [hv0]; exact (hout1_nil ho1).symm
                | cons a tl =>
                  have hv0 : v ⟨0, by omega⟩ = a := by simp [v, comb, ho1]
                  rw [hv0]
                  simpa [ho1] using (hout1_ends (by simp [ho1])).2
              · -- `G.Adj p₁ (v (m - 1))`:
                cases ho2 : out₂ with
                | nil =>
                  have hvl : v ⟨vs.length - 1, by omega⟩ = u := by
                    simp only [v, comb, ho2, List.reverse_nil]
                    have hidx : vs.length - 1 = out₁.length := by simp [hlen_vs, comb, ho2]
                    simp only [hidx, List.getElem_append_right (le_refl _), Nat.sub_self,
                      List.getElem_cons_zero]
                  rw [hvl]; exact (hout2_nil ho2).symm
                | cons a tl =>
                  have hvl : v ⟨vs.length - 1, by omega⟩ = a := by
                    simp only [v, comb, ho2]
                    have hidx : vs.length - 1 = out₁.length + 1 + tl.length := by
                      simp [hlen_vs, comb, ho2]; omega
                    simp only [hidx,
                      List.getElem_append_right (show out₁.length ≤ out₁.length + 1 + tl.length by
                        omega)]
                    have hsub : out₁.length + 1 + tl.length - out₁.length = tl.length + 1 := by
                      omega
                    simp only [hsub, List.getElem_cons_succ, List.getElem_reverse]
                    simp
                  rw [hvl]
                  simpa [ho2] using (hout2_ends (by simp [ho2])).2
              · -- `G.Adj (v i) (v (i + 1))`:
                intro i hi
                simp only [v, comb]
                by_cases h1 : i.val + 1 < out₁.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
                  exact (hout1_adj i.val h1).symm
                · by_cases h2 : i.val < out₁.length
                  · have hi_eq : i.val = out₁.length - 1 := by omega
                    have hne1 : out₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
                    rw [List.getElem_append_left h2,
                      List.getElem_append_right (by omega)]
                    have hsub : i.val + 1 - out₁.length = 0 := by omega
                    simp only [hsub, List.getElem_cons_zero]
                    have hgl : out₁[i.val] = out₁.getLast hne1 := by
                      rw [List.getLast_eq_getElem]; congr 1
                    rw [hgl]; exact (hout1_ends hne1).1.symm
                  · by_cases h3 : i.val = out₁.length
                    · rw [List.getElem_append_right (by omega),
                      List.getElem_append_right (by omega)]
                      have hs1 : i.val - out₁.length = 0 := by omega
                      have hs2 : i.val + 1 - out₁.length = 1 := by omega
                      simp only [hs1, hs2, List.getElem_cons_zero, List.getElem_cons_succ]
                      have hne2 : out₂ ≠ [] := by
                        intro hnil; simp [hlen_vs, comb, hnil] at hi; omega
                      have h0 : out₂.reverse[0]'(by simp [List.length_pos_iff.mpr hne2]) =
                          out₂.getLast hne2 := by
                        simp only [List.getElem_reverse, List.getLast_eq_getElem]
                        rfl
                      rw [h0]; exact (hout2_ends hne2).1
                    · rw [List.getElem_append_right (by omega),
                      List.getElem_append_right (by omega)]
                      obtain ⟨t, ht⟩ :=
                        Nat.exists_eq_add_of_le' (show 1 ≤ i.val - out₁.length by omega)
                      have ht2 : i.val + 1 - out₁.length = (t + 1) + 1 := by omega
                      simp only [ht, ht2, List.getElem_cons_succ, List.getElem_reverse]
                      have hlen_c : comb.length = out₁.length + 1 + out₂.length := by
                        simp [comb]; omega
                      have hj := hout2_adj (out₂.length - 1 - (t + 1)) (by omega)
                      have heq1 : out₂.length - 1 - (t + 1) + 1 = out₂.length - 1 - t := by omega
                      simpa [heq1] using hj
        · have hp12_b : (p₁.val == p₂.val) = false := beq_false_of_ne fun h ↦ hp12 (Fin.ext h)
          simp only [hp12_b, Bool.false_eq_true, ↓reduceIte] at hres
          cases hres
    · have hdeg_b : ((activeNeighbors adj active uN).length == 2) = false := beq_false_of_ne hdeg
      simp only [hdeg_b, Bool.false_eq_true, ↓reduceIte] at hres
      cases hres
  · have hact_b : active.getD uN false = false := Bool.eq_false_iff.mpr hu_act
    simp only [hact_b, Bool.false_eq_true, ↓reduceIte] at hres
    cases hres

end CactusDPProof

end Papers.arxiv_2307_08505
