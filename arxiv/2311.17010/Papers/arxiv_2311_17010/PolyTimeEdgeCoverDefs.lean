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

public import Papers.arxiv_2311_17010.EdgeCover
public import Papers.arxiv_2311_17010.PolyTimeMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Table Definitions & Equivalence for Minimum `N`-Edge Cover (`Lemma~\ref{lem:SEdgeCover}`)

Certifies the simple-graph Minimum `N`-Edge Cover solver (`solveNEdgeCoverTable`,
`Lemma~\ref{lem:SEdgeCover}`, `main.tex:198-201`) under `Turing.MultiTapeTM.ComputableInPolyTime`,
proving exact 1:1 equivalence with `solveNEdgeCover`.

## Main definitions

* `Papers.arxiv_2311_17010.tableNEdgeCoverInst`: constructs an `NEdgeCoverInstance` from table
  encodings `(adj, req, cost)`.
* `Papers.arxiv_2311_17010.solveNEdgeCoverTable`: polynomial-time executable solver for
  simple-graph Minimum `N`-Edge Cover with binary `ℤ` edge costs.

## Main results

* `Papers.arxiv_2311_17010.solveNEdgeCoverTable_eq`: exact 1:1 equivalence between
  `solveNEdgeCoverTable` and `solveNEdgeCover`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Table Helpers and Simple-Graph `N`-Edge Cover Solver -/

/-- Symmetrized loopless Boolean adjacency test matching `tableSimpleGraph adj`. -/
@[expose] def symAdjAt (adj : List (List Bool)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (adjAt adj u v || adjAt adj v u)

/-- Symmetrized integer cost lookup `intCostAt cost (min u v) (max u v)`. -/
@[expose] def symIntCostAt (cost : List (List ℤ)) (u v : ℕ) : ℤ :=
  intCostAt cost (min u v) (max u v)

/-- Construct an `NEdgeCoverInstance` from adjacency table `adj`, Boolean requirement vector `req`,
and integer cost table `cost`. -/
abbrev tableNEdgeCoverInst (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) : NEdgeCoverInstance where
  n := adj.length
  graph := tableSimpleGraph adj
  req := Finset.univ.filter fun v : Fin adj.length => req.getD v.1 false = true
  cost := Sym2.lift ⟨fun u v => symIntCostAt cost u.1 v.1, fun u v => by
    dsimp only [symIntCostAt]; rw [min_comm, max_comm]⟩

/-- Convert an edge list `E : List (ℕ × ℕ)` into a `Finset (Sym2 (Fin n))` by keeping pairs inside
`Fin n`. -/
@[expose] def edgeListToSym2Finset (n : ℕ) (E : List (ℕ × ℕ)) : Finset (Sym2 (Fin n)) :=
  (E.filterMap fun e =>
    if h : e.1 < n ∧ e.2 < n then some s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none).toFinset

/-- All edges `(u, v)` (`u < v < adj.length`) of `adj` with nonpositive symmetric cost `≤ 0`. -/
@[expose] def negEdgesTable (adj : List (List Bool)) (cost : List (List ℤ)) : List (ℕ × ℕ) :=
  let n := adj.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && symAdjAt adj u v && decide (symIntCostAt cost u v ≤ 0)).map fun v => (u, v)

/-- Required vertices `< adj.length` not yet covered by `negEdgesTable adj cost`. -/
@[expose] def remReqTable (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)) :
    List ℕ :=
  let neg := negEdgesTable adj cost
  (List.range adj.length).filter fun v =>
    req.getD v false && !(neg.any fun e => e.1 == v || e.2 == v)

/-- Single step selecting a cheaper neighbor of vertex `par.2.2` in adjacency table `par.1`. -/
@[expose] def bestNeighborStepTable (par : List (List Bool) × List (List ℤ) × ℕ)
    (acc : Option ℕ) (w : ℕ) : Option ℕ :=
  if symAdjAt par.1 par.2.2 w then
    acc.elim (some w) fun best =>
      if symIntCostAt par.2.1 par.2.2 w < symIntCostAt par.2.1 par.2.2 best then some w
      else some best
  else acc

/-- Cheapest neighbor `w < adj.length` of `v` in `adj` under `symIntCostAt cost`, or `none`. -/
@[expose] def bestNeighborTable (adj : List (List Bool)) (cost : List (List ℤ)) (v : ℕ) :
    Option ℕ :=
  (List.range adj.length).foldl (bestNeighborStepTable (adj, cost, v)) none

/-- Minimum incident edge cost `μ(v)` of vertex `v` (`0` if isolated). -/
@[expose] def minIncidentCostTable (adj : List (List Bool)) (cost : List (List ℤ)) (v : ℕ) : ℤ :=
  (bestNeighborTable adj cost v).elim 0 fun w => symIntCostAt cost v w

/-- Symmetric `(2 * L.length) × (2 * L.length)` integer cost table for the Schrijver–Edmonds
reduction of positive-cost `N`-edge cover on `L`. -/
@[expose] def edgeCoverMatchCostTable (adj : List (List Bool)) (cost : List (List ℤ))
    (L : List ℕ) : List (List ℤ) :=
  let k := L.length
  let bigM : ℤ := 2 * (L.map fun v => minIncidentCostTable adj cost v).sum + 1
  (List.range (2 * k)).map fun a =>
    (List.range (2 * k)).map fun b =>
      if a == b then 0
      else if decide (a < k) && decide (b < k) then
        let u := L.getD a 0; let v := L.getD b 0
        let mu := minIncidentCostTable adj cost u + minIncidentCostTable adj cost v
        if symAdjAt adj u v then min (symIntCostAt cost u v) mu else mu
      else if decide (k ≤ a) && decide (k ≤ b) then
        let u := L.getD (a - k) 0; let v := L.getD (b - k) 0
        let mu := minIncidentCostTable adj cost u + minIncidentCostTable adj cost v
        if symAdjAt adj u v then min (symIntCostAt cost u v) mu else mu
      else if (decide (a < k) && b == k + a) || (decide (b < k) && a == k + b) then
        2 * minIncidentCostTable adj cost (L.getD (min a b) 0)
      else bigM

/-- Canonical ordered edge `(min x y, max x y)` selected for index `i < L.length` in half
`offset ∈ {0, L.length}` of a perfect matching `mate`. -/
@[expose] def decodeEdgeAtTable (adj : List (List Bool)) (cost : List (List ℤ))
    (L : List ℕ) (mate : List (Option ℕ)) (offset i : ℕ) : Option (ℕ × ℕ) :=
  let u := L.getD i 0
  let fallback := (bestNeighborTable adj cost u).map fun w => (min u w, max u w)
  (mate.getD (offset + i) none).elim fallback fun b =>
    if decide (offset ≤ b) && decide (b < offset + L.length) then
      let v := L.getD (b - offset) 0
      if symAdjAt adj u v &&
          decide (symIntCostAt cost u v ≤
            minIncidentCostTable adj cost u + minIncidentCostTable adj cost v) then
        some (min u v, max u v)
      else fallback
    else fallback

/-- Canonical duplicate-free sorted edge list (all `u < v < n`) representing a subset of edges. -/
@[expose] def canonicalizeEdges (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)).map
      fun v => (u, v)

/-- Decode one half (`offset = 0` or `offset = L.length`) of `mate` into a canonical duplicate-free
edge list. -/
@[expose] def decodeHalfCoverTable (adj : List (List Bool)) (cost : List (List ℤ))
    (L : List ℕ) (mate : List (Option ℕ)) (offset : ℕ) : List (ℕ × ℕ) :=
  let raw := (List.range L.length).filterMap (decodeEdgeAtTable adj cost L mate offset)
  canonicalizeEdges adj.length raw

/-- Polynomial-time table-level Minimum `N`-Edge Cover solver (`Lemma~\ref{lem:SEdgeCover}`). -/
@[expose] def solveNEdgeCoverTable (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) : Option (List (ℕ × ℕ)) :=
  let neg := negEdgesTable adj cost
  let L := remReqTable adj req cost
  if L.all fun v => (bestNeighborTable adj cost v).isSome then
    if L.length == 0 then some neg
    else
      let mate := edmondsMinWeightPerfectMatchingTable (edgeCoverMatchCostTable adj cost L)
      let fL := decodeHalfCoverTable adj cost L mate 0
      let fR := decodeHalfCoverTable adj cost L mate L.length
      let cL := (fL.map fun e => symIntCostAt cost e.1 e.2).sum
      let cR := (fR.map fun e => symIntCostAt cost e.1 e.2).sum
      let fBest := if cL ≤ cR then fL else fR
      some (canonicalizeEdges adj.length (neg ++ fBest))
  else none

/-! ### Semantic Characterization Lemmas -/

lemma symAdjAt_eq (adj : List (List Bool)) (u v : ℕ) :
    symAdjAt adj u v = (decide (u ≠ v) && (adjAt adj u v || adjAt adj v u)) := rfl

lemma symIntCostAt_eq (cost : List (List ℤ)) (u v : ℕ) :
    symIntCostAt cost u v = intCostAt cost (min u v) (max u v) := rfl

lemma tableNEdgeCoverInst_n (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)) :
    (tableNEdgeCoverInst adj req cost).n = adj.length := rfl

lemma tableNEdgeCoverInst_graph (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)) :
    (tableNEdgeCoverInst adj req cost).graph = tableSimpleGraph adj := rfl

lemma tableNEdgeCoverInst_req (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)) :
    (tableNEdgeCoverInst adj req cost).req =
      Finset.univ.filter fun v : Fin adj.length => req.getD v.1 false = true := rfl

lemma tableNEdgeCoverInst_cost_mk (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) (u v : Fin adj.length) :
    (tableNEdgeCoverInst adj req cost).cost s(u, v) = symIntCostAt cost u.1 v.1 := rfl

lemma edgeListToSym2Finset_eq (n : ℕ) (E : List (ℕ × ℕ)) :
    edgeListToSym2Finset n E =
      (E.filterMap fun e =>
        if h : e.1 < n ∧ e.2 < n then some s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none).toFinset := rfl

lemma negEdgesTable_eq (adj : List (List Bool)) (cost : List (List ℤ)) :
    negEdgesTable adj cost =
      (List.range adj.length).flatMap fun u =>
        ((List.range adj.length).filter fun v =>
          decide (u < v) && symAdjAt adj u v && decide (symIntCostAt cost u v ≤ 0)).map
          fun v => (u, v) := rfl

lemma remReqTable_eq (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)) :
    remReqTable adj req cost =
      let neg := negEdgesTable adj cost
      (List.range adj.length).filter fun v =>
        req.getD v false && !(neg.any fun e => e.1 == v || e.2 == v) := rfl

lemma bestNeighborStepTable_eq (par : List (List Bool) × List (List ℤ) × ℕ)
    (acc : Option ℕ) (w : ℕ) :
    bestNeighborStepTable par acc w =
      if symAdjAt par.1 par.2.2 w then
        acc.elim (some w) fun best =>
          if symIntCostAt par.2.1 par.2.2 w < symIntCostAt par.2.1 par.2.2 best then some w
          else some best
      else acc := rfl

lemma bestNeighborTable_eq_foldl (adj : List (List Bool)) (cost : List (List ℤ)) (v : ℕ) :
    bestNeighborTable adj cost v =
      (List.range adj.length).foldl (bestNeighborStepTable (adj, cost, v)) none := rfl

lemma minIncidentCostTable_eq_elim (adj : List (List Bool)) (cost : List (List ℤ)) (v : ℕ) :
    minIncidentCostTable adj cost v =
      (bestNeighborTable adj cost v).elim 0 fun w => symIntCostAt cost v w := rfl

lemma edgeCoverMatchCostTable_eq (adj : List (List Bool)) (cost : List (List ℤ)) (L : List ℕ) :
    edgeCoverMatchCostTable adj cost L =
      let k := L.length
      let bigM : ℤ := 2 * (L.map fun v => minIncidentCostTable adj cost v).sum + 1
      (List.range (2 * k)).map fun a =>
        (List.range (2 * k)).map fun b =>
          if a == b then 0
          else if decide (a < k) && decide (b < k) then
            let u := L.getD a 0; let v := L.getD b 0
            let mu := minIncidentCostTable adj cost u + minIncidentCostTable adj cost v
            if symAdjAt adj u v then min (symIntCostAt cost u v) mu else mu
          else if decide (k ≤ a) && decide (k ≤ b) then
            let u := L.getD (a - k) 0; let v := L.getD (b - k) 0
            let mu := minIncidentCostTable adj cost u + minIncidentCostTable adj cost v
            if symAdjAt adj u v then min (symIntCostAt cost u v) mu else mu
          else if (decide (a < k) && b == k + a) || (decide (b < k) && a == k + b) then
            2 * minIncidentCostTable adj cost (L.getD (min a b) 0)
          else bigM := rfl

lemma decodeEdgeAtTable_eq (adj : List (List Bool)) (cost : List (List ℤ))
    (L : List ℕ) (mate : List (Option ℕ)) (offset i : ℕ) :
    decodeEdgeAtTable adj cost L mate offset i =
      let u := L.getD i 0
      let fallback := (bestNeighborTable adj cost u).map fun w => (min u w, max u w)
      (mate.getD (offset + i) none).elim fallback fun b =>
        if decide (offset ≤ b) && decide (b < offset + L.length) then
          let v := L.getD (b - offset) 0
          if symAdjAt adj u v &&
              decide (symIntCostAt cost u v ≤
                minIncidentCostTable adj cost u + minIncidentCostTable adj cost v) then
            some (min u v, max u v)
          else fallback
        else fallback := rfl

lemma canonicalizeEdges_eq (n : ℕ) (E : List (ℕ × ℕ)) :
    canonicalizeEdges n E =
      (List.range n).flatMap fun u =>
        ((List.range n).filter fun v =>
          decide (u < v) && E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)).map
          fun v => (u, v) := rfl

lemma decodeHalfCoverTable_eq (adj : List (List Bool)) (cost : List (List ℤ))
    (L : List ℕ) (mate : List (Option ℕ)) (offset : ℕ) :
    decodeHalfCoverTable adj cost L mate offset =
      let raw := (List.range L.length).filterMap (decodeEdgeAtTable adj cost L mate offset)
      canonicalizeEdges adj.length raw := rfl

lemma solveNEdgeCoverTable_apply (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) :
    solveNEdgeCoverTable adj req cost =
      let neg := negEdgesTable adj cost
      let L := remReqTable adj req cost
      if L.all fun v => (bestNeighborTable adj cost v).isSome then
        if L.length == 0 then some neg
        else
          let mate := edmondsMinWeightPerfectMatchingTable (edgeCoverMatchCostTable adj cost L)
          let fL := decodeHalfCoverTable adj cost L mate 0
          let fR := decodeHalfCoverTable adj cost L mate L.length
          let cL := (fL.map fun e => symIntCostAt cost e.1 e.2).sum
          let cR := (fR.map fun e => symIntCostAt cost e.1 e.2).sum
          let fBest := if cL ≤ cR then fL else fR
          some (canonicalizeEdges adj.length (neg ++ fBest))
      else none := rfl

/-! ### Exact 1:1 Correspondence with `solveNEdgeCover` (`Lemma~\ref{lem:SEdgeCover}`) -/

private lemma symAdjAt_iff_adj (adj : List (List Bool)) (u v : Fin adj.length) :
    symAdjAt adj u.1 v.1 = true ↔ (tableSimpleGraph adj).Adj u v := by
  simp only [symAdjAt, tableSimpleGraph_adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    ne_eq, Fin.ext_iff]

private lemma mem_canonicalizeEdges_iff (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ canonicalizeEdges n E ↔
      u < n ∧ v < n ∧ u < v ∧ ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  simp only [canonicalizeEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hex⟩, hEq⟩
    cases hEq; exact ⟨ha, hb, hab, hex⟩
  · rintro ⟨hu, hv, huv, hex⟩
    exact ⟨u, hu, v, ⟨hv, huv, hex⟩, rfl⟩

private lemma nodup_canonicalizeEdges (n : ℕ) (E : List (ℕ × ℕ)) :
    (canonicalizeEdges n E).Nodup := by
  unfold canonicalizeEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact List.nodup_range.imp fun hne x hx1 hx2 => by
    simp only [List.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
    exact hne (Prod.mk.inj h2).1.symm

private lemma canonicalizeEdges_cost_eq (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) (E : List (ℕ × ℕ)) :
    ((canonicalizeEdges adj.length E).map fun e => symIntCostAt cost e.1 e.2).sum =
      nEdgeCoverCost (tableNEdgeCoverInst adj req cost)
        (edgeListToSym2Finset adj.length (canonicalizeEdges adj.length E)) := by
  have hnd := nodup_canonicalizeEdges adj.length E
  set C := canonicalizeEdges adj.length E
  have hmem_C : ∀ e ∈ C, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 < e.2 := fun ⟨u, v⟩ h => by
    obtain ⟨h1, h2, h3, _⟩ := (mem_canonicalizeEdges_iff adj.length E u v).mp h; exact ⟨h1, h2, h3⟩
  rw [nEdgeCoverCost_eq_sum]
  have hsum_aux : ∀ M : List (ℕ × ℕ), M.Nodup →
      (M.map fun e => symIntCostAt cost e.1 e.2).sum =
        ∑ e ∈ M.toFinset, symIntCostAt cost e.1 e.2 := by
    intro M; induction M with
    | nil => intro _; simp
    | cons a t ih =>
      intro hndM
      rw [List.nodup_cons] at hndM
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hndM.1), ih hndM.2]
  rw [hsum_aux C hnd]
  refine Finset.sum_bij (fun e he =>
      let h := hmem_C e (List.mem_toFinset.mp he)
      s(⟨e.1, h.1⟩, ⟨e.2, h.2.1⟩)) ?_ ?_ ?_ ?_
  · intro e he
    have h := hmem_C e (List.mem_toFinset.mp he)
    simp only [edgeListToSym2Finset, List.mem_toFinset, List.mem_filterMap]
    exact ⟨e, List.mem_toFinset.mp he, by simp [h.1, h.2.1]⟩
  · intro e₁ h1 e₂ h2 hEq
    have hm1 := hmem_C e₁ (List.mem_toFinset.mp h1)
    have hm2 := hmem_C e₂ (List.mem_toFinset.mp h2)
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext (congrArg Fin.val a) (congrArg Fin.val b)
    · have ha : e₁.1 = e₂.2 := congrArg Fin.val a
      have hb : e₁.2 = e₂.1 := congrArg Fin.val b
      omega
  · intro s hs
    simp only [edgeListToSym2Finset, List.mem_toFinset, List.mem_filterMap] at hs
    obtain ⟨e, heC, heS⟩ := hs
    split_ifs at heS with hlt
    cases Option.some.inj heS
    exact ⟨e, List.mem_toFinset.mpr heC, rfl⟩
  · intro e he; rfl

private lemma bestNeighborTable_eq (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) (v : Fin adj.length) :
    bestNeighborTable adj cost v.1 =
      (bestNeighborOpt (tableNEdgeCoverInst adj req cost) v).map Fin.val := by
  let inst := tableNEdgeCoverInst adj req cost
  have haux : ∀ (ws : List (Fin adj.length)) (acc : Option (Fin adj.length)),
      (ws.map Fin.val).foldl (bestNeighborStepTable (adj, cost, v.1)) (acc.map Fin.val) =
      (ws.foldl (fun acc w =>
        if inst.graph.Adj v w then
          match acc with
          | none => some w
          | some best => if inst.cost s(v, w) < inst.cost s(v, best) then some w else some best
        else acc) acc).map Fin.val := by
    intro ws
    induction ws with
    | nil => intro acc; rfl
    | cons w rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hstep : bestNeighborStepTable (adj, cost, v.1) (acc.map Fin.val) w.1 =
          (if inst.graph.Adj v w then
            match acc with
            | none => some w
            | some best => if inst.cost s(v, w) < inst.cost s(v, best) then some w else some best
          else acc).map Fin.val := by
        unfold bestNeighborStepTable
        by_cases hadj : inst.graph.Adj v w
        · have hsym := (symAdjAt_iff_adj adj v w).mpr hadj
          simp only [hadj, hsym, ↓reduceIte]
          cases acc with
          | none => rfl
          | some best =>
            simp only [Option.map_some, Option.elim_some]
            change (if inst.cost s(v, w) < inst.cost s(v, best) then some w.1 else some best.1) = _
            split_ifs <;> rfl
        · have hsym : symAdjAt adj v.1 w.1 = false :=
            Bool.eq_false_iff.mpr fun h => hadj ((symAdjAt_iff_adj adj v w).mp h)
          simp only [hadj, hsym, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]; exact ih _
  have hfinRange : (List.finRange adj.length).map Fin.val = List.range adj.length :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  unfold bestNeighborTable; simp only [bestNeighborOpt_eq]
  rw [← hfinRange]
  refine (haux (List.finRange adj.length) none).trans (congrArg (Option.map Fin.val) ?_)
  have hfc : ∀ (f₁ f₂ : Option (Fin adj.length) → Fin adj.length → Option (Fin adj.length)),
      (∀ a w, f₁ a w = f₂ a w) → ∀ (l : List (Fin adj.length)) a, l.foldl f₁ a = l.foldl f₂ a := by
    intro f₁ f₂ hf l; induction l with
    | nil => intro a; rfl
    | cons x t ih => intro a; simp only [List.foldl_cons, hf]; exact ih _
  refine hfc _ _ (fun a w => ?_) (List.finRange adj.length) none
  by_cases h : (tableSimpleGraph adj).Adj v w <;> simp only [inst, h, ↓reduceIte]
  cases a <;> rfl

private lemma minIncidentCostTable_eq (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) (v : Fin adj.length) :
    minIncidentCostTable adj cost v.1 =
      minIncidentCost (tableNEdgeCoverInst adj req cost) v := by
  unfold minIncidentCostTable; rw [minIncidentCost_eq]
  rw [bestNeighborTable_eq adj req cost v]
  cases bestNeighborOpt (tableNEdgeCoverInst adj req cost) v <;> rfl

private lemma edgeCoverMatchCost_symm_local (inst : NEdgeCoverInstance)
    [DecidableRel inst.graph.Adj] (L : List (Fin inst.n)) (a b : ℕ) :
    edgeCoverMatchCost inst L a b = edgeCoverMatchCost inst L b a :=
  edgeCoverMatchCost_symm inst L a b

private lemma edmondsMinWeightPerfectMatching_congr (m : ℕ) (c₁ c₂ : ℕ → ℕ → ℤ)
    (hc : ∀ u < m, ∀ v < m, c₁ u v = c₂ u v) :
    edmondsMinWeightPerfectMatching m c₁ = edmondsMinWeightPerfectMatching m c₂ := by
  have hmin : minCostEntry m c₁ = minCostEntry m c₂ := by
    simp only [minCostEntry_eq]
    have h1 : ∀ (us : List ℕ) (acc : ℤ), (∀ u ∈ us, u < m) →
        us.foldl (fun a u => (List.range m).foldl (fun a2 v => min a2 (c₁ u v)) a) acc =
        us.foldl (fun a u => (List.range m).foldl (fun a2 v => min a2 (c₂ u v)) a) acc := by
      intro us; induction us with
      | nil => intro acc _; rfl
      | cons u r ih =>
        intro acc hus; simp only [List.foldl_cons]
        have hin : ∀ (vs : List ℕ) (a : ℤ), (∀ v ∈ vs, v < m) →
            vs.foldl (fun a2 v => min a2 (c₁ u v)) a =
            vs.foldl (fun a2 v => min a2 (c₂ u v)) a := by
          intro vs; induction vs with
          | nil => intro a _; rfl
          | cons v rv ihv =>
            intro a hvs; simp only [List.foldl_cons]
            rw [hc u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self)]
            exact ihv _ (fun y hy => hvs y (List.mem_cons_of_mem v hy))
        rw [hin (List.range m) acc (fun v hv => List.mem_range.mp hv)]
        exact ih _ (fun x hx => hus x (List.mem_cons_of_mem u hx))
    exact h1 (List.range m) 0 (fun u hu => List.mem_range.mp hu)
  have hstep : ∀ (f₁ f₂ : ℕ → ℕ → ℤ) (s : EdmondsState),
      (∀ u < m, ∀ v < m, f₁ u v = f₂ u v) →
      edmondsPhaseStep m f₁ s = edmondsPhaseStep m f₂ s := by
    intro f₁ f₂ s hc'
    have hte : findTightEdge m f₁ s = findTightEdge m f₂ s := by
      simp only [findTightEdge_eq]
      have h1 : ∀ (us : List ℕ), (∀ u ∈ us, u < m) →
          us.findSome? (fun u =>
            let bu := s.top.getD u u
            if s.label.getD bu 0 == 1 then
              (List.range m).findSome? fun v =>
                let bv := s.top.getD v v; let lv := s.label.getD bv 0
                if bu != bv && (lv == 0 || lv == 1) &&
                    f₁ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none
            else none) =
          us.findSome? (fun u =>
            let bu := s.top.getD u u
            if s.label.getD bu 0 == 1 then
              (List.range m).findSome? fun v =>
                let bv := s.top.getD v v; let lv := s.label.getD bv 0
                if bu != bv && (lv == 0 || lv == 1) &&
                    f₂ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none
            else none) := by
        intro us; induction us with
        | nil => intro _; rfl
        | cons u r ih =>
          intro hus; simp only [List.findSome?_cons]
          have hin : ∀ (vs : List ℕ), (∀ v ∈ vs, v < m) →
              vs.findSome? (fun v =>
                let bv := s.top.getD v v; let lv := s.label.getD bv 0
                if s.top.getD u u != bv && (lv == 0 || lv == 1) &&
                    f₁ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none) =
              vs.findSome? (fun v =>
                let bv := s.top.getD v v; let lv := s.label.getD bv 0
                if s.top.getD u u != bv && (lv == 0 || lv == 1) &&
                    f₂ u v - s.y.getD u 0 - s.y.getD v 0 == 0 then some (u, v) else none) := by
            intro vs; induction vs with
            | nil => intro _; rfl
            | cons v rv ihv =>
              intro hvs; simp only [List.findSome?_cons]
              rw [hc' u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self),
                ihv (fun y hy => hvs y (List.mem_cons_of_mem v hy))]
          rw [hin (List.range m) (fun v hv => List.mem_range.mp hv),
            ih (fun x hx => hus x (List.mem_cons_of_mem u hx))]
      exact h1 (List.range m) (fun u hu => List.mem_range.mp hu)
    have hcd : computeDelta m f₁ s = computeDelta m f₂ s := by
      simp only [computeDelta_eq]
      let optMin : Option ℤ → Option ℤ → Option ℤ
        | none, x => x
        | x, none => x
        | some x, some y => some (min x y)
      have h1 : ∀ (us : List ℕ) (acc : Option ℤ), (∀ u ∈ us, u < m) →
          us.foldl (fun a u =>
            if s.label.getD (s.top.getD u u) 0 == 1 then
              (List.range m).foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := f₁ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMin a2 (some rc)
                  else if lv == 1 then optMin a2 (some (rc / 2)) else a2
                else a2) a
            else a) acc =
          us.foldl (fun a u =>
            if s.label.getD (s.top.getD u u) 0 == 1 then
              (List.range m).foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := f₂ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMin a2 (some rc)
                  else if lv == 1 then optMin a2 (some (rc / 2)) else a2
                else a2) a
            else a) acc := by
        intro us; induction us with
        | nil => intro acc _; rfl
        | cons u r ih =>
          intro acc hus; simp only [List.foldl_cons]
          have hin : ∀ (vs : List ℕ) (a : Option ℤ), (∀ v ∈ vs, v < m) →
              vs.foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := f₁ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMin a2 (some rc)
                  else if lv == 1 then optMin a2 (some (rc / 2)) else a2
                else a2) a =
              vs.foldl (fun a2 v =>
                let bu := s.top.getD u u; let bv := s.top.getD v v
                if bu != bv then
                  let lv := s.label.getD bv 0; let rc := f₂ u v - s.y.getD u 0 - s.y.getD v 0
                  if lv == 0 then optMin a2 (some rc)
                  else if lv == 1 then optMin a2 (some (rc / 2)) else a2
                else a2) a := by
            intro vs; induction vs with
            | nil => intro a _; rfl
            | cons v rv ihv =>
              intro a hvs; simp only [List.foldl_cons]
              rw [hc' u (hus u List.mem_cons_self) v (hvs v List.mem_cons_self)]
              exact ihv _ (fun y hy => hvs y (List.mem_cons_of_mem v hy))
          rw [hin (List.range m) acc (fun v hv => List.mem_range.mp hv)]
          exact ih _ (fun x hx => hus x (List.mem_cons_of_mem u hx))
      exact congrArg (fun dEdges =>
        (List.range s.blossoms.length).foldl (fun acc idx =>
          let bId := m + idx
          if isTopBlossom m s bId && (s.label.getD bId 0 == 2) then
            optMin acc (some ((s.blossoms.getD idx defaultBlossom).dual / 2))
          else acc) dEdges)
        (h1 (List.range m) none (fun u hu => List.mem_range.mp hu))
    simp only [edmondsPhaseStep_eq]; rw [hte, hcd]
  have hph : ∀ s,
      edmondsPhase m (fun u v => 2 * (c₁ u v - minCostEntry m c₁)) s =
      edmondsPhase m (fun u v => 2 * (c₂ u v - minCostEntry m c₂)) s := by
    intro s; simp only [edmondsPhase_eq]
    have hit : ∀ k x,
        (edmondsPhaseStep m (fun u v => 2 * (c₁ u v - minCostEntry m c₁)))^[k] x =
        (edmondsPhaseStep m (fun u v => 2 * (c₂ u v - minCostEntry m c₂)))^[k] x := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hstep _ _ _ fun u hu v hv => by rw [hc u hu v hv, hmin]
    exact hit _ _
  have hsol : ∀ k x,
      (edmondsPhase m (fun u v => 2 * (c₁ u v - minCostEntry m c₁)))^[k] x =
      (edmondsPhase m (fun u v => 2 * (c₂ u v - minCostEntry m c₂)))^[k] x := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hph]
  exact congrArg EdmondsState.mate (hsol _ _)

/-- Exact 1:1 correspondence between `solveNEdgeCoverTable` and `solveNEdgeCover`. -/
theorem solveNEdgeCoverTable_eq (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) :
    (solveNEdgeCoverTable adj req cost).map (edgeListToSym2Finset adj.length) =
      solveNEdgeCover (tableNEdgeCoverInst adj req cost) := by
  let inst := tableNEdgeCoverInst adj req cost
  have hneg_eq : edgeListToSym2Finset adj.length (negEdgesTable adj cost) = negEdges inst := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    simp only [edgeListToSym2Finset, negEdgesTable, negEdges_eq, List.mem_toFinset,
      List.mem_filterMap,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨a', ha', b', ⟨hb', ⟨hab, hadj⟩, hcost⟩, hEq⟩, hsome⟩
      cases hEq; simp only [ha', hb', and_self, ↓reduceDIte, Option.some.injEq] at hsome
      have hadj' : inst.graph.Adj ⟨a, ha'⟩ ⟨b, hb'⟩ :=
        (symAdjAt_iff_adj adj ⟨a, ha'⟩ ⟨b, hb'⟩).mp hadj
      rw [Sym2.eq_iff] at hsome
      rcases hsome with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj', hcost⟩
      · exact ⟨hadj'.symm, by
          change symIntCostAt cost b a ≤ 0
          simpa [symIntCostAt, min_comm, max_comm] using hcost⟩
    · rintro ⟨hadj, hcost⟩
      have hne : u.1 ≠ v.1 := fun h => inst.graph.ne_of_adj hadj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u.1, v.1), ⟨u.1, u.2, v.1, ⟨v.2, ⟨hlt, (symAdjAt_iff_adj adj u v).mpr hadj⟩,
          hcost⟩, rfl⟩, by simp [u.2, v.2]⟩
      · refine ⟨(v.1, u.1), ⟨v.1, v.2, u.1, ⟨u.2, ⟨hgt, (symAdjAt_iff_adj adj v u).mpr hadj.symm⟩,
          by
            change intCostAt cost (min v.1 u.1) (max v.1 u.1) ≤ 0
            rw [min_comm, max_comm]; exact hcost⟩, rfl⟩,
          by simp [u.2, v.2, Sym2.eq_swap]⟩
  have hfinRange : (List.finRange adj.length).map Fin.val = List.range adj.length :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have hrem_eq : remReqTable adj req cost = (remReq inst).map Fin.val := by
    unfold remReqTable; rw [remReq_eq]
    rw [← hfinRange, List.filter_map]
    congr 1
    refine List.filter_congr fun v _ => ?_
    have hcov_iff : ((negEdgesTable adj cost).any fun e => e.1 == v.1 || e.2 == v.1) = true ↔
        ∃ e ∈ negEdges inst, v ∈ e := by
      rw [← hneg_eq]
      simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, edgeListToSym2Finset,
        List.mem_toFinset, List.mem_filterMap]
      constructor
      · rintro ⟨e, he, hv⟩
        have hlt : e.1 < adj.length ∧ e.2 < adj.length := by
          simp only [negEdgesTable, List.mem_flatMap, List.mem_range, List.mem_map,
            List.mem_filter] at he
          obtain ⟨a, ha, b, ⟨hb, _⟩, hEq⟩ := he; cases hEq; exact ⟨ha, hb⟩
        refine ⟨s(⟨e.1, hlt.1⟩, ⟨e.2, hlt.2⟩), ⟨e, he, by simp [hlt.1, hlt.2]⟩, ?_⟩
        rw [Sym2.mem_iff]
        rcases hv with h1 | h2
        · exact Or.inl (Fin.ext h1.symm)
        · exact Or.inr (Fin.ext h2.symm)
      · rintro ⟨s, ⟨e, he, hs⟩, hvs⟩
        split_ifs at hs with hlt
        cases Option.some.inj hs
        rw [Sym2.mem_iff] at hvs
        refine ⟨e, he, ?_⟩
        rcases hvs with h1 | h2
        · exact Or.inl (congrArg Fin.val h1).symm
        · exact Or.inr (congrArg Fin.val h2).symm
    simp only [Function.comp_apply]
    have h1eq : req.getD v.1 false = decide (v ∈ inst.req) := by
      simp [inst, tableNEdgeCoverInst]
    have h2eq : ((negEdgesTable adj cost).any fun e => e.1 == v.1 || e.2 == v.1) =
        decide (∃ e ∈ negEdges inst, v ∈ e) := by
      cases h : (negEdgesTable adj cost).any fun e => e.1 == v.1 || e.2 == v.1
      · symm; exact decide_eq_false fun hex => by rw [hcov_iff.mpr hex] at h; cases h
      · symm; exact decide_eq_true (hcov_iff.mp h)
    rw [h1eq, h2eq]
  have hall_eq : ((remReqTable adj req cost).all fun v => (bestNeighborTable adj cost v).isSome) =
      ((remReq inst).all fun v => (bestNeighborOpt inst v).isSome) := by
    rw [hrem_eq]
    induction remReq inst with
    | nil => rfl
    | cons v t ih =>
      simp only [List.map_cons, List.all_cons, bestNeighborTable_eq adj req cost v,
        Option.isSome_map, ih, inst]
  have hmin_eq : ∀ v : Fin adj.length, minIncidentCostTable adj cost v.1 = minIncidentCost inst v :=
    minIncidentCostTable_eq adj req cost
  change (solveNEdgeCoverTable adj req cost).map (edgeListToSym2Finset adj.length) =
    solveNEdgeCover inst
  unfold solveNEdgeCoverTable; simp only [solveNEdgeCover_eq]
  cases hall : ((remReq inst).all fun v => (bestNeighborOpt inst v).isSome) with
  | false =>
    have hall' : ((remReqTable adj req cost).all fun v => (bestNeighborTable adj cost v).isSome) =
        false := hall_eq.trans hall
    simp only [hall', Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | true =>
    have hall' : ((remReqTable adj req cost).all fun v => (bestNeighborTable adj cost v).isSome) =
        true := hall_eq.trans hall
    simp only [hall', ↓reduceIte]
    have hlen : (remReqTable adj req cost).length = (remReq inst).length := by
      rw [hrem_eq, List.length_map]
    by_cases hk0 : (remReq inst).length = 0
    · have hk0' : ((remReqTable adj req cost).length == 0) = true := beq_iff_eq.mpr (by omega)
      simp only [hk0, hk0', ↓reduceIte, Option.map_some, hneg_eq]
    · have hk0' : ((remReqTable adj req cost).length == 0) = false := beq_false_of_ne (by omega)
      simp only [hk0, hk0', Bool.false_eq_true, ↓reduceIte, Option.map_some]
      -- Match cost table agrees with `edgeCoverMatchCost inst (remReq inst)` on `0 ≤ a, b < 2 * k`:
      set L := remReq inst
      set k := L.length
      set Mtab := edgeCoverMatchCostTable adj cost (remReqTable adj req cost)
      have hMlen : Mtab.length = 2 * k := by simp [Mtab, edgeCoverMatchCostTable, hlen, k, L]
      have hM_at : ∀ a < 2 * k, ∀ b < 2 * k,
          intCostAt Mtab a b = edgeCoverMatchCost inst L a b := by
        intro a ha b hb
        have hLk : L.length = k := rfl
        simp only [Mtab, edgeCoverMatchCostTable, intCostAt_eq, hlen,
          getD_map_range _ _ _ _ ha, getD_map_range _ _ _ _ hb]
        rw [edgeCoverMatchCost_eq]
        rw [hLk]
        have hLget : ∀ (i : ℕ) (hi : i < k),
            (remReqTable adj req cost).getD i 0 = (L[i]'(by omega)).1 := by
          intro i hi
          rw [hrem_eq, getD_eq_getElem_of_lt _ _ _ (by simp [hLk, hi]), List.getElem_map]
        have hsum_eq :
            ((remReqTable adj req cost).map fun v => minIncidentCostTable adj cost v).sum =
            ((List.range k).map fun i =>
              match L[i]? with | some v => minIncidentCost inst v | none => 0).sum := by
          rw [hrem_eq, List.map_map]
          refine congrArg List.sum (List.ext_getElem (by simp [hLk]) fun i h1 h2 => ?_)
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
          rw [List.getElem?_eq_getElem (by simpa using h1)]
          exact hmin_eq _
        by_cases hab : a = b
        · simp [hab]
        · have habf : (a == b) = false := beq_false_of_ne hab
          simp only [hab, habf, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : a < k ∧ b < k
          · have haL : a < L.length := by omega
            have hbL : b < L.length := by omega
            simp only [h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte, and_self,
              List.getElem?_eq_getElem haL, List.getElem?_eq_getElem hbL,
              hLget a h1.1, hLget b h1.2, hmin_eq]
            by_cases hadj : inst.graph.Adj (L[a]'haL) (L[b]'hbL)
            · simp [hadj, (symAdjAt_iff_adj adj _ _).mpr hadj]; rfl
            · have hf : symAdjAt adj (L[a]'haL).1 (L[b]'hbL).1 = false :=
                Bool.eq_false_iff.mpr fun h => hadj ((symAdjAt_iff_adj adj _ _).mp h)
              simp [hadj, hf]
          · have h1f : (decide (a < k) && decide (b < k)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              tauto
            simp only [h1, h1f, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : k ≤ a ∧ k ≤ b
            · have ha' : a - k < k := by omega
              have hb' : b - k < k := by omega
              have haL' : a - k < L.length := by omega
              have hbL' : b - k < L.length := by omega
              simp only [h2.1, h2.2, ha, hb, decide_true, Bool.and_self, ↓reduceIte, and_self,
                List.getElem?_eq_getElem haL', List.getElem?_eq_getElem hbL',
                hLget (a - k) ha', hLget (b - k) hb', hmin_eq]
              by_cases hadj : inst.graph.Adj (L[a - k]'haL') (L[b - k]'hbL')
              · simp [hadj, (symAdjAt_iff_adj adj _ _).mpr hadj]; rfl
              · have hf : symAdjAt adj (L[a - k]'haL').1 (L[b - k]'hbL').1 = false :=
                  Bool.eq_false_iff.mpr fun h => hadj ((symAdjAt_iff_adj adj _ _).mp h)
                simp [hadj, hf]
            · have h2f : (decide (k ≤ a) && decide (k ≤ b)) = false := by
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                tauto
              have h2' : ¬(k ≤ a ∧ a < 2 * k ∧ k ≤ b ∧ b < 2 * k) := by omega
              simp only [h2', h2f, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (a < k ∧ b = k + a) ∨ (b < k ∧ a = k + b)
              · have h3t : ((decide (a < k) && (b == k + a)) || (decide (b < k) && (a == k + b))) =
                    true := by
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                  exact h3
                have hmin : min a b < k := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                have hminL : min a b < L.length := by omega
                simp only [h3, h3t, ↓reduceIte, List.getElem?_eq_getElem hminL,
                  hLget (min a b) hmin, hmin_eq]
              · have h3f : ((decide (a < k) && (b == k + a)) || (decide (b < k) && (a == k + b))) =
                    false := by
                  rw [Bool.eq_false_iff]; intro h
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                  exact h3 h
                simp only [h3, h3f, Bool.false_eq_true, ↓reduceIte, hsum_eq]
                congr 2
      have hmate_eq : edmondsMinWeightPerfectMatchingTable Mtab =
          edmondsMinWeightPerfectMatching (2 * k) (edgeCoverMatchCost inst L) := by
        rw [edmondsMinWeightPerfectMatchingTable_eq Mtab ⟨k, by omega⟩ (fun a ha b hb => by
          rw [hM_at a (by omega) b (by omega), hM_at b (by omega) a (by omega)]
          exact edgeCoverMatchCost_symm_local inst L a b), hMlen]
        exact edmondsMinWeightPerfectMatching_congr (2 * k) (intCostAt Mtab)
          (edgeCoverMatchCost inst L) hM_at
      set mate := edmondsMinWeightPerfectMatching (2 * k) (edgeCoverMatchCost inst L)
      have hdec_eq : ∀ offset : ℕ,
          edgeListToSym2Finset adj.length
            (decodeHalfCoverTable adj cost (remReqTable adj req cost) mate offset) =
          decodeHalfCover inst L mate offset := by
        intro offset
        have hdecAt : ∀ i < k,
            (decodeEdgeAtTable adj cost (remReqTable adj req cost) mate offset i).bind
              (fun e => if h : e.1 < adj.length ∧ e.2 < adj.length
                then some s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none) =
            decodeEdgeAt inst L mate offset i := by
          intro i hi
          unfold decodeEdgeAtTable; rw [decodeEdgeAt_eq]
          have hLu : (remReqTable adj req cost).getD i 0 = (L[i]'hi).1 := by
            rw [hrem_eq, getD_eq_getElem_of_lt _ _ _ (by simp [k, hi]), List.getElem_map]
          rw [hLu, List.getElem?_eq_getElem hi, hlen]
          have hfb_eq : ((bestNeighborTable adj cost (L[i]'hi).1).map fun w =>
              (min (L[i]'hi).1 w, max (L[i]'hi).1 w)).bind
                (fun e => if h : e.1 < adj.length ∧ e.2 < adj.length
                  then some s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none) =
              (bestNeighborOpt inst (L[i]'hi)).map fun w => s(L[i]'hi, w) := by
            rw [bestNeighborTable_eq adj req cost (L[i]'hi)]
            cases hbn : bestNeighborOpt inst (L[i]'hi) with
            | none => rfl
            | some w =>
              simp only [Option.map_some, Option.bind_some]
              have hlt : min (L[i]'hi).1 w.1 < adj.length ∧ max (L[i]'hi).1 w.1 < adj.length :=
                ⟨lt_of_le_of_lt (min_le_left _ _) (L[i]'hi).2, max_lt (L[i]'hi).2 w.2⟩
              rw [dite_eq_left hlt]
              refine congrArg some ?_
              by_cases hle : (L[i]'hi).1 ≤ w.1
              · have h1 : (⟨min (L[i]'hi).1 w.1, hlt.1⟩ : Fin adj.length) = L[i]'hi :=
                  Fin.ext (min_eq_left hle)
                have h2 : (⟨max (L[i]'hi).1 w.1, hlt.2⟩ : Fin adj.length) = w :=
                  Fin.ext (max_eq_right hle)
                rw [h1, h2]
              · have h1 : (⟨min (L[i]'hi).1 w.1, hlt.1⟩ : Fin adj.length) = w :=
                  Fin.ext (min_eq_right (le_of_not_ge hle))
                have h2 : (⟨max (L[i]'hi).1 w.1, hlt.2⟩ : Fin adj.length) = L[i]'hi :=
                  Fin.ext (max_eq_left (le_of_not_ge hle))
                rw [h1, h2]; exact Sym2.eq_swap
          cases hm : mate.getD (offset + i) none with
          | none => exact hfb_eq
          | some b =>
            simp only [Option.elim_some]
            have hLk : L.length = k := rfl
            rw [hLk]
            by_cases hb : offset ≤ b ∧ b < offset + k
            · have hbi : b - offset < k := by omega
              have hbiL : b - offset < L.length := by omega
              have hLv : (remReqTable adj req cost).getD (b - offset) 0 =
                (L[b - offset]'hbiL).1 := by
                rw [hrem_eq, getD_eq_getElem_of_lt _ _ _ (by simp [hLk, hbi]), List.getElem_map]
              simp only [hb.1, hb.2, decide_true, Bool.and_self, ↓reduceIte, and_self,
                List.getElem?_eq_getElem hbiL, hLv, hmin_eq]
              by_cases hc2 : inst.graph.Adj (L[i]'hi) (L[b - offset]'hbiL) ∧
                  inst.cost s(L[i]'hi, L[b - offset]'hbiL) ≤
                    minIncidentCost inst (L[i]'hi) + minIncidentCost inst (L[b - offset]'hbiL)
              · have hct : (symAdjAt adj (L[i]'hi).1 (L[b - offset]'hbiL).1 &&
                    decide (symIntCostAt cost (L[i]'hi).1 (L[b - offset]'hbiL).1 ≤
                      minIncidentCost inst (L[i]'hi) + minIncidentCost inst (L[b - offset]'hbiL))) =
                    true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨(symAdjAt_iff_adj adj _ _).mpr hc2.1, hc2.2⟩
                simp only [hc2, hct, ↓reduceIte, Option.bind_some]
                have hlt : min (L[i]'hi).1 (L[b - offset]'hbiL).1 < adj.length ∧
                    max (L[i]'hi).1 (L[b - offset]'hbiL).1 < adj.length :=
                  ⟨lt_of_le_of_lt (min_le_left _ _) (L[i]'hi).2,
                   max_lt (L[i]'hi).2 (L[b - offset]'hbiL).2⟩
                rw [dite_eq_left hlt]
                refine congrArg some ?_
                by_cases hle : (L[i]'hi).1 ≤ (L[b - offset]'hbiL).1
                · have h1 : (⟨min (L[i]'hi).1 (L[b - offset]'hbiL).1, hlt.1⟩ : Fin adj.length) =
                      L[i]'hi := Fin.ext (min_eq_left hle)
                  have h2 : (⟨max (L[i]'hi).1 (L[b - offset]'hbiL).1, hlt.2⟩ : Fin adj.length) =
                      L[b - offset]'hbiL := Fin.ext (max_eq_right hle)
                  rw [h1, h2]
                · have h1 : (⟨min (L[i]'hi).1 (L[b - offset]'hbiL).1, hlt.1⟩ : Fin adj.length) =
                      L[b - offset]'hbiL := Fin.ext (min_eq_right (le_of_not_ge hle))
                  have h2 : (⟨max (L[i]'hi).1 (L[b - offset]'hbiL).1, hlt.2⟩ : Fin adj.length) =
                      L[i]'hi := Fin.ext (max_eq_left (le_of_not_ge hle))
                  rw [h1, h2]; exact Sym2.eq_swap
              · have hcf : (symAdjAt adj (L[i]'hi).1 (L[b - offset]'hbiL).1 &&
                    decide (symIntCostAt cost (L[i]'hi).1 (L[b - offset]'hbiL).1 ≤
                      minIncidentCost inst (L[i]'hi) + minIncidentCost inst (L[b - offset]'hbiL))) =
                    false := by
                  rw [Bool.eq_false_iff]; intro h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  exact hc2 ⟨(symAdjAt_iff_adj adj _ _).mp h.1, h.2⟩
                simp only [hc2, hcf, Bool.false_eq_true, ↓reduceIte]
                exact hfb_eq
            · have hbf : (decide (offset ≤ b) && decide (b < offset + k)) = false := by
                rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
                tauto
              simp only [hb, hbf, Bool.false_eq_true, ↓reduceIte]
              exact hfb_eq
        -- Now prove `edgeListToSym2Finset (canonicalizeEdges _ raw) = decodeHalfCover`:
        ext s
        refine Sym2.ind (fun u v => ?_) s
        simp only [decodeHalfCoverTable, decodeHalfCover_eq, edgeListToSym2Finset,
          List.mem_toFinset,
          List.mem_filterMap, List.mem_range, hlen]
        constructor
        · rintro ⟨⟨a, b⟩, hcan, hs⟩
          obtain ⟨ha, hb, hab, e, he, hpair⟩ := (mem_canonicalizeEdges_iff adj.length _ a b).mp hcan
          simp only [ha, hb, and_self, ↓reduceDIte, Option.some.injEq] at hs
          obtain ⟨i, hi, hei⟩ := List.mem_filterMap.mp he
          have hi_lt : i < k := List.mem_range.mp hi
          refine ⟨i, hi_lt, ?_⟩
          rw [← hdecAt i hi_lt, hei, Option.bind_some]
          have hlt : e.1 < adj.length ∧ e.2 < adj.length := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by omega, by omega⟩
          simp only [hlt.1, hlt.2, and_self, ↓reduceDIte, ← hs, Option.some.injEq, Sym2.eq_iff,
            Fin.ext_iff]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro ⟨i, hi, hdec⟩
          have h1 := hdecAt i hi; rw [hdec] at h1
          cases hei : decodeEdgeAtTable adj cost (remReqTable adj req cost) mate offset i with
          | none => rw [hei] at h1; cases h1
          | some e =>
            rw [hei, Option.bind_some] at h1
            split_ifs at h1 with hlt
            have heq := Option.some.inj h1
            have hne : u.1 ≠ v.1 := by
              rw [decodeEdgeAt_eq] at hdec
              rw [List.getElem?_eq_getElem hi] at hdec; dsimp only at hdec
              have hfb_ne : ∀ w, bestNeighborOpt inst (L[i]'hi) = some w →
                s(L[i]'hi, w) = s(u, v) →
                  u.1 ≠ v.1 := fun w hw hs' => by
                have ha := ((bestNeighborOpt_spec inst (L[i]'hi)).2 w hw).1
                have := inst.graph.ne_of_adj ha
                rw [Sym2.eq_iff] at hs'
                rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl,
                  rfl⟩ <;> [exact Fin.val_ne_of_ne this; exact Fin.val_ne_of_ne this.symm]
              cases hm : mate.getD (offset + i) none with
              | none =>
                rw [hm] at hdec; dsimp only at hdec
                cases hbn : bestNeighborOpt inst (L[i]'hi) with
                | none => rw [hbn] at hdec; cases hdec
                | some w => rw [hbn] at hdec; exact hfb_ne w hbn (Option.some.inj hdec)
              | some b =>
                rw [hm] at hdec; dsimp only at hdec
                split_ifs at hdec with h1'
                · cases hLb : L[b - offset]? with
                  | none =>
                    rw [hLb] at hdec; dsimp only at hdec
                    cases hbn : bestNeighborOpt inst (L[i]'hi) with
                    | none => rw [hbn] at hdec; cases hdec
                    | some w => rw [hbn] at hdec; exact hfb_ne w hbn (Option.some.inj hdec)
                  | some w =>
                    rw [hLb] at hdec; dsimp only at hdec
                    split_ifs at hdec with h2'
                    · have := inst.graph.ne_of_adj h2'.1
                      have hs' := Option.some.inj hdec
                      rw [Sym2.eq_iff] at hs'
                      rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                        [exact Fin.val_ne_of_ne this; exact Fin.val_ne_of_ne this.symm]
                    · cases hbn : bestNeighborOpt inst (L[i]'hi) with
                      | none => rw [hbn] at hdec; cases hdec
                      | some w' => rw [hbn] at hdec; exact hfb_ne w' hbn (Option.some.inj hdec)
                · cases hbn : bestNeighborOpt inst (L[i]'hi) with
                  | none => rw [hbn] at hdec; cases hdec
                  | some w' => rw [hbn] at hdec; exact hfb_ne w' hbn (Option.some.inj hdec)
            have heMem : e ∈ (List.range k).filterMap
                (decodeEdgeAtTable adj cost (remReqTable adj req cost) mate offset) :=
              List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, hei⟩
            rw [Sym2.eq_iff] at heq
            rcases lt_or_gt_of_ne hne with huv | hvu
            · refine ⟨(u.1, v.1), (mem_canonicalizeEdges_iff adj.length _ u.1 v.1).mpr
                ⟨u.2, v.2, huv, e, heMem, ?_⟩, by simp [u.2, v.2]⟩
              rcases heq with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inl ⟨congrArg Fin.val a, congrArg Fin.val b⟩
              · exact Or.inr ⟨congrArg Fin.val a, congrArg Fin.val b⟩
            · refine ⟨(v.1, u.1), (mem_canonicalizeEdges_iff adj.length _ v.1 u.1).mpr
                ⟨v.2, u.2, hvu, e, heMem, ?_⟩, by simp [u.2, v.2, Sym2.eq_swap]⟩
              rcases heq with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inr ⟨congrArg Fin.val a, congrArg Fin.val b⟩
              · exact Or.inl ⟨congrArg Fin.val a, congrArg Fin.val b⟩
      rw [hmate_eq, hlen]
      have hcL_eq : ((decodeHalfCoverTable adj cost (remReqTable adj req cost) mate 0).map
          fun e => symIntCostAt cost e.1 e.2).sum =
          nEdgeCoverCost inst (edgeListToSym2Finset adj.length
            (decodeHalfCoverTable adj cost (remReqTable adj req cost) mate 0)) :=
        canonicalizeEdges_cost_eq adj req cost _
      have hcR_eq : ((decodeHalfCoverTable adj cost (remReqTable adj req cost) mate k).map
          fun e => symIntCostAt cost e.1 e.2).sum =
          nEdgeCoverCost inst (edgeListToSym2Finset adj.length
            (decodeHalfCoverTable adj cost (remReqTable adj req cost) mate k)) :=
        canonicalizeEdges_cost_eq adj req cost _
      rw [hdec_eq 0] at hcL_eq
      rw [hdec_eq k] at hcR_eq
      refine congrArg some ?_
      rw [hcL_eq, hcR_eq]
      -- Canonicalizing `A ++ B` corresponds to `edgeListToSym2Finset A ∪ edgeListToSym2Finset B`:
      have hcan_union : ∀ (A B : List (ℕ × ℕ)),
          (∀ e ∈ A, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) →
          (∀ e ∈ B, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) →
          edgeListToSym2Finset adj.length (canonicalizeEdges adj.length (A ++ B)) =
            edgeListToSym2Finset adj.length A ∪ edgeListToSym2Finset adj.length B := by
        intro A B hA hB
        ext s; refine Sym2.ind (fun u v => ?_) s
        simp only [edgeListToSym2Finset, Finset.mem_union, List.mem_toFinset, List.mem_filterMap]
        constructor
        · rintro ⟨⟨a, b⟩, hcan, hs⟩
          obtain ⟨ha, hb, _, e, he, hp⟩ :=
            (mem_canonicalizeEdges_iff adj.length (A ++ B) a b).mp hcan
          simp only [ha, hb, and_self, ↓reduceDIte, Option.some.injEq] at hs
          rcases List.mem_append.mp he with heA | heB
          · left; have h1 := hA e heA
            refine ⟨e, heA, ?_⟩
            simp only [h1.1, h1.2.1, and_self, ↓reduceDIte, Option.some.injEq, ← hs, Sym2.eq_iff,
              Fin.ext_iff]
            exact hp
          · right; have h1 := hB e heB
            refine ⟨e, heB, ?_⟩
            simp only [h1.1, h1.2.1, and_self, ↓reduceDIte, Option.some.injEq, ← hs, Sym2.eq_iff,
              Fin.ext_iff]
            exact hp
        · rintro (⟨e, he, hs⟩ | ⟨e, he, hs⟩)
          · have h1 := hA e he; have hene := h1.2.2
            simp only [h1.1, h1.2.1, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
              Fin.ext_iff] at hs
            have hne : u.1 ≠ v.1 := by rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
            rcases lt_or_gt_of_ne hne with huv | hvu
            · refine ⟨(u.1, v.1), (mem_canonicalizeEdges_iff adj.length (A ++ B) u.1 v.1).mpr
                ⟨u.2, v.2, huv, e, List.mem_append_left _ he, ?_⟩, by simp [u.2, v.2]⟩
              exact hs
            · refine ⟨(v.1, u.1), (mem_canonicalizeEdges_iff adj.length (A ++ B) v.1 u.1).mpr
                ⟨v.2, u.2, hvu, e, List.mem_append_left _ he, ?_⟩, ?_⟩
              · rcases hs with ⟨a, b⟩ | ⟨a, b⟩
                · exact Or.inr ⟨a, b⟩
                · exact Or.inl ⟨a, b⟩
              · rw [dite_eq_left ⟨v.2, u.2⟩]; exact congrArg some Sym2.eq_swap
          · have h1 := hB e he; have hene := h1.2.2
            simp only [h1.1, h1.2.1, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
              Fin.ext_iff] at hs
            have hne : u.1 ≠ v.1 := by rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
            rcases lt_or_gt_of_ne hne with huv | hvu
            · refine ⟨(u.1, v.1), (mem_canonicalizeEdges_iff adj.length (A ++ B) u.1 v.1).mpr
                ⟨u.2, v.2, huv, e, List.mem_append_right _ he, ?_⟩, by simp [u.2, v.2]⟩
              exact hs
            · refine ⟨(v.1, u.1), (mem_canonicalizeEdges_iff adj.length (A ++ B) v.1 u.1).mpr
                ⟨v.2, u.2, hvu, e, List.mem_append_right _ he, ?_⟩, ?_⟩
              · rcases hs with ⟨a, b⟩ | ⟨a, b⟩
                · exact Or.inr ⟨a, b⟩
                · exact Or.inl ⟨a, b⟩
              · rw [dite_eq_left ⟨v.2, u.2⟩]; exact congrArg some Sym2.eq_swap
      have hneg_dom : ∀ e ∈ negEdgesTable adj cost, e.1 < adj.length ∧ e.2 < adj.length ∧
        e.1 ≠ e.2 := by
        intro ⟨a, b⟩ h
        simp only [negEdgesTable, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨x, hx, y, ⟨hy, ⟨hxy, _⟩, _⟩, hEq⟩ := h; cases hEq; exact ⟨hx, hy, by omega⟩
      have hdec_dom : ∀ off, ∀ e ∈ decodeHalfCoverTable adj cost (remReqTable adj req cost)
          mate off, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := fun off ⟨a, b⟩ h => by
        obtain ⟨h1, h2, h3, _⟩ := (mem_canonicalizeEdges_iff adj.length _ a b).mp h
        exact ⟨h1, h2, by omega⟩
      split_ifs
      · rw [hcan_union _ _ hneg_dom (hdec_dom 0), hneg_eq, hdec_eq 0]
      · rw [hcan_union _ _ hneg_dom (hdec_dom k), hneg_eq, hdec_eq k]


end Papers.arxiv_2311_17010
