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

public import Papers.arxiv_2311_17010.PolyTimeReduction
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Correspondence for Polynomial-Time Degree Reduction (`Lemma~\ref{lem:reducedegrees}`)

Proves exact 1:1 equivalence between the polynomial-time table-level degree-reduction algorithms in
`PolyTimeReduction` (`computePartialCoverTable`, `reducedInstanceTable`, `liftReducedCoverTable`)
and the graph-theoretic definitions in `DegreeReductionAux` / `DegreeReduction`, yielding the
polynomial-time certified statement `lemma_reducedegrees_polyTime`.

## Main definitions

* `Papers.arxiv_2311_17010.tableObstructionInst`: constructs an `ObstructionCoverInstance 4`
  from table inputs `(adj, links, cost)` with `4 ≤ adj.length` and no `5`-obstruction.

## Main results

* `Papers.arxiv_2311_17010.computePartialCoverTable_eq`: exact 1:1 equivalence between
  `computePartialCoverTable` and `computePartialCover`.
* `Papers.arxiv_2311_17010.reducedInstanceTable_spec`: exact correspondence between
  `reducedInstanceTable` and `reducedInstance`.
* `Papers.arxiv_2311_17010.liftReducedCoverTable_eq`: exact 1:1 equivalence between
  `liftReducedCoverTable` and `liftReducedCover`.
* `Papers.arxiv_2311_17010.lemma_reducedegrees_polyTime`: combined polynomial-time certificate
  and mathematical specification of `Lemma~\ref{lem:reducedegrees}` (`main.tex:235-239`).
-/

public section

namespace Papers.arxiv_2311_17010

open Cslib.Algorithms.Lean.Euler Turing.MultiTapeTM ComputableInPolyTime

/-! ### Table-to-Instance Bridge and `canonicalizeEdges` Helpers -/

private lemma cAdj_symm (adj : List (List Bool)) (u v : ℕ) :
    cAdj adj u v = cAdj adj v u := by
  by_cases h : u = v <;> simp [cAdj_eq, h, Ne.symm, Bool.or_comm]

private lemma tabLink_symm (adj links : List (List Bool)) (u v : ℕ) :
    tabLink adj links u v = tabLink adj links v u := by
  simp only [tabLink_eq]
  rw [cAdj_symm adj u v, cAdj_symm links u v]

/-- Construct an `ObstructionCoverInstance 4` from adjacency table `adj`, link table `links`, and
natural-number cost table `cost` satisfying `4 ≤ adj.length` and having no `5`-obstruction. -/
abbrev tableObstructionInst (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    ObstructionCoverInstance 4 where
  n := adj.length
  hd := hd
  graph := tableSimpleGraph adj
  no_larger_obstruction := hno5
  links := (tableSimpleGraph adj).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v : Fin adj.length => tabLink adj links u.1 v.1,
      fun u v => by dsimp only; exact tabLink_symm adj links u.1 v.1⟩ e = true
  links_subset_edges := fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  cost := Sym2.lift ⟨fun u v => symNatCostAt cost u.1 v.1,
    fun u v => by dsimp only [symNatCostAt_eq]; rw [min_comm, max_comm]⟩

/-- Membership characterization of `links` in `tableObstructionInst`. -/
theorem mem_tableObstructionInst_links_iff (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (u v : Fin adj.length) :
    s(u, v) ∈ (tableObstructionInst adj links cost hd hno5).links ↔
      tabLink adj links u.1 v.1 = true := by
  simp only [tableObstructionInst, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    change (tableSimpleGraph adj).Adj u v
    rw [← cAdj_iff]
    exact (Bool.and_eq_true _ _ |>.mp h).1

/-- Cost lookup in `tableObstructionInst`. -/
theorem tableObstructionInst_cost_mk (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (u v : Fin adj.length) :
    (tableObstructionInst adj links cost hd hno5).cost s(u, v) = symNatCostAt cost u.1 v.1 :=
  rfl

private lemma mem_canonicalizeEdges_iff' (n : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) :
    (a, b) ∈ canonicalizeEdges n E ↔
      a < n ∧ b < n ∧ a < b ∧ ∃ e ∈ E, (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
  simp only [canonicalizeEdges_eq, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv, e, he, hp⟩, hEq⟩
    cases hEq
    exact ⟨hu, hv, huv, e, he, hp⟩
  · rintro ⟨ha, hb, hab, e, he, hp⟩
    exact ⟨a, ha, b, ⟨hb, hab, e, he, hp⟩, rfl⟩

private lemma nodup_canonicalizeEdges (n : ℕ) (E : List (ℕ × ℕ)) :
    (canonicalizeEdges n E).Nodup := by
  simp only [canonicalizeEdges_eq]
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun x y h => (Prod.mk.inj h).2)
  · refine List.nodup_range.imp_of_mem fun {u v} _ _ huv =>
      List.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, h1⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact huv (congrArg Prod.fst (h1.trans h2.symm))

private lemma edgeListToSym2Finset_canonicalize (n : ℕ) (E : List (ℕ × ℕ))
    (hdom : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    edgeListToSym2Finset n (canonicalizeEdges n E) = edgeListToSym2Finset n E := by
  ext s
  refine Sym2.ind (fun u v => ?_) s
  simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hcan, hs⟩
    obtain ⟨ha, hb, _, e, he, hp⟩ := (mem_canonicalizeEdges_iff' n E a b).mp hcan
    simp only [ha, hb, and_self, ↓reduceDIte, Option.some.injEq] at hs
    have hd := hdom e he
    refine ⟨e, he, ?_⟩
    simp only [hd.1, hd.2.1, and_self, ↓reduceDIte, Option.some.injEq]
    rw [← hs, Sym2.eq_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨e, he, hs⟩
    have hd := hdom e he
    simp only [hd.1, hd.2.1, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
      Fin.ext_iff] at hs
    have hne : u.1 ≠ v.1 := by have := hd.2.2; omega
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact ⟨(u.1, v.1), (mem_canonicalizeEdges_iff' n E u.1 v.1).mpr
        ⟨u.2, v.2, huv, e, he, hs⟩, by simp [u.2, v.2]⟩
    · exact ⟨(v.1, u.1), (mem_canonicalizeEdges_iff' n E v.1 u.1).mpr
        ⟨v.2, u.2, hvu, e, he, hs.symm⟩, by simp [u.2, v.2, Sym2.eq_swap]⟩

private lemma canonicalizeEdges_natCost_eq (n : ℕ) (cost : List (List ℕ)) (E : List (ℕ × ℕ)) :
    ((canonicalizeEdges n E).map fun e => symNatCostAt cost e.1 e.2).sum =
      ∑ e ∈ edgeListToSym2Finset n (canonicalizeEdges n E),
        Sym2.lift ⟨fun (u v : Fin n) => symNatCostAt cost u.1 v.1,
          fun u v => by dsimp only [symNatCostAt]; rw [min_comm, max_comm]⟩ e := by
  set L := canonicalizeEdges n E
  have hnd : L.Nodup := nodup_canonicalizeEdges n E
  have hdom : ∀ e ∈ L, e.1 < n ∧ e.2 < n ∧ e.1 < e.2 := fun ⟨a, b⟩ h => by
    obtain ⟨h1, h2, h3, _⟩ := (mem_canonicalizeEdges_iff' n E a b).mp h
    exact ⟨h1, h2, h3⟩
  have haux : ∀ M : List (ℕ × ℕ), M.Nodup → (∀ e ∈ M, e.1 < n ∧ e.2 < n ∧ e.1 < e.2) →
      (M.map fun e => symNatCostAt cost e.1 e.2).sum =
        ∑ e ∈ edgeListToSym2Finset n M,
          Sym2.lift ⟨fun (u v : Fin n) => symNatCostAt cost u.1 v.1,
            fun u v => by dsimp only [symNatCostAt_eq]; rw [min_comm, max_comm]⟩ e := by
    intro M; induction M with
    | nil => intro _ _; simp [edgeListToSym2Finset_eq]
    | cons p rest ih =>
      intro hndM hdomM
      obtain ⟨hp_not, hndR⟩ := List.nodup_cons.mp hndM
      have hp := hdomM p List.mem_cons_self
      have hdomR : ∀ e ∈ rest, e.1 < n ∧ e.2 < n ∧ e.1 < e.2 :=
        fun e he => hdomM e (List.mem_cons_of_mem p he)
      have hfs : edgeListToSym2Finset n (p :: rest) =
          insert s(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩) (edgeListToSym2Finset n rest) := by
        simp only [edgeListToSym2Finset_eq, List.filterMap_cons, hp.1, hp.2.1, and_self,
          ↓reduceDIte, List.toFinset_cons]
      have hnot_in : s(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩) ∉ edgeListToSym2Finset n rest := by
        intro hmem
        simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hmem
        obtain ⟨q, hqR, hqEq⟩ := hmem
        have hq := hdomR q hqR
        simp only [hq.1, hq.2.1, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
          Fin.ext_iff] at hqEq
        rcases hqEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hp_not (by rwa [show p = q from Prod.ext h1.symm h2.symm])
        · omega
      rw [List.map_cons, List.sum_cons, hfs, Finset.sum_insert hnot_in, Sym2.lift_mk,
        ih hndR hdomR]
  exact haux L hnd hdom

private lemma map_val_finRange' (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi _ => by simp

private lemma edgeFinsetToOrderedPairs_eq_of_flatMap {n : ℕ} (P : ℕ → ℕ → Bool)
    (E : Finset (Sym2 (Fin n)))
    (hP : ∀ u v : Fin n, u.1 < v.1 → (P u.1 v.1 = true ↔ s(u, v) ∈ E)) :
    (List.range n).flatMap (fun u =>
      ((List.range n).filter fun v => decide (u < v) && P u v).map fun v => (u, v)) =
    (edgeFinsetToOrderedPairs E).map fun p => (p.1.1, p.2.1) := by
  simp only [edgeFinsetToOrderedPairs_eq]
  rw [← map_val_finRange' n, List.flatMap_map, List.map_flatMap]
  congr 1; funext u
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : (List.finRange n).filter ((fun v => decide (u.1 < v) && P u.1 v) ∘ Fin.val) =
      (List.finRange n).filter (fun v => decide (u.1 < v.1 ∧ s(u, v) ∈ E)) := by
    refine List.filter_congr fun v _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hP u v h1).mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hP u v h1).mpr h2⟩
  rw [hf]
  rfl

private lemma solveNEdgeCoverTable_eq_orderedPairs (adj : List (List Bool)) (req : List Bool)
    (cost : List (List ℤ)) {pairs : List (ℕ × ℕ)}
    (h : solveNEdgeCoverTable adj req cost = some pairs) :
    pairs = (edgeFinsetToOrderedPairs (edgeListToSym2Finset adj.length pairs)).map
      fun p => (p.1.1, p.2.1) := by
  have hcan_ord : ∀ L0 : List (ℕ × ℕ),
      canonicalizeEdges adj.length L0 =
        (edgeFinsetToOrderedPairs
          (edgeListToSym2Finset adj.length (canonicalizeEdges adj.length L0))).map
          fun p => (p.1.1, p.2.1) := by
    intro L0
    simp only [canonicalizeEdges_eq]
    refine edgeFinsetToOrderedPairs_eq_of_flatMap
      (fun u v => L0.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))
      (edgeListToSym2Finset adj.length (canonicalizeEdges adj.length L0)) fun u v huv => ?_
    simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap, List.any_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, he, hp⟩
      exact ⟨(u.1, v.1), (mem_canonicalizeEdges_iff' adj.length L0 u.1 v.1).mpr
        ⟨u.2, v.2, huv, e, he, hp⟩, by simp [u.2, v.2]⟩
    · rintro ⟨⟨a, b⟩, hcan, hs⟩
      obtain ⟨ha, hb, hab, e, he, hp⟩ := (mem_canonicalizeEdges_iff' adj.length L0 a b).mp hcan
      simp only [ha, hb, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨e, he, hp⟩
      · omega
  simp only [solveNEdgeCoverTable_apply] at h
  split_ifs at h with h1 h2
  · cases Option.some.inj h
    have hneg : negEdgesTable adj cost = (List.range adj.length).flatMap (fun u =>
        ((List.range adj.length).filter fun v =>
          decide (u < v) && (symAdjAt adj u v && decide (symIntCostAt cost u v ≤ 0))).map
          fun v => (u, v)) := by
      simp only [negEdgesTable_eq]
      congr 1; funext u; congr 1
      exact List.filter_congr fun v _ => Bool.and_assoc _ _ _
    rw [hneg]
    refine edgeFinsetToOrderedPairs_eq_of_flatMap
      (fun u v => symAdjAt adj u v && decide (symIntCostAt cost u v ≤ 0)) _ fun u v huv => ?_
    simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · intro hcond
      refine ⟨(u.1, v.1), ⟨u.1, u.2, v.1, ⟨v.2, huv, hcond.1, hcond.2⟩, rfl⟩,
        by simp [u.2, v.2]⟩
    · rintro ⟨⟨a, b⟩, ⟨x, hx, y, ⟨hy, hxy, hadj, hle⟩, hEq⟩, hs⟩
      cases hEq
      simp only [hx, hy, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact ⟨hadj, hle⟩
      · omega
  · cases Option.some.inj h; exact hcan_ord _
  · cases Option.some.inj h; exact hcan_ord _

/-! ### Component Corners, Degree, High-Degree Comps, and Cut Edges -/

/-- Membership equivalence between `compCornersTable` and `corners`. -/
theorem compCornersTable_mem_iff (adj : List (List Bool)) {tc : TabComp}
    (htc : tc ∈ (findChainDecompositionTable adj).1) (u : Fin adj.length) :
    u.1 ∈ compCornersTable adj tc ↔
      u ∈ corners (tableSimpleGraph adj) (tabCompToChain adj.length tc).verts := by
  have hmem := ((findChainDecompositionTable_eq adj).2.1 tc htc).2
  simp only [compCornersTable_eq]
  simp only [List.mem_filter, List.mem_range, u.2, true_and, Bool.and_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, mem_corners_iff, hmem u]
  constructor
  · rintro ⟨hu, w, hw, hnot, hadj⟩
    exact ⟨hu, ⟨w, hw⟩, fun hwS => hnot ((hmem ⟨w, hw⟩).mpr hwS), (cAdj_iff adj u ⟨w, hw⟩).mp hadj⟩
  · rintro ⟨hu, w, hnot, hadj⟩
    exact ⟨hu, w.1, w.2, fun hwS => hnot ((hmem w).mp hwS), (cAdj_iff adj u w).mpr hadj⟩

/-- Exact equality between `compDegTable` and `componentDegree`. -/
theorem compDegTable_eq (adj : List (List Bool)) {tc : TabComp}
    (htc : tc ∈ (findChainDecompositionTable adj).1) :
    compDegTable adj tc =
      componentDegree (tableSimpleGraph adj) (tabCompToChain adj.length tc).verts := by
  have hmem := ((findChainDecompositionTable_eq adj).2.1 tc htc).2
  set G := tableSimpleGraph adj
  set S := (tabCompToChain adj.length tc).verts
  simp only [compDegTable_apply, componentDegree_eq_card]
  set L : List (ℕ × ℕ) := (List.range adj.length).flatMap fun u =>
    ((List.range adj.length).filter fun w =>
      (tabCompVerts tc).contains u && !((tabCompVerts tc).contains w) && cAdj adj u w).map
      fun w => (u, w)
  have hlen : ((List.range adj.length).flatMap fun u =>
      (List.range adj.length).filter fun w =>
        (tabCompVerts tc).contains u && !((tabCompVerts tc).contains w) && cAdj adj u w).length =
      L.length := by
    simp only [L, List.length_flatMap, List.length_map]
  rw [hlen]
  have hnd : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun x y h => (Prod.mk.inj h).2
    · refine List.nodup_range.imp_of_mem fun {u v} _ _ huv =>
        List.disjoint_left.mpr fun p hp1 hp2 => ?_
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, h1⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
      exact huv (congrArg Prod.fst (h1.trans h2.symm))
  have hmemL : ∀ a b : ℕ, (a, b) ∈ L ↔
      ∃ (ha : a < adj.length) (hb : b < adj.length),
        (⟨a, ha⟩ : Fin adj.length) ∈ S ∧ (⟨b, hb⟩ : Fin adj.length) ∉ S ∧
        G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq]
    constructor
    · rintro ⟨u, hu, w, ⟨hw, ⟨huS, hwS⟩, hadj⟩, hEq⟩
      cases hEq
      exact ⟨hu, hw, (hmem ⟨a, hu⟩).mp huS, fun h => hwS ((hmem ⟨b, hw⟩).mpr h),
        (cAdj_iff adj ⟨a, hu⟩ ⟨b, hw⟩).mp hadj⟩
    · rintro ⟨ha, hb, haS, hbS, hadj⟩
      exact ⟨a, ha, b, ⟨hb, ⟨(hmem ⟨a, ha⟩).mpr haS, fun h => hbS ((hmem ⟨b, hb⟩).mp h)⟩,
        (cAdj_iff adj ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj⟩, rfl⟩
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun p hp =>
      if h : p.1 < adj.length ∧ p.2 < adj.length then s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
      else s(⟨0, by
        obtain ⟨ha, _⟩ := (hmemL p.1 p.2).mp (List.mem_toFinset.mp hp)
        omega⟩, ⟨0, by
        obtain ⟨ha, _⟩ := (hmemL p.1 p.2).mp (List.mem_toFinset.mp hp)
        omega⟩)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    obtain ⟨ha, hb, haS, hbS, hadj⟩ := (hmemL a b).mp (List.mem_toFinset.mp hp)
    simp only [ha, hb, and_self, ↓reduceDIte]
    exact mem_cutEdges_iff.mpr ⟨hadj, ⟨⟨a, ha⟩, haS, by simp⟩, ⟨⟨b, hb⟩, hbS, by simp⟩⟩
  · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
    obtain ⟨ha₁, hb₁, haS₁, hbS₁, _⟩ := (hmemL a₁ b₁).mp (List.mem_toFinset.mp hp₁)
    obtain ⟨ha₂, hb₂, haS₂, hbS₂, _⟩ := (hmemL a₂ b₂).mp (List.mem_toFinset.mp hp₂)
    simp only [ha₁, hb₁, ha₂, hb₂, and_self, ↓reduceDIte, Sym2.eq_iff, Fin.ext_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd haS₁ hbS₂
  · intro e he
    revert he
    refine Sym2.ind (fun x y he => ?_) e
    obtain ⟨hadj, ⟨u, huS, hue⟩, ⟨w, hwS, hwe⟩⟩ := mem_cutEdges_iff.mp he
    rcases Sym2.mem_iff.mp hue with hux | huy <;> rcases Sym2.mem_iff.mp hwe with hwx | hwy
    · rw [hux] at huS; rw [hwx] at hwS; exact absurd huS hwS
    · rw [hux] at huS; rw [hwy] at hwS
      exact ⟨(x.1, y.1), List.mem_toFinset.mpr ((hmemL x.1 y.1).mpr ⟨x.2, y.2, huS, hwS, hadj⟩),
        by simp [x.2, y.2]⟩
    · rw [huy] at huS; rw [hwx] at hwS
      exact ⟨(y.1, x.1), List.mem_toFinset.mpr
        ((hmemL y.1 x.1).mpr ⟨y.2, x.2, huS, hwS, hadj.symm⟩),
        by simp [x.2, y.2, Sym2.eq_swap]⟩
    · rw [huy] at huS; rw [hwy] at hwS; exact absurd huS hwS

private lemma highDegCompsTable_map_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    (highDegCompsTable adj).map (tabCompToChain adj.length) =
      highDegComps (tableObstructionInst adj links cost hd hno5) := by
  simp only [highDegCompsTable_eq, highDegComps_eq]
  rw [← (findChainDecompositionTable_eq adj).1, List.filter_map]
  congr 1
  refine List.filter_congr fun tc htc => ?_
  simp only [Function.comp_apply, compDegTable_eq adj htc]

private lemma highDegCornersTable_mem_iff (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (u : Fin adj.length) :
    u.1 ∈ highDegCornersTable adj ↔
      u ∈ highDegCorners (tableObstructionInst adj links cost hd hno5) := by
  rw [mem_highDegCorners_iff, ← highDegCompsTable_map_eq adj links cost hd hno5]
  simp only [highDegCornersTable_eq]
  simp only [List.mem_filter, List.mem_range, u.2, true_and, List.any_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨tc, htc, hu⟩
    have htc0 : tc ∈ (findChainDecompositionTable adj).1 := (List.mem_filter.mp htc).1
    exact ⟨tabCompToChain adj.length tc, ⟨tc, htc, rfl⟩,
      (compCornersTable_mem_iff adj htc0 u).mp hu⟩
  · rintro ⟨c, ⟨tc, htc, rfl⟩, hu⟩
    have htc0 : tc ∈ (findChainDecompositionTable adj).1 := (List.mem_filter.mp htc).1
    exact ⟨tc, htc, (compCornersTable_mem_iff adj htc0 u).mpr hu⟩

private lemma isCutEdgeTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (u v : Fin adj.length) :
    isCutEdgeTable adj u.1 v.1 =
      isCutEdgeBool (tableObstructionInst adj links cost hd hno5) s(u, v) := by
  rw [Bool.eq_iff_iff, isCutEdgeBool_eq_true_iff]
  dsimp only [tableObstructionInst]
  rw [← (findChainDecompositionTable_eq adj).1]
  simp only [isCutEdgeTable_apply]
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.mem_map]
  constructor
  · rintro ⟨tc, htc, hadj, hside⟩
    have hmem := ((findChainDecompositionTable_eq adj).2.1 tc htc).2
    refine ⟨tabCompToChain adj.length tc, ⟨tc, htc, rfl⟩, mem_cutEdges_iff.mpr
      ⟨(cAdj_iff adj u v).mp hadj, ?_⟩⟩
    rcases hside with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨⟨u, (hmem u).mp hu, by simp⟩, ⟨v, fun h => hv ((hmem v).mpr h), by simp⟩⟩
    · exact ⟨⟨v, (hmem v).mp hv, by simp⟩, ⟨u, fun h => hu ((hmem u).mpr h), by simp⟩⟩
  · rintro ⟨c, ⟨tc, htc, rfl⟩, hcut⟩
    have hmem := ((findChainDecompositionTable_eq adj).2.1 tc htc).2
    obtain ⟨hadj, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := mem_cutEdges_iff.mp hcut
    refine ⟨tc, htc, (cAdj_iff adj u v).mpr hadj, ?_⟩
    rcases Sym2.mem_iff.mp hxe with hxu | hxv <;> rcases Sym2.mem_iff.mp hye with hyu | hyv
    · rw [hxu] at hx; rw [hyu] at hy; exact absurd hx hy
    · rw [hxu] at hx; rw [hyv] at hy; exact Or.inl ⟨(hmem u).mpr hx, fun h => hy ((hmem v).mp h)⟩
    · rw [hxv] at hx; rw [hyu] at hy; exact Or.inr ⟨(hmem v).mpr hx, fun h => hy ((hmem u).mp h)⟩
    · rw [hxv] at hx; rw [hyv] at hy; exact absurd hx hy

private lemma highDegCompIdxTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (u : Fin adj.length) :
    highDegCompIdxTable adj u.1 =
      highDegCompIdx (tableObstructionInst adj links cost hd hno5) u := by
  simp only [highDegCompIdxTable_apply, highDegCompIdx_eq]
  have hmap := highDegCompsTable_map_eq adj links cost hd hno5
  have hlen : (highDegComps (tableObstructionInst adj links cost hd hno5)).length =
      (highDegCompsTable adj).length := by rw [← hmap, List.length_map]
  have hfind : ∀ (L₁ L₂ : List ℕ), L₁ = L₂ → (∀ j ∈ L₁, j < (highDegCompsTable adj).length) →
      L₁.find? (fun j => (compCornersTable adj ((highDegCompsTable adj).getD j (false, [],
        []))).contains u.1) =
      L₂.find? (fun j => match (highDegComps (tableObstructionInst adj links cost hd hno5))[j]? with
        | some c => decide (u ∈ corners (tableSimpleGraph adj) c.verts)
        | none => false) := by
    intro L₁ L₂ hEq; subst hEq
    induction L₁ with
    | nil => intro _; rfl
    | cons j rest ih =>
      intro hL
      have hj := hL j List.mem_cons_self
      simp only [List.find?_cons]
      have hpred : (compCornersTable adj ((highDegCompsTable adj).getD j (false, [],
        []))).contains u.1 =
          (match (highDegComps (tableObstructionInst adj links cost hd hno5))[j]? with
            | some c =>
              decide (u ∈ corners (tableSimpleGraph adj) c.verts)
            | none => false) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          ← hmap, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
        have htc0 : (highDegCompsTable adj)[j]'hj ∈ (findChainDecompositionTable adj).1 :=
          (List.mem_filter.mp (List.getElem_mem hj)).1
        rw [Bool.eq_iff_iff, List.contains_eq_mem, decide_eq_true_eq, decide_eq_true_eq]
        exact compCornersTable_mem_iff adj htc0 u
      rw [hpred]
      cases (match (highDegComps (tableObstructionInst adj links cost hd hno5))[j]? with
        | some c => decide (u ∈ corners (tableSimpleGraph adj) c.verts)
        | none => false)
      · exact ih fun x hx => hL x (List.mem_cons_of_mem j hx)
      · rfl
  convert hfind (List.range (highDegCompsTable adj).length)
    (List.range (highDegComps (tableObstructionInst adj links cost hd hno5)).length)
    (congrArg List.range hlen.symm) (fun j hj => List.mem_range.mp hj)
  rename_i j _
  cases (highDegComps (tableObstructionInst adj links cost hd hno5))[j]? with
  | none => rfl
  | some c => rw [Bool.eq_iff_iff]

/-! ### Exact Correspondence of `computePartialCoverTable` -/

private lemma solveNEdgeCover_congr {I₁ I₂ : NEdgeCoverInstance}
    [d₁ : DecidableRel I₁.graph.Adj] [d₂ : DecidableRel I₂.graph.Adj]
    (hn : I₁.n = I₂.n)
    (hG : ∀ u v : Fin I₁.n, I₁.graph.Adj u v ↔ I₂.graph.Adj (Fin.cast hn u) (Fin.cast hn v))
    (hreq : ∀ v : Fin I₁.n, v ∈ I₁.req ↔ Fin.cast hn v ∈ I₂.req)
    (hcost : ∀ u v : Fin I₁.n, I₁.cost s(u, v) = I₂.cost s(Fin.cast hn u, Fin.cast hn v)) :
    (solveNEdgeCover I₁).map (fun F => F.image (Sym2.map (Fin.cast hn))) = solveNEdgeCover I₂ := by
  rcases I₁ with ⟨n₁, G₁, r₁, c₁⟩
  rcases I₂ with ⟨n₂, G₂, r₂, c₂⟩
  dsimp only at hn
  subst hn
  have hGeq : G₁ = G₂ := SimpleGraph.ext (funext fun u => funext fun v => propext (hG u v))
  have hreqEq : r₁ = r₂ := Finset.ext hreq
  have hcostEq : c₁ = c₂ := funext (Sym2.ind hcost)
  subst hGeq; subst hreqEq; subst hcostEq
  have hdec : d₁ = d₂ := Subsingleton.elim _ _
  subst hdec
  have hid : (fun F : Finset (Sym2 (Fin n₁)) => F.image (Sym2.map (Fin.cast rfl))) = id := by
    funext F; ext s; refine Sym2.ind (fun u v => ?_) s
    simp only [Finset.mem_image, id_eq]
    constructor
    · rintro ⟨s', hs', hEq⟩
      revert hs' hEq; refine Sym2.ind (fun a b hs' hEq => ?_) s'
      exact hEq ▸ hs'
    · intro h; exact ⟨s(u, v), h, rfl⟩
  rw [hid]; cases solveNEdgeCover { n := n₁, graph := G₁, req := r₁, cost := c₁ } <;> rfl

private lemma buildAuxMultigraphTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (pairs : List (Fin adj.length × Fin adj.length))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    let inst := tableObstructionInst adj links cost hd hno5
    let tab := buildAuxMultigraphTable adj (pairs.map fun p => (p.1.1, p.2.1))
    let ref := buildAuxMultigraph inst pairs
    tab.length = ref.length ∧
    tab.map Prod.fst = ref.map Prod.fst ∧
    (∀ e ∈ tab, e.2.1 < adj.length ∧ e.2.2 < adj.length ∧ e.2.1 ≠ e.2.2) ∧
    (∀ i (h1 : i < tab.length) (h2 : i < ref.length),
      (tab[i]'h1).1 = (ref[i]'h2).1 ∧
      ∃ (hu : (tab[i]'h1).2.1 < adj.length) (hv : (tab[i]'h1).2.2 < adj.length),
        s(⟨(tab[i]'h1).2.1, hu⟩, ⟨(tab[i]'h1).2.2, hv⟩) = (ref[i]'h2).2.1) := by
  set inst := tableObstructionInst adj links cost hd hno5
  have hk : (highDegCompsTable adj).length = (highDegComps inst).length := by
    rw [← highDegCompsTable_map_eq adj links cost hd hno5, List.length_map]
  have hrel : ∀ (ps : List (Fin adj.length × Fin adj.length)) (idx : ℕ)
      (satT : List ℕ) (satG : Finset (Fin adj.length)) (acc : List ((ℕ × ℕ) × (ℕ × ℕ))),
      (∀ u : Fin adj.length, u.1 ∈ satT ↔ u ∈ satG) →
      (∀ p ∈ ps, p.1 ≠ p.2) →
      let tailT :=
        (((ps.map fun p => (p.1.1, p.2.1)).zipIdx idx).foldl (auxMultiStepTable adj) (satT, acc)).2
      let ref := buildAuxMultigraphGo inst (highDegComps inst).length idx satG ps
      ∃ suffix : List ((ℕ × ℕ) × (ℕ × ℕ)),
        tailT = acc ++ suffix ∧
        suffix.length = ref.length ∧
        (∀ i (h1 : i < suffix.length) (h2 : i < ref.length),
          (suffix[i]'h1).1 = (ref[i]'h2).1 ∧
          ∃ (hu : (suffix[i]'h1).2.1 < adj.length) (hv : (suffix[i]'h1).2.2 < adj.length),
            (suffix[i]'h1).2.1 ≠ (suffix[i]'h1).2.2 ∧
            s(⟨(suffix[i]'h1).2.1, hu⟩, ⟨(suffix[i]'h1).2.2, hv⟩) = (ref[i]'h2).2.1) := by
    intro ps; induction ps with
    | nil =>
      intro idx satT satG acc _ _
      exact ⟨[], by simp, rfl, fun _ h => by cases h⟩
    | cons p rest ih =>
      intro idx satT satG acc hsat hneP
      rcases p with ⟨u, v⟩
      have huv_ne : u ≠ v := hneP (u, v) List.mem_cons_self
      have hne_rest : ∀ q ∈ rest, q.1 ≠ q.2 := fun q hq => hneP q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons, auxMultiStepTable_eq]
      rw [buildAuxMultigraphGo_cons]
      have hcu_eq : (if satT.contains u.1 = true then none else highDegCompIdxTable adj u.1) =
          (if u ∈ satG then none else highDegCompIdx inst u) := by
        have h1 : satT.contains u.1 = true ↔ u ∈ satG := by
          rw [List.contains_eq_mem, decide_eq_true_eq, hsat u]
        by_cases hu : u ∈ satG
        · simp only [hu, h1.mpr hu, ↓reduceIte]
        · have huf : satT.contains u.1 = false := Bool.eq_false_iff.mpr fun h => hu (h1.mp h)
          simp only [hu, huf, Bool.false_eq_true, ↓reduceIte]
          exact highDegCompIdxTable_eq adj links cost hd hno5 u
      have hcv_eq : (if satT.contains v.1 = true then none else highDegCompIdxTable adj v.1) =
          (if v ∈ satG then none else highDegCompIdx inst v) := by
        have h1 : satT.contains v.1 = true ↔ v ∈ satG := by
          rw [List.contains_eq_mem, decide_eq_true_eq, hsat v]
        by_cases hv : v ∈ satG
        · simp only [hv, h1.mpr hv, ↓reduceIte]
        · have hvf : satT.contains v.1 = false := Bool.eq_false_iff.mpr fun h => hv (h1.mp h)
          simp only [hv, hvf, Bool.false_eq_true, ↓reduceIte]
          exact highDegCompIdxTable_eq adj links cost hd hno5 v
      rw [hcu_eq, hcv_eq, hk]
      rcases Option.eq_none_or_eq_some (if u ∈ satG then none else highDegCompIdx inst u)
        with hcu | ⟨a, hcu⟩ <;>
        rcases Option.eq_none_or_eq_some (if v ∈ satG then none else highDegCompIdx inst v)
        with hcv | ⟨b, hcv⟩
      · simp only [hcu, hcv, Option.elim_none]
        exact ih (idx + 1) satT satG acc hsat hne_rest
      · simp only [hcu, hcv, Option.elim_none, Option.elim_some]
        obtain ⟨suf, hEq, hlen, hidx⟩ := ih (idx + 1) (v.1 :: satT) (insert v satG)
          (acc ++ [(((highDegComps inst).length + idx, b), (u.1, v.1))])
          (fun x => by simp [Fin.ext_iff, hsat x]) hne_rest
        refine ⟨(((highDegComps inst).length + idx, b), (u.1, v.1)) :: suf,
          by rw [hEq, List.append_assoc]; rfl, by simp [hlen], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact ⟨rfl, u.2, v.2, Fin.val_ne_of_ne huv_ne, rfl⟩
        | succ j => exact hidx j (by simpa using h1) (by simpa using h2)
      · simp only [hcu, hcv, Option.elim_none, Option.elim_some]
        obtain ⟨suf, hEq, hlen, hidx⟩ := ih (idx + 1) (u.1 :: satT) (insert u satG)
          (acc ++ [((a, (highDegComps inst).length + idx), (u.1, v.1))])
          (fun x => by simp [Fin.ext_iff, hsat x]) hne_rest
        refine ⟨((a, (highDegComps inst).length + idx), (u.1, v.1)) :: suf,
          by rw [hEq, List.append_assoc]; rfl, by simp [hlen], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact ⟨rfl, u.2, v.2, Fin.val_ne_of_ne huv_ne, rfl⟩
        | succ j => exact hidx j (by simpa using h1) (by simpa using h2)
      · simp only [hcu, hcv, Option.elim_some]
        obtain ⟨suf, hEq, hlen, hidx⟩ := ih (idx + 1) (u.1 :: v.1 :: satT)
          (insert u (insert v satG)) (acc ++ [((a, b), (u.1, v.1))])
          (fun x => by simp [Fin.ext_iff, hsat x]) hne_rest
        refine ⟨((a, b), (u.1, v.1)) :: suf,
          by rw [hEq, List.append_assoc]; rfl, by simp [hlen], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact ⟨rfl, u.2, v.2, Fin.val_ne_of_ne huv_ne, rfl⟩
        | succ j => exact hidx j (by simpa using h1) (by simpa using h2)
  obtain ⟨suf, hEq, hlen, hidx⟩ := hrel pairs 0 [] ∅ [] (fun _ => by simp) hne
  simp only [List.nil_append] at hEq
  have htab_eq : buildAuxMultigraphTable adj (pairs.map fun p => (p.1.1, p.2.1)) = suf := hEq
  have href_eq : buildAuxMultigraph inst pairs =
      buildAuxMultigraphGo inst (highDegComps inst).length 0 ∅ pairs := rfl
  dsimp only
  rw [htab_eq, href_eq]
  refine ⟨hlen, List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_, fun e he => ?_,
    fun i h1 h2 => ?_⟩
  · simp only [List.getElem_map]
    exact (hidx i (by simpa using h1) (by simpa using h2)).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨_, hu, hv, hneq, _⟩ := hidx i hi (by omega)
    exact ⟨hu, hv, hneq⟩
  · obtain ⟨h1', hu, hv, _, h2'⟩ := hidx i h1 h2
    exact ⟨h1', hu, hv, h2'⟩

private lemma extractRealEntriesTable_eq {n : ℕ} (n₀ : ℕ) (P : List (ℕ × ℕ))
    (tab : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (ref : List ((ℕ × ℕ) × Sym2 (Fin n) × Finset (Fin n)))
    (hlen : tab.length = ref.length)
    (hidx : ∀ i (h1 : i < tab.length) (h2 : i < ref.length),
      (tab[i]'h1).1 = (ref[i]'h2).1 ∧
      ∃ (hu : (tab[i]'h1).2.1 < n) (hv : (tab[i]'h1).2.2 < n),
        s(⟨(tab[i]'h1).2.1, hu⟩, ⟨(tab[i]'h1).2.2, hv⟩) = (ref[i]'h2).2.1) :
    let rT := extractRealEntriesTable n₀ P tab
    let rG := extractRealEntries n₀ P ref
    (∀ e ∈ rT.1, e.1 < n ∧ e.2 < n) ∧
    (∀ e ∈ rT.2, e.1 < n ∧ e.2 < n) ∧
    edgeListToSym2Finset n rT.1 = (rG.1.map fun x => x.2.1).toFinset ∧
    edgeListToSym2Finset n rT.2 = (rG.2.map fun x => x.2.1).toFinset := by
  have hpair_sym2 : ∀ a b c d : ℕ,
      (min a b, max a b) = (min c d, max c d) ↔ (s(a, b) : Sym2 ℕ) = s(c, d) := by
    intro a b c d
    rw [Prod.mk.injEq, Sym2.eq_iff]
    omega
  have hgo : ∀ (t : List ((ℕ × ℕ) × (ℕ × ℕ)))
      (g : List ((ℕ × ℕ) × Sym2 (Fin n) × Finset (Fin n)))
      (remT : List (ℕ × ℕ)) (remG : List (Sym2 ℕ)) (acc1 acc2 : List (ℕ × ℕ)),
      t.length = g.length →
      (∀ i (h1 : i < t.length) (h2 : i < g.length),
        (t[i]'h1).1 = (g[i]'h2).1 ∧
        ∃ (hu : (t[i]'h1).2.1 < n) (hv : (t[i]'h1).2.2 < n),
          s(⟨(t[i]'h1).2.1, hu⟩, ⟨(t[i]'h1).2.2, hv⟩) = (g[i]'h2).2.1) →
      remG = remT.map (fun p => s(p.1, p.2)) →
      (∀ p ∈ remT, p.1 ≤ p.2) →
      let resT := t.foldl extractRealStepTable (remT, acc1, acc2)
      let resG := extractRealEntriesGo remG g
      (∀ e ∈ resT.2.1, e ∈ acc1 ∨ (e.1 < n ∧ e.2 < n)) ∧
      (∀ e ∈ resT.2.2, e ∈ acc2 ∨ (e.1 < n ∧ e.2 < n)) ∧
      edgeListToSym2Finset n resT.2.1 =
        edgeListToSym2Finset n acc1 ∪ (resG.1.map fun x => x.2.1).toFinset ∧
      edgeListToSym2Finset n resT.2.2 =
        edgeListToSym2Finset n acc2 ∪ (resG.2.map fun x => x.2.1).toFinset := by
    intro t; induction t with
    | nil =>
      intro g remT remG acc1 acc2 hlg _ _ _
      cases g with
      | nil =>
        exact ⟨fun _ h => Or.inl h, fun _ h => Or.inl h, by simp [extractRealEntriesGo_nil],
          by simp [extractRealEntriesGo_nil]⟩
      | cons _ _ => simp at hlg
    | cons et rt ih =>
      intro g remT remG acc1 acc2 hlg hi hrem hord
      cases g with
      | nil => simp at hlg
      | cons eg rg =>
        have h0 := hi 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        obtain ⟨h1eq, hu, hv, h2eq⟩ := h0
        have hiR : ∀ i (h1 : i < rt.length) (h2 : i < rg.length),
            (rt[i]'h1).1 = (rg[i]'h2).1 ∧
            ∃ (hu : (rt[i]'h1).2.1 < n) (hv : (rt[i]'h1).2.2 < n),
              s(⟨(rt[i]'h1).2.1, hu⟩, ⟨(rt[i]'h1).2.2, hv⟩) = (rg[i]'h2).2.1 :=
          fun i h1 h2 => hi (i + 1) (by simpa using h1) (by simpa using h2)
        have hcont : remT.contains (min et.1.1 et.1.2, max et.1.1 et.1.2) =
            remG.contains (undirected eg.1) := by
          rw [hrem, ← h1eq, Bool.eq_iff_iff]
          simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map, undirected]
          constructor
          · rintro hmem
            refine ⟨(min et.1.1 et.1.2, max et.1.1 et.1.2), hmem, ?_⟩
            exact (hpair_sym2 _ _ _ _).mp (by simp)
          · rintro ⟨p, hp, hEq⟩
            have hpord := hord p hp
            have hpm : (min p.1 p.2, max p.1 p.2) = p := by
              ext <;> [exact min_eq_left hpord; exact max_eq_right hpord]
            have := (hpair_sym2 p.1 p.2 et.1.1 et.1.2).mpr hEq
            rw [hpm] at this
            rwa [← this]
        have herase : ∀ (L : List (ℕ × ℕ)) (a b : ℕ), (∀ p ∈ L, p.1 ≤ p.2) →
            (L.erase (min a b, max a b)).map (fun p => s(p.1, p.2)) =
              (L.map (fun p => s(p.1, p.2))).erase s(a, b) := by
          intro L a b; induction L with
          | nil => intro _; rfl
          | cons q rq ihq =>
            intro hqord
            have h1 := hqord q List.mem_cons_self
            have hqm : (min q.1 q.2, max q.1 q.2) = q := by
              ext <;> [exact min_eq_left h1; exact max_eq_right h1]
            simp only [List.erase_cons, List.map_cons]
            have hbeq : (q == (min a b, max a b)) = ((s(q.1, q.2) : Sym2 ℕ) == s(a, b)) := by
              rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← hpair_sym2, hqm]
            rw [hbeq]
            cases ((s(q.1, q.2) : Sym2 ℕ) == s(a, b))
            · simp [ihq (fun x hx => hqord x (List.mem_cons_of_mem q hx))]
            · rfl
        have happ : ∀ (A : List (ℕ × ℕ)),
            edgeListToSym2Finset n (A ++ [et.2]) =
              insert eg.2.1 (edgeListToSym2Finset n A) := by
          intro A
          ext s
          simp only [edgeListToSym2Finset_eq, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil, hu, hv, and_self, ↓reduceDIte, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false, h2eq]
          tauto
        simp only [List.foldl_cons, extractRealStepTable_eq, extractRealEntriesGo_cons, hcont]
        by_cases hc : remG.contains (undirected eg.1) = true
        · simp only [hc, ↓reduceIte]
          have hsub := ih rg (remT.erase (min et.1.1 et.1.2, max et.1.1 et.1.2))
            (remG.erase (undirected eg.1)) (acc1 ++ [et.2]) acc2 (by simpa using hlg) hiR
            (by rw [hrem, ← h1eq]; exact (herase remT et.1.1 et.1.2 hord).symm)
            (fun p hp => hord p (List.mem_of_mem_erase hp))
          refine ⟨fun e he => ?_, hsub.2.1, ?_, hsub.2.2.2⟩
          · rcases hsub.1 e he with h | h
            · simp only [List.mem_append, List.mem_singleton] at h
              rcases h with h | rfl
              · exact Or.inl h
              · exact Or.inr ⟨hu, hv⟩
            · exact Or.inr h
          · rw [hsub.2.2.1, happ, List.map_cons, List.toFinset_cons]
            ext s; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        · have hcf := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hsub := ih rg remT remG acc1 (acc2 ++ [et.2]) (by simpa using hlg) hiR hrem hord
          refine ⟨hsub.1, fun e he => ?_, hsub.2.2.1, ?_⟩
          · rcases hsub.2.1 e he with h | h
            · simp only [List.mem_append, List.mem_singleton] at h
              rcases h with h | rfl
              · exact Or.inl h
              · exact Or.inr ⟨hu, hv⟩
            · exact Or.inr h
          · rw [hsub.2.2.2, happ, List.map_cons, List.toFinset_cons]
            ext s; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  simp only [extractRealEntriesTable_eq_foldl, extractRealEntries_eq]
  have hrem_eq : ((P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected) =
      ((P.filter fun e => decide (e.1 < n₀) && decide (e.2 < n₀)).map fun e =>
        (min e.1 e.2, max e.1 e.2)).map fun p => s(p.1, p.2) := by
    rw [List.map_map]
    have hf : (P.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) =
        (P.filter fun e => decide (e.1 < n₀) && decide (e.2 < n₀)) := by
      refine List.filter_congr fun e _ => by simp
    rw [hf]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, undirected]
    exact ((hpair_sym2 e.1 e.2 (min e.1 e.2) (max e.1 e.2)).mp (by simp))
  have hord0 : ∀ p ∈ ((P.filter fun e => decide (e.1 < n₀) && decide (e.2 < n₀)).map fun e =>
      (min e.1 e.2, max e.1 e.2)), p.1 ≤ p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact min_le_max
  have h := hgo tab ref _ _ [] [] hlen hidx hrem_eq hord0
  refine ⟨fun e he => (h.1 e he).resolve_left (by simp),
    fun e he => (h.2.1 e he).resolve_left (by simp), ?_, ?_⟩
  · simpa [edgeListToSym2Finset_eq] using h.2.2.1
  · simpa [edgeListToSym2Finset_eq] using h.2.2.2

/-- Every edge returned by `computePartialCoverTable` is canonical (`u < v < adj.length`). -/
theorem computePartialCoverTable_dom (adj links : List (List Bool)) (cost : List (List ℕ))
    {F₁ : List (ℕ × ℕ)} (h : computePartialCoverTable adj links cost = some F₁) :
    ∀ e ∈ F₁, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 < e.2 := by
  simp only [computePartialCoverTable_eq_map] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨pairs, _, hEq⟩ := h
  subst hEq
  intro ⟨a, b⟩ hab
  split_ifs at hab <;>
    · obtain ⟨h1, h2, h3, _⟩ := (mem_canonicalizeEdges_iff' adj.length _ a b).mp hab
      exact ⟨h1, h2, h3⟩

/-- Exact 1:1 equivalence between `computePartialCoverTable` and `computePartialCover`. -/
theorem computePartialCoverTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B) :
    (computePartialCoverTable adj links cost).map (edgeListToSym2Finset adj.length) =
      computePartialCover (tableObstructionInst adj links cost hd hno5) := by
  set inst := tableObstructionInst adj links cost hd hno5
  set n := adj.length
  set linkAdj := (List.range n).map fun u => (List.range n).map fun v => tabLink adj links u v
  set cornersT := highDegCornersTable adj
  set req := (List.range n).map fun u => cornersT.contains u
  set intCost := (List.range n).map fun u => (List.range n).map fun v => (symNatCostAt cost u v : ℤ)
  have hlen_la : linkAdj.length = n := by simp [linkAdj]
  have htab_at : ∀ u < n, ∀ v < n, adjAt linkAdj u v = tabLink adj links u v := by
    intro u hu v hv
    simp only [adjAt_eq, linkAdj, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, List.getElem?_range hv, Option.map_some, Option.getD_some]
  have hsym_la : ∀ u < n, ∀ v < n, symAdjAt linkAdj u v = tabLink adj links u v := by
    intro u hu v hv
    simp only [symAdjAt_eq]
    rw [htab_at u hu v hv, htab_at v hv u hu, tabLink_symm adj links v u, Bool.or_self]
    by_cases h : u = v
    · subst h; simp [tabLink_eq, cAdj_eq]
    · simp [h]
  have hreq_at : ∀ u < n, req.getD u false = cornersT.contains u := by
    intro u hu
    simp only [req, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some]
  have hcost_at : ∀ u < n, ∀ v < n, symIntCostAt intCost u v = (symNatCostAt cost u v : ℤ) := by
    intro u hu v hv
    have hmn : min u v < n := lt_of_le_of_lt (min_le_left _ _) hu
    have hmx : max u v < n := max_lt hu hv
    have hmin_eq : min (min u v) (max u v) = min u v := min_eq_left min_le_max
    have hmax_eq : max (min u v) (max u v) = max u v := max_eq_right min_le_max
    simp only [symIntCostAt_eq, intCost, intCostAt_eq, List.getD_eq_getElem?_getD,
      List.getElem?_map,
      List.getElem?_range hmn, List.getElem?_range hmx, Option.map_some, Option.getD_some,
      symNatCostAt_eq, hmin_eq, hmax_eq]
  -- `solveNEdgeCoverTable linkAdj req intCost` corresponds 1:1 to `solveNEdgeCover
  -- (cornerEdgeCoverInst inst)`:
  have hnec_congr := solveNEdgeCover_congr (I₁ := tableNEdgeCoverInst linkAdj req intCost)
    (I₂ := cornerEdgeCoverInst inst) hlen_la
    (fun u v => by
      have hu : u.1 < n := hlen_la ▸ u.2
      have hv : v.1 < n := hlen_la ▸ v.2
      change (tableSimpleGraph linkAdj).Adj u v ↔
        (SimpleGraph.fromEdgeSet (inst.links : Set (Sym2 (Fin n)))).Adj
          (Fin.cast hlen_la u) (Fin.cast hlen_la v)
      rw [SimpleGraph.fromEdgeSet_adj, SetLike.mem_coe,
        mem_tableObstructionInst_links_iff adj links cost hd hno5]
      change (u ≠ v ∧ (adjAt linkAdj u.1 v.1 = true ∨ adjAt linkAdj v.1 u.1 = true)) ↔
        (tabLink adj links u.1 v.1 = true ∧ Fin.cast hlen_la u ≠ Fin.cast hlen_la v)
      rw [htab_at u.1 hu v.1 hv, htab_at v.1 hv u.1 hu, tabLink_symm adj links v.1 u.1, or_self]
      constructor
      · rintro ⟨hne, ht⟩; exact ⟨ht, fun h => hne (Fin.cast_injective hlen_la h)⟩
      · rintro ⟨ht, hne⟩; exact ⟨fun h => hne (congrArg (Fin.cast hlen_la) h), ht⟩)
    (fun v => by
      have hv : v.1 < n := hlen_la ▸ v.2
      change v ∈ Finset.univ.filter (fun w : Fin linkAdj.length => req.getD w.1 false = true) ↔
        Fin.cast hlen_la v ∈ highDegCorners inst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hreq_at v.1 hv,
        List.contains_eq_mem, decide_eq_true_eq]
      exact highDegCornersTable_mem_iff adj links cost hd hno5 (Fin.cast hlen_la v))
    (fun u v => by
      have hu : u.1 < n := hlen_la ▸ u.2
      have hv : v.1 < n := hlen_la ▸ v.2
      change symIntCostAt intCost u.1 v.1 =
        (inst.cost s(Fin.cast hlen_la u, Fin.cast hlen_la v) : ℤ)
      rw [hcost_at u.1 hu v.1 hv, tableObstructionInst_cost_mk]; rfl)
  have hnec_tab := solveNEdgeCoverTable_eq linkAdj req intCost
  have hnec : (solveNEdgeCoverTable linkAdj req intCost).map (edgeListToSym2Finset n) =
      solveNEdgeCover (cornerEdgeCoverInst inst) := by
    rw [← hnec_congr, ← hnec_tab, Option.map_map]
    congr 1; funext E
    change (edgeListToSym2Finset n E) =
      (edgeListToSym2Finset linkAdj.length E).image (Sym2.map (Fin.cast hlen_la))
    ext s; refine Sym2.ind (fun u v => ?_) s
    simp only [Finset.mem_image, edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hs⟩
      split_ifs at hs with hlt
      have hEq := Option.some.inj hs
      refine ⟨s(⟨e.1, by omega⟩, ⟨e.2, by omega⟩),
        ⟨e, he, by simp [show e.1 < linkAdj.length by omega, show e.2 < linkAdj.length by omega]⟩,
        ?_⟩
      rw [← hEq]; rfl
    · rintro ⟨s', ⟨e, he, hs'⟩, hEq⟩
      split_ifs at hs' with hlt
      have hEq' := Option.some.inj hs'
      refine ⟨e, he, ?_⟩
      simp only [show e.1 < n by omega, show e.2 < n by omega, and_self, ↓reduceDIte,
        Option.some.injEq]
      rw [← hEq, ← hEq']; rfl
  simp only [computePartialCoverTable_eq_map, computePartialCover_eq]
  change ((solveNEdgeCoverTable linkAdj req intCost).map _).map (edgeListToSym2Finset n) = _
  cases hsol : solveNEdgeCoverTable linkAdj req intCost with
  | none =>
    rw [hsol] at hnec; simp only [Option.map_none] at hnec ⊢; rw [← hnec]
  | some pairsT =>
    rw [hsol] at hnec; simp only [Option.map_some] at hnec ⊢
    rw [← hnec]
    set E_C := edgeListToSym2Finset n pairsT
    have hpairs_eq : pairsT = (edgeFinsetToOrderedPairs E_C).map fun p => (p.1.1, p.2.1) := by
      have hord := solveNEdgeCoverTable_eq_orderedPairs linkAdj req intCost hsol
      have hfeq : edgeListToSym2Finset linkAdj.length pairsT =
          E_C.image (Sym2.map (Fin.cast hlen_la.symm)) := by
        ext s; refine Sym2.ind (fun u v => ?_) s
        simp only [E_C, Finset.mem_image, edgeListToSym2Finset_eq, List.mem_toFinset,
          List.mem_filterMap]
        constructor
        · rintro ⟨e, he, hs⟩
          split_ifs at hs with hlt
          have hEq := Option.some.inj hs
          refine ⟨s(⟨e.1, by omega⟩, ⟨e.2, by omega⟩),
            ⟨e, he, by simp [show e.1 < n by omega, show e.2 < n by omega]⟩, ?_⟩
          rw [← hEq]; rfl
        · rintro ⟨s', ⟨e, he, hs'⟩, hEq⟩
          split_ifs at hs' with hlt
          have hEq' := Option.some.inj hs'
          refine ⟨e, he, ?_⟩
          simp only [show e.1 < linkAdj.length by omega, show e.2 < linkAdj.length by omega,
            and_self, ↓reduceDIte, Option.some.injEq]
          rw [← hEq, ← hEq']; rfl
      rw [hord, hfeq]
      have hboth : ∀ (m : ℕ) (S : Finset (Sym2 (Fin m))),
          ((edgeFinsetToOrderedPairs S).map fun p => (p.1.1, p.2.1)) =
          (List.range m).flatMap fun u =>
            ((List.range m).filter fun v => decide (u < v) &&
              if h : u < m ∧ v < m then decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ S) else false).map
              fun v => (u, v) := fun m S => by
        symm; refine edgeFinsetToOrderedPairs_eq_of_flatMap _ S fun u v _ => by simp [u.2, v.2]
      have hpred_eq : ∀ u v : ℕ,
          (if h : u < linkAdj.length ∧ v < linkAdj.length then
            decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ E_C.image (Sym2.map (Fin.cast hlen_la.symm)))
          else false) =
          (if h : u < n ∧ v < n then decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ E_C) else false) := by
        intro u v
        by_cases h : u < n ∧ v < n
        · have h' : u < linkAdj.length ∧ v < linkAdj.length := ⟨by omega, by omega⟩
          simp only [h, h', and_self, ↓reduceDIte]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_image]
          constructor
          · rintro ⟨s', hs', hEq⟩
            revert hs' hEq
            refine Sym2.ind (fun a b hs' hEq => ?_) s'
            change s(Fin.cast hlen_la.symm a, Fin.cast hlen_la.symm b) = _ at hEq
            simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_cast] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hs'
            · rwa [Sym2.eq_swap] at hs'
          · intro hmem
            exact ⟨s(⟨u, h.1⟩, ⟨v, h.2⟩), hmem, rfl⟩
        · have h' : ¬ (u < linkAdj.length ∧ v < linkAdj.length) := fun hc => h ⟨by omega, by omega⟩
          simp only [h, h', ↓reduceDIte]
      rw [hboth linkAdj.length _, hboth n E_C]
      have hfn_eq : (fun u => ((List.range linkAdj.length).filter fun v => decide (u < v) &&
            if h : u < linkAdj.length ∧ v < linkAdj.length then
              decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ E_C.image (Sym2.map (Fin.cast hlen_la.symm)))
            else false).map fun v => (u, v)) =
          (fun u => ((List.range n).filter fun v => decide (u < v) &&
            if h : u < n ∧ v < n then decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ E_C) else false).map
            fun v => (u, v)) := by
        funext u
        have hfl : ((List.range linkAdj.length).filter fun v => decide (u < v) &&
            if h : u < linkAdj.length ∧ v < linkAdj.length then
              decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ E_C.image (Sym2.map (Fin.cast hlen_la.symm)))
            else false) =
          ((List.range linkAdj.length).filter fun v => decide (u < v) &&
            if h : u < n ∧ v < n then decide (s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ E_C) else false) :=
          List.filter_congr fun v _ => by rw [hpred_eq]
        rw [hfl, hlen_la]
      rw [hfn_eq, hlen_la]
    have hne_pairs : ∀ p ∈ edgeFinsetToOrderedPairs E_C, p.1 ≠ p.2 := by
      intro ⟨u, v⟩ hmem
      simp only [edgeFinsetToOrderedPairs_eq, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨a, b, ⟨hab, _⟩, hEq⟩ := hmem
      cases hEq; exact fun h => lt_irrefl _ (congrArg Fin.val h ▸ hab)
    have hbuild := buildAuxMultigraphTable_eq adj links cost hd hno5
      (edgeFinsetToOrderedPairs E_C) hne_pairs
    obtain ⟨hblen, hbmap, hbdom, hbidx⟩ := hbuild
    have hk_eq : (highDegCompsTable adj).length = (highDegComps inst).length := by
      rw [← highDegCompsTable_map_eq adj links cost hd hno5, List.length_map]
    have hplen : pairsT.length = (edgeFinsetToOrderedPairs E_C).length := by
      rw [hpairs_eq, List.length_map]
    have hH_eq : (buildAuxMultigraphTable adj pairsT).map Prod.fst =
        (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C)).map Prod.fst := by
      rw [hpairs_eq]; exact hbmap
    have hn0_eq : (highDegCompsTable adj).length + pairsT.length =
        (highDegComps inst).length + (edgeFinsetToOrderedPairs E_C).length := by
      rw [hk_eq, hplen]
    set n₀ := (highDegComps inst).length + (edgeFinsetToOrderedPairs E_C).length
    set H := (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C)).map Prod.fst
    set P₁ := (decompose4RegularList (safePadTo4Regular n₀ H).1 (safePadTo4Regular n₀ H).2).1
    have hex := extractRealEntriesTable_eq n₀ P₁
      (buildAuxMultigraphTable adj ((edgeFinsetToOrderedPairs E_C).map fun p => (p.1.1, p.2.1)))
      (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C)) hblen hbidx
    have hex_dom1 : ∀ e ∈ (extractRealEntriesTable n₀ P₁
        (buildAuxMultigraphTable adj ((edgeFinsetToOrderedPairs E_C).map fun p => (p.1.1,
          p.2.1)))).1,
        e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
      intro e he
      -- Every element of `res.1` comes from `tab.map Prod.snd`!
      have hsub : ∀ (t : List ((ℕ × ℕ) × (ℕ × ℕ))) (rem acc1 acc2 : List (ℕ × ℕ)),
          (∀ x ∈ acc1, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) →
          (∀ x ∈ t, x.2.1 < n ∧ x.2.2 < n ∧ x.2.1 ≠ x.2.2) →
          ∀ x ∈ (t.foldl extractRealStepTable (rem, acc1, acc2)).2.1,
            x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2 := by
        intro t; induction t with
        | nil => intro _ _ _ h1 _; exact h1
        | cons a r ih =>
          intro rem acc1 acc2 h1 ht
          simp only [List.foldl_cons, extractRealStepTable_eq]
          split_ifs
          · refine ih _ _ _ (fun x hx => ?_) (fun x hx => ht x (List.mem_cons_of_mem a hx))
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h1 x hx
            · exact ht a List.mem_cons_self
          · exact ih _ _ _ h1 (fun x hx => ht x (List.mem_cons_of_mem a hx))
      exact hsub _ _ [] [] (fun _ h => by cases h) hbdom e he
    have hex_dom2 : ∀ e ∈ (extractRealEntriesTable n₀ P₁
        (buildAuxMultigraphTable adj ((edgeFinsetToOrderedPairs E_C).map fun p => (p.1.1,
          p.2.1)))).2,
        e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
      intro e he
      have hsub : ∀ (t : List ((ℕ × ℕ) × (ℕ × ℕ))) (rem acc1 acc2 : List (ℕ × ℕ)),
          (∀ x ∈ acc2, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) →
          (∀ x ∈ t, x.2.1 < n ∧ x.2.2 < n ∧ x.2.1 ≠ x.2.2) →
          ∀ x ∈ (t.foldl extractRealStepTable (rem, acc1, acc2)).2.2,
            x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2 := by
        intro t; induction t with
        | nil => intro _ _ _ h2 _; exact h2
        | cons a r ih =>
          intro rem acc1 acc2 h2 ht
          simp only [List.foldl_cons, extractRealStepTable_eq]
          split_ifs
          · exact ih _ _ _ h2 (fun x hx => ht x (List.mem_cons_of_mem a hx))
          · refine ih _ _ _ (fun x hx => ?_) (fun x hx => ht x (List.mem_cons_of_mem a hx))
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h2 x hx
            · exact ht a List.mem_cons_self
      exact hsub _ _ [] [] (fun _ h => by cases h) hbdom e he
    have hF1_eq : edgeListToSym2Finset n (canonicalizeEdges n (extractRealEntriesTable n₀ P₁
        (buildAuxMultigraphTable adj pairsT)).1) =
        ((extractRealEntries n₀ P₁ (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).1.map
          fun x => x.2.1).toFinset := by
      rw [hpairs_eq, edgeListToSym2Finset_canonicalize n _ hex_dom1, hex.2.2.1]
    have hF2_eq : edgeListToSym2Finset n (canonicalizeEdges n (extractRealEntriesTable n₀ P₁
        (buildAuxMultigraphTable adj pairsT)).2) =
        ((extractRealEntries n₀ P₁ (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).2.map
          fun x => x.2.1).toFinset := by
      rw [hpairs_eq, edgeListToSym2Finset_canonicalize n _ hex_dom2, hex.2.2.2]
    have hc1_eq : ((canonicalizeEdges n (extractRealEntriesTable n₀ P₁
        (buildAuxMultigraphTable adj pairsT)).1).map fun e => symNatCostAt cost e.1 e.2).sum =
        coverCost inst ((extractRealEntries n₀ P₁
          (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).1.map
            fun x => x.2.1).toFinset := by
      rw [canonicalizeEdges_natCost_eq n cost, hF1_eq]; rfl
    have hc2_eq : ((canonicalizeEdges n (extractRealEntriesTable n₀ P₁
        (buildAuxMultigraphTable adj pairsT)).2).map fun e => symNatCostAt cost e.1 e.2).sum =
        coverCost inst ((extractRealEntries n₀ P₁
          (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).2.map
            fun x => x.2.1).toFinset := by
      rw [canonicalizeEdges_natCost_eq n cost, hF2_eq]; rfl
    dsimp only
    rw [hn0_eq, hH_eq]
    change some (edgeListToSym2Finset n (if !(decide (
        ((canonicalizeEdges n (extractRealEntriesTable n₀ P₁
            (buildAuxMultigraphTable adj pairsT)).2).map fun e => symNatCostAt cost e.1 e.2).sum <
        ((canonicalizeEdges n (extractRealEntriesTable n₀ P₁
            (buildAuxMultigraphTable adj pairsT)).1).map fun e => symNatCostAt cost e.1 e.2).sum))
      then canonicalizeEdges n (extractRealEntriesTable n₀ P₁
            (buildAuxMultigraphTable adj pairsT)).1
      else canonicalizeEdges n (extractRealEntriesTable n₀ P₁
            (buildAuxMultigraphTable adj pairsT)).2)) =
      if coverCost inst ((extractRealEntries n₀ P₁
            (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).1.map
              fun x => x.2.1).toFinset ≤
         coverCost inst ((extractRealEntries n₀ P₁
            (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).2.map
              fun x => x.2.1).toFinset
      then some ((extractRealEntries n₀ P₁
            (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).1.map fun x => x.2.1).toFinset
      else some ((extractRealEntries n₀ P₁
            (buildAuxMultigraph inst (edgeFinsetToOrderedPairs E_C))).2.map fun x => x.2.1).toFinset
    rw [hc1_eq, hc2_eq]
    split_ifs with h1 h2 h2
    · exact congrArg some hF1_eq
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1; exact absurd (by omega) h2
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h1; omega
    · exact congrArg some hF2_eq

/-! ### Exact Correspondence of `reducedInstanceTable` and `liftReducedCoverTable` -/

private lemma edgeInListTable_iff {n : ℕ} (E : List (ℕ × ℕ))
    (hdom : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (a b : Fin n) :
    (E.any fun e => (e.1 == a.1 && e.2 == b.1) || (e.1 == b.1 && e.2 == a.1)) = true ↔
      s(a, b) ∈ edgeListToSym2Finset n E := by
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    edgeListToSym2Finset_eq,
    List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hp⟩
    have hd := hdom e he
    refine ⟨e, he, ?_⟩
    simp only [hd.1, hd.2, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff]
    exact hp
  · rintro ⟨e, he, hs⟩
    have hd := hdom e he
    simp only [hd.1, hd.2, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff] at hs
    exact ⟨e, he, hs⟩

private lemma isDetachedCornerTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (F₁T : List (ℕ × ℕ)) (hdom : ∀ e ∈ F₁T, e.1 < adj.length ∧ e.2 < adj.length)
    (u : Fin adj.length) :
    isDetachedCornerTable adj F₁T u.1 =
      isDetachedCorner (tableObstructionInst adj links cost hd hno5)
        (edgeListToSym2Finset adj.length F₁T) u := by
  simp only [isDetachedCornerTable_eq_and, isDetachedCorner_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    highDegCornersTable_mem_iff adj links cost hd hno5 u]
  constructor
  · rintro ⟨hu, e, he, hinc, hncut⟩
    have hed := hdom e he
    refine ⟨hu, s(⟨e.1, hed.1⟩, ⟨e.2, hed.2⟩), ?_, ?_, ?_⟩
    · simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
      exact ⟨e, he, by simp [hed.1, hed.2]⟩
    · simp only [Sym2.mem_iff, Fin.ext_iff]; exact hinc.imp Eq.symm Eq.symm
    · rw [← isCutEdgeTable_eq adj links cost hd hno5 ⟨e.1, hed.1⟩ ⟨e.2, hed.2⟩]
      exact hncut
  · rintro ⟨hu, f, hf, huf, hncut⟩
    simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hf
    obtain ⟨e, he, hEq⟩ := hf
    have hed := hdom e he
    simp only [hed.1, hed.2, and_self, ↓reduceDIte, Option.some.injEq] at hEq
    subst hEq
    refine ⟨hu, e, he, ?_, ?_⟩
    · simp only [Sym2.mem_iff, Fin.ext_iff] at huf; exact huf.imp Eq.symm Eq.symm
    · rw [isCutEdgeTable_eq adj links cost hd hno5 ⟨e.1, hed.1⟩ ⟨e.2, hed.2⟩]
      exact hncut

private lemma reducedAdjTableEntry_iff (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (F₁T : List (ℕ × ℕ)) (hdom : ∀ e ∈ F₁T, e.1 < adj.length ∧ e.2 < adj.length)
    (x y : Fin (2 * adj.length)) :
    reducedAdjTableEntry adj F₁T x.1 y.1 = true ↔
      (reducedGraph (tableObstructionInst adj links cost hd hno5)
        (edgeListToSym2Finset adj.length F₁T)).Adj x y := by
  set inst := tableObstructionInst adj links cost hd hno5
  set F₁ := edgeListToSym2Finset adj.length F₁T
  have ha : (if x.1 < adj.length then x.1 else x.1 - adj.length) = (projVert x).1 := by
    simp only [projVert_eq]; split_ifs <;> rfl
  have hb : (if y.1 < adj.length then y.1 else y.1 - adj.length) = (projVert y).1 := by
    simp only [projVert_eq]; split_ifs <;> rfl
  simp only [reducedAdjTableEntry_eq, reducedGraph_adj, reducedAdj_iff]
  rw [ha, hb, Bool.and_eq_true, cAdj_iff adj (projVert x) (projVert y),
    isCutEdgeTable_eq adj links cost hd hno5 (projVert x) (projVert y)]
  refine and_congr_right fun _ => ?_
  cases hcut : isCutEdgeBool inst s(projVert x, projVert y)
  · simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq,
      isDetachedCornerTable_eq adj links cost hd hno5 F₁T hdom]
    have hin : ((F₁T.any fun e => (e.1 == (projVert x).1 && e.2 == (projVert y).1) ||
        (e.1 == (projVert y).1 && e.2 == (projVert x).1)) = true) ↔
          s(projVert x, projVert y) ∈ F₁ :=
      edgeInListTable_iff F₁T hdom (projVert x) (projVert y)
    have hnot : ((F₁T.any fun e => (e.1 == (projVert x).1 && e.2 == (projVert y).1) ||
        (e.1 == (projVert y).1 && e.2 == (projVert x).1)) = false) ↔
          s(projVert x, projVert y) ∉ F₁ := by
      rw [Bool.eq_false_iff]; exact not_congr hin
    refine and_congr hnot ?_
    cases isDetachedCorner inst F₁ (projVert x) <;> cases isDetachedCorner inst F₁ (projVert y) <;>
      simp

/-- Exact correspondence between `reducedInstanceTable` and `reducedInstance` (including that
`reducedInstanceTable` has length `2 * adj.length`, no `5`-obstruction, and matches `reducedGraph`,
`reducedLinks`, and `reducedLinkCost` under `Fin.cast`). -/
theorem reducedInstanceTable_spec (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (F₁T : List (ℕ × ℕ)) (hdom : ∀ e ∈ F₁T, e.1 < adj.length ∧ e.2 < adj.length) :
    let inst := tableObstructionInst adj links cost hd hno5
    let F₁ := edgeListToSym2Finset adj.length F₁T
    let red := reducedInstanceTable adj links cost F₁T
    ∃ (hlen : red.1.length = 2 * adj.length)
      (hno5' : ∀ A B : Finset (Fin red.1.length), ¬ IsObstruction (tableSimpleGraph red.1) 5 A B),
      let inst'' := tableObstructionInst red.1 red.2.1 red.2.2 (by omega) hno5'
      (∀ x y : Fin red.1.length,
        inst''.graph.Adj x y ↔
          (reducedInstance inst F₁).graph.Adj (Fin.cast hlen x) (Fin.cast hlen y)) ∧
      (∀ x y : Fin red.1.length,
        s(x, y) ∈ inst''.links ↔
          s(Fin.cast hlen x, Fin.cast hlen y) ∈ (reducedInstance inst F₁).links) ∧
      (∀ x y : Fin red.1.length,
        inst''.cost s(x, y) =
          (reducedInstance inst F₁).cost s(Fin.cast hlen x, Fin.cast hlen y)) := by
  set inst := tableObstructionInst adj links cost hd hno5
  set F₁ := edgeListToSym2Finset adj.length F₁T
  set red := reducedInstanceTable adj links cost F₁T
  have hlen : red.1.length = 2 * adj.length := by simp [red, reducedInstanceTable_eq]
  have hadj_iff : ∀ x y : Fin red.1.length,
      (tableSimpleGraph red.1).Adj x y ↔
        (reducedGraph inst F₁).Adj (Fin.cast hlen x) (Fin.cast hlen y) := by
    intro x y
    have hx : x.1 < 2 * adj.length := by omega
    have hy : y.1 < 2 * adj.length := by omega
    have hentry : ∀ u < 2 * adj.length, ∀ v < 2 * adj.length,
        adjAt red.1 u v = reducedAdjTableEntry adj F₁T u v := fun u hu v hv => by
      simp only [red, reducedInstanceTable_eq, adjAt_eq, List.getD_eq_getElem?_getD,
        List.getElem?_map,
        List.getElem?_range hu, List.getElem?_range hv, Option.map_some, Option.getD_some]
    have hred1 := reducedAdjTableEntry_iff adj links cost hd hno5 F₁T hdom
      (Fin.cast hlen x) (Fin.cast hlen y)
    have hred2 := reducedAdjTableEntry_iff adj links cost hd hno5 F₁T hdom
      (Fin.cast hlen y) (Fin.cast hlen x)
    simp only [Fin.val_cast] at hred1 hred2
    rw [← cAdj_iff, cAdj_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      hentry x.1 hx y.1 hy, hentry y.1 hy x.1 hx, hred1, hred2]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro h
      exact ⟨fun hEq => (reducedGraph inst F₁).ne_of_adj h (Fin.ext hEq), Or.inl h⟩
  have hno5' : ∀ A B : Finset (Fin red.1.length),
      ¬ IsObstruction (tableSimpleGraph red.1) 5 A B := by
    intro A B hobs
    refine reducedGraph_no_obstruction_five inst F₁
      (A.image (Fin.cast hlen)) (B.image (Fin.cast hlen)) ?_
    obtain ⟨hA, hB, hdisj, hcard, hbip⟩ := hobs
    refine ⟨hA.image _, hB.image _, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvA hvB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvA
      obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hvB
      have : a = b := Fin.cast_injective hlen hEq.symm
      subst this; exact Finset.disjoint_left.mp hdisj ha hb
    · rw [Finset.card_image_of_injective _ (Fin.cast_injective hlen),
        Finset.card_image_of_injective _ (Fin.cast_injective hlen)]
      exact hcard
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact (hadj_iff a' b').mp (hbip a' ha' b' hb')
  refine ⟨hlen, hno5', hadj_iff, fun x y => ?_, fun x y => ?_⟩
  · have hx : x.1 < 2 * adj.length := hlen ▸ x.2
    have hy : y.1 < 2 * adj.length := hlen ▸ y.2
    rw [mem_tableObstructionInst_links_iff]
    have hl_at : ∀ u < 2 * adj.length, ∀ v < 2 * adj.length,
        adjAt red.2.1 u v =
          (reducedAdjTableEntry adj F₁T u v &&
            tabLink adj links (if u < adj.length then u else u - adj.length)
              (if v < adj.length then v else v - adj.length)) := fun u hu v hv => by
      simp only [red, reducedInstanceTable_eq, adjAt_eq, List.getD_eq_getElem?_getD,
        List.getElem?_map,
        List.getElem?_range hu, List.getElem?_range hv, Option.map_some, Option.getD_some]
    have ha : (if x.1 < adj.length then x.1 else x.1 - adj.length) =
      (projVert (Fin.cast hlen x)).1 := by
      simp only [projVert_eq]; simp only [Fin.val_cast]; split_ifs <;> rfl
    have hb : (if y.1 < adj.length then y.1 else y.1 - adj.length) =
      (projVert (Fin.cast hlen y)).1 := by
      simp only [projVert_eq]; simp only [Fin.val_cast]; split_ifs <;> rfl
    have htab_eq : tabLink red.1 red.2.1 x.1 y.1 = true ↔
        (tableSimpleGraph red.1).Adj x y ∧ tabLink adj links (projVert (Fin.cast hlen x)).1
          (projVert (Fin.cast hlen y)).1 = true := by
      simp only [tabLink_eq]
      rw [Bool.and_eq_true, cAdj_iff red.1 x y]
      refine and_congr_right fun hxy => ?_
      rw [cAdj_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, hl_at x.1 hx y.1 hy,
        hl_at y.1 hy x.1 hx, ha, hb, tabLink_symm adj links (projVert (Fin.cast hlen y)).1]
      have hne : x.1 ≠ y.1 := Fin.val_ne_of_ne ((tableSimpleGraph red.1).ne_of_adj hxy)
      have hred_xy : reducedAdjTableEntry adj F₁T x.1 y.1 = true :=
        (reducedAdjTableEntry_iff adj links cost hd hno5 F₁T hdom (Fin.cast hlen x)
          (Fin.cast hlen y)).mpr ((hadj_iff x y).mp hxy)
      have hred_yx : reducedAdjTableEntry adj F₁T y.1 x.1 = true :=
        (reducedAdjTableEntry_iff adj links cost hd hno5 F₁T hdom (Fin.cast hlen y)
          (Fin.cast hlen x)).mpr ((hadj_iff x y).mp hxy).symm
      simp [hne, hred_xy, hred_yx, tabLink_eq]
    rw [htab_eq, hadj_iff x y]
    change _ ↔ s(Fin.cast hlen x, Fin.cast hlen y) ∈
      (reducedGraph inst F₁).edgeFinset.filter fun e => liftEdge e ∈ inst.links
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine and_congr_right fun _ => ?_
    change tabLink adj links (projVert (Fin.cast hlen x)).1 (projVert (Fin.cast hlen y)).1 = true ↔
      s(projVert (Fin.cast hlen x), projVert (Fin.cast hlen y)) ∈ inst.links
    exact (mem_tableObstructionInst_links_iff adj links cost hd hno5 _ _).symm
  · have hx : x.1 < 2 * adj.length := hlen ▸ x.2
    have hy : y.1 < 2 * adj.length := hlen ▸ y.2
    have hmn : min x.1 y.1 < 2 * adj.length := lt_of_le_of_lt (min_le_left _ _) hx
    have hmx : max x.1 y.1 < 2 * adj.length := max_lt hx hy
    have hcost_at : ∀ u < 2 * adj.length, ∀ v < 2 * adj.length,
        natCostAt red.2.2 u v =
          let a := if u < adj.length then u else u - adj.length
          let b := if v < adj.length then v else v - adj.length
          if F₁T.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a) then 0
          else symNatCostAt cost a b := fun u hu v hv => by
      simp only [red, reducedInstanceTable_eq, natCostAt_eq, edgeInListTable_eq,
        List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hu, List.getElem?_range hv,
        Option.map_some, Option.getD_some]
      rfl
    rw [tableObstructionInst_cost_mk]
    change natCostAt red.2.2 (min x.1 y.1) (max x.1 y.1) =
      if s(projVert (Fin.cast hlen x), projVert (Fin.cast hlen y)) ∈ F₁ then 0
      else inst.cost s(projVert (Fin.cast hlen x), projVert (Fin.cast hlen y))
    rw [hcost_at (min x.1 y.1) hmn (max x.1 y.1) hmx]
    dsimp only
    have hpmn : (if min x.1 y.1 < adj.length then min x.1 y.1 else min x.1 y.1 - adj.length) =
        (projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length))).1 := by
      simp only [projVert_eq]; split_ifs <;> rfl
    have hpmx : (if max x.1 y.1 < adj.length then max x.1 y.1 else max x.1 y.1 - adj.length) =
        (projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))).1 := by
      simp only [projVert_eq]; split_ifs <;> rfl
    have hsym_eq : s(projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length)),
        projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))) =
        s(projVert (Fin.cast hlen x), projVert (Fin.cast hlen y)) := by
      rcases le_total x.1 y.1 with h | h
      · have h1 : (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length)) = Fin.cast hlen x :=
          Fin.ext (by simp [min_eq_left h])
        have h2 : (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length)) = Fin.cast hlen y :=
          Fin.ext (by simp [max_eq_right h])
        rw [h1, h2]
      · have h1 : (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length)) = Fin.cast hlen y :=
          Fin.ext (by simp [min_eq_right h])
        have h2 : (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length)) = Fin.cast hlen x :=
          Fin.ext (by simp [max_eq_left h])
        rw [h1, h2, Sym2.eq_swap]
    rw [hpmn, hpmx]
    have hcost_eq : symNatCostAt cost
        (projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length))).1
        (projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))).1 =
        inst.cost s(projVert (Fin.cast hlen x), projVert (Fin.cast hlen y)) := by
      rw [← hsym_eq, tableObstructionInst_cost_mk]
    rw [hcost_eq]
    by_cases hin : s(projVert (Fin.cast hlen x), projVert (Fin.cast hlen y)) ∈ F₁
    · have h1 : (F₁T.any fun e =>
          (e.1 == (projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length))).1 &&
            e.2 == (projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))).1) ||
          (e.1 == (projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))).1 &&
            e.2 == (projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length))).1)) = true :=
        (edgeInListTable_iff F₁T hdom _ _).mpr (hsym_eq ▸ hin)
      simp only [h1, hin, ↓reduceIte]
    · have h1 : (F₁T.any fun e =>
          (e.1 == (projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length))).1 &&
            e.2 == (projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))).1) ||
          (e.1 == (projVert (⟨max x.1 y.1, hmx⟩ : Fin (2 * adj.length))).1 &&
            e.2 == (projVert (⟨min x.1 y.1, hmn⟩ : Fin (2 * adj.length))).1)) = false :=
        Bool.eq_false_iff.mpr fun h => hin (hsym_eq ▸ (edgeInListTable_iff F₁T hdom _ _).mp h)
      simp only [h1, hin, Bool.false_eq_true, ↓reduceIte]

/-- Exact 1:1 equivalence between `liftReducedCoverTable` and `liftReducedCover`. -/
theorem liftReducedCoverTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (F₁T F : List (ℕ × ℕ))
    (hdom1 : ∀ e ∈ F₁T, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2)
    (hdomF : ∀ e ∈ F, e.1 < 2 * adj.length ∧ e.2 < 2 * adj.length ∧
      (if e.1 < adj.length then e.1 else e.1 - adj.length) ≠
      (if e.2 < adj.length then e.2 else e.2 - adj.length)) :
    edgeListToSym2Finset adj.length (liftReducedCoverTable adj.length F₁T F) =
      liftReducedCover (tableObstructionInst adj links cost hd hno5)
        (edgeListToSym2Finset adj.length F₁T) (edgeListToSym2Finset (2 * adj.length) F) := by
  simp only [liftReducedCoverTable_eq_can, liftReducedCover_eq]
  have hdom_all : ∀ e ∈ (F.map fun e =>
        (if e.1 < adj.length then e.1 else e.1 - adj.length,
         if e.2 < adj.length then e.2 else e.2 - adj.length)) ++ F₁T,
      e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h1
      obtain ⟨h1', h2', hne⟩ := hdomF f hf
      exact ⟨by split_ifs <;> omega, by split_ifs <;> omega, hne⟩
    · exact hdom1 e h2
  rw [edgeListToSym2Finset_canonicalize adj.length _ hdom_all]
  ext s; refine Sym2.ind (fun u v => ?_) s
  simp only [edgeListToSym2Finset_eq, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
    List.mem_filterMap, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨e, ⟨f, hf, rfl⟩ | hF1, hs⟩
    · left
      obtain ⟨hf1, hf2, _⟩ := hdomF f hf
      refine ⟨s(⟨f.1, hf1⟩, ⟨f.2, hf2⟩), ⟨f, hf, by simp [hf1, hf2]⟩, ?_⟩
      have h1 : (if f.1 < adj.length then f.1 else f.1 - adj.length) < adj.length := by
        split_ifs <;> omega
      have h2 : (if f.2 < adj.length then f.2 else f.2 - adj.length) < adj.length := by
        split_ifs <;> omega
      simp only [h1, h2, and_self, ↓reduceDIte, Option.some.injEq] at hs
      rw [← hs]
      change s(projVert (⟨f.1, hf1⟩ : Fin (2 * adj.length)),
        projVert (⟨f.2, hf2⟩ : Fin (2 * adj.length))) = _
      congr 1 <;> [ext; ext] <;> (rw [projVert_eq]; split_ifs <;> rfl)
    · right; exact ⟨e, hF1, hs⟩
  · rintro (⟨s', ⟨f, hf, hs'⟩, hEq⟩ | ⟨e, he, hs⟩)
    · obtain ⟨hf1, hf2, _⟩ := hdomF f hf
      simp only [hf1, hf2, and_self, ↓reduceDIte, Option.some.injEq] at hs'
      subst hs'
      refine ⟨(if f.1 < adj.length then f.1 else f.1 - adj.length,
        if f.2 < adj.length then f.2 else f.2 - adj.length), Or.inl ⟨f, hf, rfl⟩, ?_⟩
      have h1 : (if f.1 < adj.length then f.1 else f.1 - adj.length) < adj.length := by
        split_ifs <;> omega
      have h2 : (if f.2 < adj.length then f.2 else f.2 - adj.length) < adj.length := by
        split_ifs <;> omega
      simp only [h1, h2, and_self, ↓reduceDIte, Option.some.injEq]
      rw [← hEq]
      change _ = s(projVert (⟨f.1, hf1⟩ : Fin (2 * adj.length)),
        projVert (⟨f.2, hf2⟩ : Fin (2 * adj.length)))
      congr 1 <;> [ext; ext] <;> (rw [projVert_eq]; split_ifs <;> rfl)
    · exact ⟨e, Or.inr he, hs⟩

/-- **Lemma (`lem:reducedegrees`, `main.tex:235-239`) with Polynomial-Time Certificates**:
`computePartialCoverTable`, `reducedInstanceTable`, and `liftReducedCoverTable` are all computable
in polynomial time (`ComputableInPolyTime`) and satisfy every structural, cost, and lifting claim
of `Lemma~\ref{lem:reducedegrees}` (with `componentDegree ≤ 2`; see `README.md` for degree-`0`
components). -/
theorem lemma_reducedegrees_polyTime :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        computePartialCoverTable p.1 p.2.1 p.2.2)
      encObs4Table (encOption encEdgeList) ∧
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × List (ℕ × ℕ) =>
        reducedInstanceTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encObs4Table encEdgeList) encObs4Table ∧
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) => liftReducedCoverTable p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encEdgeList encEdgeList)) encEdgeList ∧
    ∀ (adj links : List (List Bool)) (cost : List (List ℕ))
      (hd : 4 ≤ adj.length)
      (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B),
      let inst := tableObstructionInst adj links cost hd hno5
      (computePartialCoverTable adj links cost = none →
        ¬ ∃ opt, IsFeasibleObstructionCover inst opt) ∧
      ∀ F₁T, computePartialCoverTable adj links cost = some F₁T →
        let F₁ := edgeListToSym2Finset adj.length F₁T
        F₁ ⊆ inst.links ∧
        (∀ opt, IsFeasibleObstructionCover inst opt →
          2 * coverCost inst F₁ ≤ coverCost inst opt) ∧
        (∀ comp ∈ (findChainDecompositionData (reducedInstance inst F₁).graph).1,
          componentDegree (reducedInstance inst F₁).graph comp.verts ≤ 2) ∧
        (∀ opt, IsFeasibleObstructionCover inst opt →
          ∃ opt'', IsFeasibleObstructionCover (reducedInstance inst F₁) opt'' ∧
            coverCost (reducedInstance inst F₁) opt'' ≤ coverCost inst opt) ∧
        (∀ F, IsFeasibleObstructionCover (reducedInstance inst F₁) F →
          IsFeasibleObstructionCover inst (liftReducedCover inst F₁ F) ∧
          coverCost inst (liftReducedCover inst F₁ F) ≤
            coverCost (reducedInstance inst F₁) F + coverCost inst F₁) := by
  refine ⟨computableInPolyTime_computePartialCoverTable,
    computableInPolyTime_reducedInstanceTable,
    computableInPolyTime_liftReducedCoverTable,
    fun adj links cost hd hno5 => ?_⟩
  have hred := lemma_reducedegrees (tableObstructionInst adj links cost hd hno5)
  have heq := computePartialCoverTable_eq adj links cost hd hno5
  refine ⟨fun hnone => hred.1 (by rw [← heq, hnone]; rfl), fun F₁T hsome => ?_⟩
  exact hred.2 (edgeListToSym2Finset adj.length F₁T) (by rw [← heq, hsome]; rfl)

end Papers.arxiv_2311_17010

