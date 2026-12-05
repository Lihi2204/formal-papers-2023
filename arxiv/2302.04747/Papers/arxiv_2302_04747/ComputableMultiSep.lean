module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableMultiSepCore

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Rooted Structured Planar Separator Specification (Lemma 12)

This module proves `findMultiRootSep_spec` (**Polynomial-Time Lemma 12** of Friggstad and Mousavi,
`arXiv:2302.04747`): on every well-formed, planar, distance-bounded `WorkInst` with valid original
edge IDs, `findMultiRootSep` returns a multi-rooted partial arborescence `T` represented by
`maskOfIds` with `edgeSetCost M.cost T.arbEdges ≤ 4 * T.usedRoots.card * W.est` whose vertex set
halves the terminal count in every weakly connected component of `G \ V(T)`.

## Main results

* `Papers.arxiv_2302_04747.findMultiRootSep_uncond`: unconditional terminal-halving soundness.
* `Papers.arxiv_2302_04747.isHalfWeightSeparator_of_buildSubInsts_all`: half-weight separator
  from terminal-halving check.
* `Papers.arxiv_2302_04747.findMultiRootSep_spec`: exact correctness of `findMultiRootSep`.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-! ### Unconditional Soundness and Half-Weight Separator Conversion -/

/-- Unconditional guarantee of `findMultiRootSep`: whenever it returns `some (Tverts, (Tids, rT))`,
`rT ∈ W.verts`, `rT ∈ Tverts`, and every subinstance in `buildSubInsts W Tverts rT` has at most
half as many terminals as `W`. -/
theorem findMultiRootSep_uncond {W : WorkInst} {Tverts Tids : List ℕ} {rT : ℕ}
    (h : findMultiRootSep W = some (Tverts, (Tids, rT))) :
    rT ∈ W.verts ∧ rT ∈ Tverts ∧
      ∀ sub ∈ buildSubInsts W Tverts rT, 2 * sub.terminals.length ≤ W.terminals.length :=
  findMultiRootSep_some_invariants h

/-- If every subinstance of `buildSubInsts W Tverts rT` has at most half as many terminals as `W`,
then `Tverts.toFinset` is a half-weight separator for terminal indicator weights. -/
theorem isHalfWeightSeparator_of_buildSubInsts_all (W : WorkInst) (hwf : W.WellFormed)
    (Tverts : List ℕ) (rT : ℕ)
    (hall : ∀ sub ∈ buildSubInsts W Tverts rT, 2 * sub.terminals.length ≤ W.terminals.length) :
    IsHalfWeightSeparator (W.toMRDSTInstance hwf).graph
      (fun v => if v ∈ (W.toMRDSTInstance hwf).terminals then (1 : ℝ) else 0)
      Tverts.toFinset := by
  classical
  let M := W.toMRDSTInstance hwf
  let w : ℕ → ℝ := fun v => if v ∈ M.terminals then (1 : ℝ) else 0
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  have htot : ∑ v ∈ vertexFinset M.graph, w v = (M.terminals.card : ℝ) := by
    simp only [w, Finset.sum_boole]
    congr 1; congr 1; ext v
    simp only [Finset.mem_filter, mem_vertexFinset]
    exact ⟨fun h => h.2, fun h => ⟨M.terminals_sub v h, h⟩⟩
  rw [isHalfWeightSeparator_iff]
  intro u hu
  let Cu := weakCompAfterRemoval M.graph Tverts.toFinset u
  have hCu_in : Cu ∈ weakComponentsAfterRemoval M.graph Tverts.toFinset :=
    mem_weakComponentsAfterRemoval.mpr ⟨u, hu, rfl⟩
  have hCu_mem : Cu ∈ (weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts).map List.toFinset := by
    rw [← List.mem_toFinset, hwc.2.2]; exact hCu_in
  obtain ⟨C, hC_comps, hC_eq⟩ := List.mem_map.mp hCu_mem
  have hsum_Cu : ∑ v ∈ Cu, w v = ((Cu ∩ M.terminals).card : ℝ) := by
    simp only [w, Finset.sum_boole]
    congr 1
  have hdel : (Finset.univ.filter fun e : Fin M.graph.edges.length =>
      (M.graph.edges[e]).1 ∉ Tverts.toFinset ∧ (M.graph.edges[e]).2 ∉ Tverts.toFinset) =
      graphDelEdges M.graph Tverts.toFinset := by
    ext e; simp [mem_graphDelEdges]
  have hCu_eq_filt : ((vertexFinset M.graph \ Tverts.toFinset).filter fun v =>
      WeaklyReachable M.graph (Finset.univ.filter fun e =>
        (M.graph.edges[e]).1 ∉ Tverts.toFinset ∧ (M.graph.edges[e]).2 ∉ Tverts.toFinset) u v) =
      Cu := by
    ext v; rw [hdel, mem_weakCompAfterRemoval, Finset.mem_filter]
  change ∑ v ∈ _, w v ≤ (∑ v ∈ vertexFinset M.graph, w v) / 2
  rw [hCu_eq_filt, hsum_Cu, htot]
  by_cases hne : W.terminals.any (fun t => memNat t C) = true
  · have hC_ne : C ∈ (weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts).filter
        (fun C => W.terminals.any fun t => memNat t C) := List.mem_filter.mpr ⟨hC_comps, hne⟩
    have hsub_mem : buildOneSubInst W Tverts rT C ∈ buildSubInsts W Tverts rT :=
      List.mem_map_of_mem hC_ne
    have hle := hall _ hsub_mem
    have hXsub : (W.terminals.filter fun t => memNat t C).length = (Cu ∩ M.terminals).card := by
      have hset : (W.terminals.filter fun t => memNat t C).toFinset = Cu ∩ M.terminals := by
        ext x; rw [← hC_eq]
        simp [M, WorkInst.toMRDSTInstance_terminals, memNat_eq_true_iff, and_comm]
      rw [← hset, List.toFinset_card_of_nodup (hwf.2.2.2.2.2.2.1.filter _)]
    have hXW : W.terminals.length = M.terminals.card :=
      (List.toFinset_card_of_nodup hwf.2.2.2.2.2.2.1).symm
    have hnat : 2 * (Cu ∩ M.terminals).card ≤ M.terminals.card := by
      rw [← hXsub, ← hXW]; exact hle
    have hreal : (2 : ℝ) * ((Cu ∩ M.terminals).card : ℝ) ≤ (M.terminals.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  · have hempty : Cu ∩ M.terminals = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Finset.mem_inter, ← hC_eq, List.mem_toFinset] at ht
      have htW : t ∈ W.terminals := List.mem_toFinset.mp ht.2
      exact hne (List.any_eq_true.mpr ⟨t, htW, (memNat_eq_true_iff _ _).mpr ht.1⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Edge-List Preservation Helpers -/

/-- `Reachable` depends only on `G.edges`, not on `G.vertices`. -/
private theorem reachable_same_edges {V₁ V₂ : List ℕ} {E : List (ℕ × ℕ)}
    {F : Finset (Fin E.length)} {u v : ℕ}
    (h : Reachable ⟨V₁, E⟩ F u v) : Reachable ⟨V₂, E⟩ F u v := by
  obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp h
  have hw : ∀ {a : ℕ} {l : List (Fin E.length)},
      IsDiwalk ⟨V₁, E⟩ F a v l → IsDiwalk ⟨V₂, E⟩ F a v l := by
    intro a l hl
    induction l generalizing a with
    | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
    | cons e es ih =>
      rw [isDiwalk_cons] at hl ⊢
      exact ⟨hl.1, hl.2.1, ih hl.2.2⟩
  exact Reachable.of_isDiwalk (hw hp.isDiwalk)

/-- `WeaklyReachable` depends only on `G.edges`, not on `G.vertices`. -/
private theorem weaklyReachable_same_edges {V₁ V₂ : List ℕ} {E : List (ℕ × ℕ)}
    {F : Finset (Fin E.length)} {u v : ℕ}
    (h : WeaklyReachable ⟨V₁, E⟩ F u v) : WeaklyReachable ⟨V₂, E⟩ F u v := by
  rw [weaklyReachable_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    refine ih.trans (Relation.ReflTransGen.single ?_)
    rw [weakAdj_iff] at hab ⊢
    exact hab

/-- `IsUWalk` and `uwalkVertices` depend only on `G.edges`, not on `G.vertices`. -/
private theorem isUWalk_same_edges {V₁ V₂ : List ℕ} {E : List (ℕ × ℕ)}
    {F : Finset (Fin E.length)} {u v : ℕ} {p : List (Dart ⟨V₁, E⟩)}
    (hp : IsUWalk ⟨V₁, E⟩ F u v p) :
    IsUWalk ⟨V₂, E⟩ F u v p ∧ uwalkVertices ⟨V₂, E⟩ u p = uwalkVertices ⟨V₁, E⟩ u p := by
  induction p generalizing u with
  | nil => rw [isUWalk_nil] at hp; exact ⟨by rw [isUWalk_nil]; exact hp, by simp⟩
  | cons d ds ih =>
    rw [isUWalk_cons] at hp
    have hv1 : Dart.vertex (G := ⟨V₂, E⟩) d = Dart.vertex (G := ⟨V₁, E⟩) d := by
      have h1 := Dart.edge_eq_vertices (G := ⟨V₁, E⟩) d.1
      have h2 := Dart.edge_eq_vertices (G := ⟨V₂, E⟩) d.1
      rcases d with ⟨e, _ | _⟩
      · exact (congrArg Prod.fst h2).symm.trans (congrArg Prod.fst h1)
      · exact (congrArg Prod.snd h2).symm.trans (congrArg Prod.snd h1)
    have hv2 : Dart.vertex (G := ⟨V₂, E⟩) d.reverse = Dart.vertex (G := ⟨V₁, E⟩) d.reverse := by
      have h1 := Dart.edge_eq_vertices (G := ⟨V₁, E⟩) d.1
      have h2 := Dart.edge_eq_vertices (G := ⟨V₂, E⟩) d.1
      rcases d with ⟨e, _ | _⟩
      · exact (congrArg Prod.snd h2).symm.trans (congrArg Prod.snd h1)
      · exact (congrArg Prod.fst h2).symm.trans (congrArg Prod.fst h1)
    obtain ⟨hw, hv⟩ := ih hp.2.2
    refine ⟨?_, ?_⟩
    · rw [isUWalk_cons]
      exact ⟨hp.1, hv1.trans hp.2.1, hv2.symm ▸ hw⟩
    · rw [uwalkVertices_cons, uwalkVertices_cons]
      exact congrArg (u :: ·) (hv2 ▸ hv)

/-- `treePathVerts` is unchanged when two spanning trees have the same `edges` on graphs with the
same `.edges` list. -/
private theorem treePathVerts_same_edges {V₁ V₂ : List ℕ} {E : List (ℕ × ℕ)} {r₁ v : ℕ}
    (T₁ : SpanningTree ⟨V₁, E⟩ r₁) (T₂ : SpanningTree ⟨V₂, E⟩ r₁) (hE : T₁.edges = T₂.edges)
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂) :
    treePathVerts T₁ r₁ v = treePathVerts T₂ r₁ v := by
  obtain ⟨p, hp⟩ := T₁.exists_isUPath T₁.root_mem hv₁
  obtain ⟨hw₂, hv_eq⟩ := isUWalk_same_edges (V₂ := V₂) hp.isUWalk
  have hp₂ : IsUPath ⟨V₂, E⟩ T₂.edges r₁ v p :=
    IsUPath.mk (hE ▸ hw₂) (hv_eq.symm ▸ hp.nodup_vertices)
  rw [← T₁.uwalkVertices_eq_treePathVerts T₁.root_mem hv₁ hp,
    ← T₂.uwalkVertices_eq_treePathVerts T₂.root_mem hv₂ hp₂, hv_eq]

/-- Mapping `List.getD` over a filtered range of indices reproduces `List.filter` on the mapped
list. -/
private theorem indRaw_eq_induced_edges (edges : List WorkEdge) (K : List ℕ) :
    let indPos := (List.range edges.length).filter fun idx =>
      let e := edges.getD idx ((0, 0), (0, 0))
      memNat e.1.1 K && memNat e.1.2 K
    (indPos.map fun idx => (edges.getD idx ((0, 0), (0, 0))).1) =
      (edges.map Prod.fst).filter fun e => decide (e.1 ∈ K.toFinset ∧ e.2 ∈ K.toFinset) := by
  intro indPos
  have hgen : ∀ (l : List WorkEdge) (p : WorkEdge → Bool),
      ((List.range l.length).filter fun idx => p (l.getD idx ((0, 0), (0, 0)))).map
        (fun idx => (l.getD idx ((0, 0), (0, 0))).1) =
      (l.filter p).map Prod.fst := by
    intro l p
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton xs x ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.map_append, List.filter_append, List.map_append]
      congr 1
      · have hfilt : ((List.range xs.length).filter fun idx =>
            p ((xs ++ [x]).getD idx ((0, 0), (0, 0)))) =
            ((List.range xs.length).filter fun idx => p (xs.getD idx ((0, 0), (0, 0)))) := by
          refine List.filter_congr fun idx hidx => ?_
          have hlt : idx < xs.length := List.mem_range.mp hidx
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt,
            List.getElem_append_left hlt]
        rw [hfilt, ← ih]
        refine List.map_congr_left fun idx hidx => ?_
        have hlt : idx < xs.length := List.mem_range.mp (List.mem_filter.mp hidx).1
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt,
          List.getElem_append_left hlt]
      · simp only [List.filter_cons, List.filter_nil]
        have hget : (xs ++ [x]).getD xs.length ((0, 0), (0, 0)) = x := by
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
          simp
        rw [hget]
        cases p x <;> simp
  have hpred : (fun e : ℕ × ℕ => decide (e.1 ∈ K.toFinset ∧ e.2 ∈ K.toFinset)) =
      (fun e : ℕ × ℕ => memNat e.1 K && memNat e.2 K) := by
    funext e; rw [Bool.eq_iff_iff]; simp [memNat_eq_true_iff]
  rw [hpred, List.filter_map]
  exact hgen edges (fun e => memNat e.1.1 K && memNat e.1.2 K)

/-! ### Case B Core (Parametrized Over Tree Table to Prevent `whnf` Unfolding) -/

/-- Case B triple-search correctness parametrized over precomputed `edgesT` and `treeTbl`. -/
private theorem findMultiSepFromTree_spec (W : WorkInst) (hwf : W.WellFormed) (costs : List ℕ)
    (hids : W.OrigIdsValid costs) (hP : IsPlanar (W.toMRDSTInstance hwf).graph)
    (hdist : ∀ v ∈ W.verts,
      distFromSet (W.toMRDSTInstance hwf).graph (W.toMRDSTInstance hwf).cost
        (W.toMRDSTInstance hwf).roots v ≤ ((W.est : ℝ) : WithTop ℝ))
    (K : List ℕ) (hK_sub : ∀ v ∈ K, v ∈ W.verts)
    (hK_heavy : W.terminals.length <
      (W.terminals.filter fun t => memNat t K).length +
        (W.terminals.filter fun t => memNat t K).length)
    (hK_closed : ∀ {a b : ℕ}, a ∈ K.toFinset →
      WeaklyReachable (W.toMRDSTInstance hwf).graph Finset.univ a b →
      b ∈ (W.toMRDSTInstance hwf).graph.vertices → b ∈ K.toFinset)
    (r₁ : ℕ) (hr₁R : r₁ ∈ (W.toMRDSTInstance hwf).roots) (hr₁K : r₁ ∈ K)
    (A : (r : ℕ) → r ∈ (W.toMRDSTInstance hwf).roots →
      PartialArborescence (W.toMRDSTInstance hwf).graph r)
    (hA_verts : ∀ r (hr : r ∈ (W.toMRDSTInstance hwf).roots) v, v ∈ (A r hr).verts ↔
      v ∈ W.verts ∧ ((multiBFS W.verts W.edges W.roots).getD (W.verts.idxOf v) none).isSome = true ∧
        (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).2 = r)
    (hA_disj : ∀ r₁ (h₁ : r₁ ∈ (W.toMRDSTInstance hwf).roots)
      r₂ (h₂ : r₂ ∈ (W.toMRDSTInstance hwf).roots), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    (hA_cov : ∀ v ∈ W.verts, ∃ r, ∃ hr : r ∈ (W.toMRDSTInstance hwf).roots, v ∈ (A r hr).verts)
    (hA_tr : ∀ r (hr : r ∈ (W.toMRDSTInstance hwf).roots) v, v ∈ (A r hr).verts →
      ∃ (hp_lt : ∀ idx ∈ (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).1.2.1,
          idx < (W.toMRDSTInstance hwf).graph.edges.length),
        let q : List (Fin (W.toMRDSTInstance hwf).graph.edges.length) :=
          (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).1.2.1.attach.map
            fun x => ⟨x.1, hp_lt x.1 x.2⟩
        IsDipath (W.toMRDSTInstance hwf).graph (A r hr).edges r v q ∧
        (walkCost (W.toMRDSTInstance hwf).cost q : WithTop ℝ) =
          distFromSet (W.toMRDSTInstance hwf).graph (W.toMRDSTInstance hwf).cost
            (W.toMRDSTInstance hwf).roots v)
    (eMap : Fin (inducedGraph (W.toMRDSTInstance hwf).graph K.toFinset).edges.length ≃
      {e : Fin (W.toMRDSTInstance hwf).graph.edges.length //
        ((W.toMRDSTInstance hwf).graph.edges[e]).1 ∈ K.toFinset ∧
        ((W.toMRDSTInstance hwf).graph.edges[e]).2 ∈ K.toFinset})
    (heMap : ∀ j, (inducedGraph (W.toMRDSTInstance hwf).graph K.toFinset).edges[j] =
      (W.toMRDSTInstance hwf).graph.edges[(eMap j).1])
    (T' : SpanningTree (inducedGraph (W.toMRDSTInstance hwf).graph K.toFinset) r₁)
    (hAKsubT' : ∀ r (hr : r ∈ (W.toMRDSTInstance hwf).roots.filter (· ∈ K.toFinset)),
      (liftArbToInduced (A r (Finset.mem_filter.mp hr).1) (fun v hv => by
          have hrK : r ∈ K.toFinset := (Finset.mem_filter.mp hr).2
          have hrv := ((A r (Finset.mem_filter.mp hr).1).weaklyReachable hv).mono
            (Finset.subset_univ _)
          exact hK_closed hrK hrv ((A r (Finset.mem_filter.mp hr).1).verts_sub v hv))
        eMap heMap).edges ⊆ T'.edges)
    (edgesT : List WorkEdge) (treeTbl : List BfsEntry)
    (htree_tr : ∀ v ∈ K, (traceBfs K edgesT treeTbl v).1.1.toFinset = treePathVerts T' r₁ v) :
    let M := W.toMRDSTInstance hwf
    let tbl := multiBFS W.verts W.edges W.roots
    ∃ (Tverts Tids : List ℕ) (T : MultiRootedPartialArborescence M.graph M.roots),
      findMultiSepFromTree W tbl K edgesT treeTbl r₁ = some (Tverts, (Tids, r₁)) ∧
      r₁ ∈ T.verts ∧
      Tverts.toFinset = T.verts ∧
      MaskRepresents W hwf costs.length (maskOfIds costs.length Tids) T.arbEdges ∧
      edgeSetCost M.cost T.arbEdges ≤ 4 * (T.usedRoots.card : ℝ) * (W.est : ℝ) ∧
      IsHalfWeightSeparator M.graph (fun v => if v ∈ M.terminals then (1 : ℝ) else 0) T.verts := by
  intro M tbl
  classical
  let GK_ind : Graph := inducedGraph M.graph K.toFinset
  let w : ℕ → ℝ := fun v => if v ∈ M.terminals then (1 : ℝ) else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
  have hPK : IsPlanar GK_ind := isPlanar_inducedGraph M.valid hP K.toFinset
  obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, hsepK⟩ :=
    thorup_planar_separator (validGraph_inducedGraph M.graph K.toFinset) hPK T' hw
  have hw₁K : w₁ ∈ K := List.mem_toFinset.mp (Finset.mem_toList.mp hw₁)
  have hw₂K : w₂ ∈ K := List.mem_toFinset.mp (Finset.mem_toList.mp hw₂)
  have hw₃K : w₃ ∈ K := List.mem_toFinset.mp (Finset.mem_toList.mp hw₃)
  have hw_mem : (w₁, (w₂, w₃)) ∈ allTriples K := mem_allTriples.mpr ⟨hw₁K, hw₂K, hw₃K⟩
  have hgood_w : isGoodMultiSepTriple W tbl K edgesT treeTbl r₁ (w₁, (w₂, w₃)) = true := by
    obtain ⟨Tw, hr₁Tw, hres1_w, hSw_sub, -, -⟩ :=
      multiSep_of_triple W hwf costs hids hdist K hK_sub hK_closed r₁ hr₁R hr₁K A hA_verts
        hA_disj hA_cov hA_tr eMap heMap T' hAKsubT' edgesT treeTbl htree_tr (w₁, (w₂, w₃))
        hw₁K hw₂K hw₃K
    let Sw := treePathVerts T' r₁ w₁ ∪ treePathVerts T' r₁ w₂ ∪ treePathVerts T' r₁ w₃
    have hsepTw : IsHalfWeightSeparator M.graph w Tw.verts := by
      rw [isHalfWeightSeparator_iff]
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huV, huNotT⟩
      let Gdel : Finset (Fin M.graph.edges.length) :=
        Finset.univ.filter fun e =>
          (M.graph.edges[e]).1 ∉ Tw.verts ∧ (M.graph.edges[e]).2 ∉ Tw.verts
      let Cu : Finset ℕ := (vertexFinset M.graph \ Tw.verts).filter fun v =>
        WeaklyReachable M.graph Gdel u v
      change ∑ v ∈ Cu, w v ≤ (∑ v ∈ vertexFinset M.graph, w v) / 2
      by_cases huK : u ∈ K.toFinset
      · let GKdel : Finset (Fin GK_ind.edges.length) :=
          Finset.univ.filter fun j => (GK_ind.edges[j]).1 ∉ Sw ∧ (GK_ind.edges[j]).2 ∉ Sw
        have huGK : u ∈ vertexFinset GK_ind \ Sw :=
          Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr (Finset.mem_toList.mpr huK),
            fun h => huNotT (hSw_sub h)⟩
        have hsep_u := (isHalfWeightSeparator_iff GK_ind w Sw).mp hsepK u huGK
        have hCu_sub : Cu ⊆ (vertexFinset GK_ind \ Sw).filter
            (fun v => WeaklyReachable GK_ind GKdel u v) := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, huv⟩
          rcases Finset.mem_sdiff.mp hvS with ⟨hvV, hvNotT⟩
          have hvK : v ∈ K.toFinset :=
            hK_closed huK (huv.mono (Finset.subset_univ _)) (mem_vertexFinset.mp hvV)
          have huvK : WeaklyReachable GK_ind GKdel u v :=
            weaklyReachable_induced_of_closed M.valid hK_closed eMap heMap
              (fun e h1 h2 heGdel => by
                have hj_eq : GK_ind.edges[eMap.symm ⟨e, h1, h2⟩] = M.graph.edges[e] := by
                  rw [heMap]; simp [M]
                have he_notT := (Finset.mem_filter.mp heGdel).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hj_eq]; exact fun h => he_notT.1 (hSw_sub h),
                  by rw [hj_eq]; exact fun h => he_notT.2 (hSw_sub h)⟩)
              huK huv
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr (Finset.mem_toList.mpr hvK),
              fun h => hvNotT (hSw_sub h)⟩, huvK⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hCu_sub (fun x _ _ => hw x)
        have hGK_sub : vertexFinset GK_ind ⊆ vertexFinset M.graph := fun x hx =>
          mem_vertexFinset.mpr (hK_sub x (List.mem_toFinset.mp (Finset.mem_toList.mp
            (mem_vertexFinset.mp hx))))
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hGK_sub (fun x _ _ => hw x)
        linarith
      · have hdisj_CuK : Disjoint Cu K.toFinset := by
          rw [Finset.disjoint_left]; intro v hvCu hvK
          exact huK (hK_closed hvK ((Finset.mem_filter.mp hvCu).2.mono
            (Finset.subset_univ _)).symm (mem_vertexFinset.mp huV))
        have hunion : Cu ∪ K.toFinset ⊆ vertexFinset M.graph := fun v hv => by
          rcases Finset.mem_union.mp hv with hvCu | hvK
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvCu).1).1
          · exact mem_vertexFinset.mpr (hK_sub v (List.mem_toFinset.mp hvK))
        have hsum_u : ∑ v ∈ Cu, w v + ∑ v ∈ K.toFinset, w v ≤
            ∑ v ∈ vertexFinset M.graph, w v := by
          rw [← Finset.sum_union hdisj_CuK]
          exact Finset.sum_le_sum_of_subset_of_nonneg hunion (fun x _ _ => hw x)
        have hsum_K : ∑ v ∈ K.toFinset, w v =
            ((W.terminals.filter fun t => memNat t K).length : ℝ) := by
          simp only [w, Finset.sum_boole]
          have hset : K.toFinset.filter (· ∈ M.terminals) =
              (W.terminals.filter fun t => memNat t K).toFinset := by
            ext x; simp [M, WorkInst.toMRDSTInstance_terminals, memNat_eq_true_iff, and_comm]
          rw [hset, List.toFinset_card_of_nodup (hwf.2.2.2.2.2.2.1.filter _)]
        have hsum_V : ∑ v ∈ vertexFinset M.graph, w v = (W.terminals.length : ℝ) := by
          simp only [w, Finset.sum_boole]
          have hset : (vertexFinset M.graph).filter (· ∈ M.terminals) = M.terminals := by
            ext x; simp only [Finset.mem_filter, mem_vertexFinset]
            exact ⟨fun h => h.2, fun h => ⟨M.terminals_sub x h, h⟩⟩
          rw [hset]
          exact_mod_cast List.toFinset_card_of_nodup hwf.2.2.2.2.2.2.1
        have hK_gt : (W.terminals.length : ℝ) <
            2 * ((W.terminals.filter fun t => memNat t K).length : ℝ) := by
          have : W.terminals.length < 2 * (W.terminals.filter fun t => memNat t K).length := by
            omega
          exact_mod_cast this
        linarith
    rw [isGoodMultiSepTriple_eq_true_iff]
    refine ⟨List.mem_toFinset.mp (hres1_w.symm ▸ hr₁Tw), fun sub hsub => ?_⟩
    obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hsub
    have hwc_w := weakCompsAfter_spec W.verts (W.edges.map Prod.fst)
      (extractMultiSepTriple W tbl K edgesT treeTbl (w₁, (w₂, w₃))).1 hwf.1
      (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
    have hC_in : C.toFinset ∈ weakComponentsAfterRemoval M.graph Tw.verts := by
      have h0 := (hwc_w.1 C (List.mem_filter.mp hC_ne).1).2.2
      change C.toFinset ∈ weakComponentsAfterRemoval M.graph
        (extractMultiSepTriple W tbl K edgesT treeTbl (w₁, (w₂, w₃))).1.toFinset at h0
      rwa [show (extractMultiSepTriple W tbl K edgesT treeTbl (w₁, (w₂, w₃))).1.toFinset =
        Tw.verts from hres1_w] at h0
    have hcard := card_inter_terminals_le_half M.terminals_sub hsepTw hC_in
    have hXsub : (W.terminals.filter fun t => memNat t C).length =
        (C.toFinset ∩ M.terminals).card := by
      have hset : (W.terminals.filter fun t => memNat t C).toFinset = C.toFinset ∩ M.terminals := by
        ext x; simp [M, WorkInst.toMRDSTInstance_terminals, memNat_eq_true_iff, and_comm]
      rw [← hset, List.toFinset_card_of_nodup (hwf.2.2.2.2.2.2.1.filter _)]
    have hXW : W.terminals.length = M.terminals.card :=
      (List.toFinset_card_of_nodup hwf.2.2.2.2.2.2.1).symm
    change 2 * (W.terminals.filter fun t => memNat t C).length ≤ W.terminals.length
    omega
  cases htr_find : (allTriples K).find? (isGoodMultiSepTriple W tbl K edgesT treeTbl r₁) with
  | none =>
    exact absurd hgood_w (by simpa using List.find?_eq_none.mp htr_find _ hw_mem)
  | some tr =>
    have htr_mem : tr ∈ allTriples K := List.mem_of_find?_eq_some htr_find
    have htr_good : isGoodMultiSepTriple W tbl K edgesT treeTbl r₁ tr = true :=
      List.find?_some htr_find
    rcases tr with ⟨u₁, u₂, u₃⟩
    obtain ⟨hu₁K, hu₂K, hu₃K⟩ := mem_allTriples.mp htr_mem
    obtain ⟨T, hr₁T, hres1, -, hmask, hcost⟩ :=
      multiSep_of_triple W hwf costs hids hdist K hK_sub hK_closed r₁ hr₁R hr₁K A hA_verts
        hA_disj hA_cov hA_tr eMap heMap T' hAKsubT' edgesT treeTbl htree_tr (u₁, (u₂, u₃))
        hu₁K hu₂K hu₃K
    have hall_tr : ∀ sub ∈ buildSubInsts W
        (extractMultiSepTriple W tbl K edgesT treeTbl (u₁, (u₂, u₃))).1 r₁,
        2 * sub.terminals.length ≤ W.terminals.length :=
      ((isGoodMultiSepTriple_eq_true_iff ..).mp htr_good).2
    have hsepT : IsHalfWeightSeparator M.graph w T.verts := by
      rw [← hres1]
      exact isHalfWeightSeparator_of_buildSubInsts_all W hwf _ r₁ hall_tr
    let res := extractMultiSepTriple W tbl K edgesT treeTbl (u₁, (u₂, u₃))
    refine ⟨res.1, res.2, T, ?_, hr₁T, hres1, hmask, hcost, hsepT⟩
    exact findMultiSepFromTree_eq_some W tbl K edgesT treeTbl r₁ (u₁, (u₂, u₃)) htr_find

/-! ### Main Specification Theorem (`findMultiRootSep_spec`, Polynomial-Time Lemma 12) -/

/-- Exact correctness of `findMultiRootSep` (**Polynomial-Time Lemma 12** for multi-rooted planar
distance-bounded `WorkInst`). -/
theorem findMultiRootSep_spec (W : WorkInst) (hwf : W.WellFormed) (costs : List ℕ)
    (hids : W.OrigIdsValid costs)
    (hP : IsPlanar (W.toMRDSTInstance hwf).graph)
    (hdist : ∀ v ∈ W.verts,
      distFromSet (W.toMRDSTInstance hwf).graph (W.toMRDSTInstance hwf).cost
        (W.toMRDSTInstance hwf).roots v ≤ ((W.est : ℝ) : WithTop ℝ)) :
    let M := W.toMRDSTInstance hwf
    ∃ (Tverts Tids : List ℕ) (rT : ℕ) (T : MultiRootedPartialArborescence M.graph M.roots),
      findMultiRootSep W = some (Tverts, (Tids, rT)) ∧
      rT ∈ T.verts ∧
      Tverts.toFinset = T.verts ∧
      MaskRepresents W hwf costs.length (maskOfIds costs.length Tids) T.arbEdges ∧
      edgeSetCost M.cost T.arbEdges ≤ 4 * (T.usedRoots.card : ℝ) * (W.est : ℝ) ∧
      IsHalfWeightSeparator M.graph (fun v => if v ∈ M.terminals then (1 : ℝ) else 0) T.verts := by
  intro M
  classical
  have hR_ne : W.roots ≠ [] := hwf.2.2.2.1
  have hnil : (W.roots.length == 0) = false := by
    cases hR : W.roots with
    | nil => exact (hR_ne hR).elim
    | cons _ _ => rfl
  let r₀ := W.roots.getD 0 0
  have hr₀_mem : r₀ ∈ W.roots := by
    cases hR : W.roots with
    | nil => exact (hR_ne hR).elim
    | cons a as => simp [r₀, hR]
  have hr₀_V : r₀ ∈ W.verts := hwf.2.2.1 r₀ hr₀_mem
  have hr₀_not : (!memNat r₀ W.verts) = false := by
    simp [(memNat_eq_true_iff _ _).mpr hr₀_V]
  have hwc0 := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) [] hwf.1
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
  let comps0 := weakCompsAfter W.verts (W.edges.map Prod.fst) []
  let heavyPred : List ℕ → Bool := fun C =>
    let tc := (W.terminals.filter fun t => memNat t C).length
    decide (W.terminals.length < tc + tc)
  have hfind_eq : findMultiRootSep W = (comps0.find? heavyPred).elim
      (if (buildSubInsts W [r₀] r₀).all fun sub =>
          decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)
       then some ([r₀], ([], r₀))
       else none)
      (fun K => findMultiSepOnComp W K) :=
    findMultiRootSep_eq_of_valid W hnil ((memNat_eq_true_iff _ _).mpr hr₀_V)
  cases hhv : comps0.find? heavyPred with
  | none =>
    have hr₀_R : r₀ ∈ M.roots := List.mem_toFinset.mpr hr₀_mem
    let T := MultiRootedPartialArborescence.singleton M.graph M.roots r₀ hr₀_R hr₀_V
    have hT_verts : T.verts = {r₀} :=
      MultiRootedPartialArborescence.singleton_verts M.graph M.roots r₀ hr₀_R hr₀_V
    have hT_arb : T.arbEdges = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨r, hr, her⟩ := T.mem_arbEdges_iff.mp he
      rw [(MultiRootedPartialArborescence.singleton_comp_eq M.graph M.roots r₀ hr₀_R hr₀_V r hr).2]
        at her
      exact Finset.notMem_empty _ her
    have hallA : ((buildSubInsts W [r₀] r₀).all fun sub =>
        decide (sub.terminals.length + sub.terminals.length ≤ W.terminals.length)) = true := by
      rw [List.all_eq_true]
      intro sub hsub
      rw [decide_eq_true_eq]
      obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hsub
      have hwc1 := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) [r₀] hwf.1
        (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hwf.2.1 x hx)
      obtain ⟨-, hC_nonempty, hC_in⟩ := hwc1.1 C (List.mem_filter.mp hC_ne).1
      obtain ⟨u, huC⟩ := List.exists_mem_of_ne_nil C hC_nonempty
      have huV : u ∈ vertexFinset M.graph :=
        (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC_in
          (List.mem_toFinset.mpr huC))).1
      have hCu0_in : weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u ∈
          weakComponentsAfterRemoval M.graph ([] : List ℕ).toFinset :=
        mem_weakComponentsAfterRemoval.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huV, by simp⟩, rfl⟩
      have hCu0_mem : weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u ∈
          comps0.map List.toFinset := by
        rw [← List.mem_toFinset, hwc0.2.2]; exact hCu0_in
      obtain ⟨C₀, hC₀_comps, hC₀_eq⟩ := List.mem_map.mp hCu0_mem
      have hnot_heavy := List.find?_eq_none.mp hhv C₀ hC₀_comps
      simp only [heavyPred, decide_eq_true_eq, not_lt] at hnot_heavy
      have hC_sub_C₀ : ∀ x ∈ C, x ∈ C₀ := by
        intro x hx
        have hx_in : x ∈ C.toFinset := List.mem_toFinset.mpr hx
        obtain ⟨u', -, hC_eq_u'⟩ := mem_weakComponentsAfterRemoval.mp hC_in
        rw [← hC_eq_u', mem_weakCompAfterRemoval] at hx_in
        have hu_in : u ∈ weakCompAfterRemoval M.graph ([r₀] : List ℕ).toFinset u' := by
          change weakCompAfterRemoval M.graph ([r₀] : List ℕ).toFinset u' = C.toFinset at hC_eq_u'
          rw [hC_eq_u']; exact List.mem_toFinset.mpr huC
        rw [mem_weakCompAfterRemoval] at hu_in
        have hdel_empty : graphDelEdges M.graph ([] : List ℕ).toFinset = Finset.univ := by
          ext e; simp [mem_graphDelEdges]
        have hux : WeaklyReachable M.graph (graphDelEdges M.graph ([] : List ℕ).toFinset) u x := by
          rw [hdel_empty]; exact (hu_in.2.symm.trans hx_in.2).mono (Finset.subset_univ _)
        have hx0 : x ∈ weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u :=
          mem_weakCompAfterRemoval.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx_in.1).1,
            by simp⟩, hux⟩
        rw [← hC₀_eq, List.mem_toFinset] at hx0; exact hx0
      have hlen_le : (W.terminals.filter fun t => memNat t C).length ≤
          (W.terminals.filter fun t => memNat t C₀).length := by
        have hsub : (W.terminals.filter fun t => memNat t C).toFinset ⊆
            (W.terminals.filter fun t => memNat t C₀).toFinset := by
          intro t ht
          simp only [List.mem_toFinset, List.mem_filter, memNat_eq_true_iff] at ht ⊢
          exact ⟨ht.1, hC_sub_C₀ t ht.2⟩
        rw [← List.toFinset_card_of_nodup (hwf.2.2.2.2.2.2.1.filter _),
          ← List.toFinset_card_of_nodup (hwf.2.2.2.2.2.2.1.filter _)]
        exact Finset.card_le_card hsub
      change (W.terminals.filter fun t => memNat t C).length +
          (W.terminals.filter fun t => memNat t C).length ≤ W.terminals.length
      omega
    have hsepA : IsHalfWeightSeparator M.graph
        (fun v => if v ∈ M.terminals then (1 : ℝ) else 0) T.verts := by
      have hall' : ∀ sub ∈ buildSubInsts W [r₀] r₀,
          2 * sub.terminals.length ≤ W.terminals.length := by
        intro sub hsub
        have := decide_eq_true_eq.mp (List.all_eq_true.mp hallA sub hsub)
        omega
      have hs := isHalfWeightSeparator_of_buildSubInsts_all W hwf [r₀] r₀ hall'
      simpa [hT_verts] using hs
    have hmaskA : MaskRepresents W hwf costs.length (maskOfIds costs.length []) T.arbEdges := by
      rw [hT_arb]
      exact maskRepresents_maskOfIds (fun _ h => by cases h) (fun _ => by simp)
    refine ⟨[r₀], [], r₀, T, ?_, by simp [hT_verts], by simp [hT_verts], hmaskA, ?_, hsepA⟩
    · rw [hfind_eq, hhv]; simp [hallA]
    · rw [hT_arb, edgeSetCost_empty]; positivity
  | some K =>
    have hK_comps : K ∈ comps0 := List.mem_of_find?_eq_some hhv
    have hK_heavy := List.find?_some hhv
    simp only [heavyPred, decide_eq_true_eq] at hK_heavy
    obtain ⟨hK_nd, hK_ne, hK_in⟩ := hwc0.1 K hK_comps
    have hK_sub : ∀ v ∈ K, v ∈ W.verts := fun v hv =>
      mem_vertexFinset.mp (Finset.mem_sdiff.mp
        (subset_of_mem_weakComponentsAfterRemoval hK_in (List.mem_toFinset.mpr hv))).1
    have hK_closed : ∀ {a b : ℕ}, a ∈ K.toFinset → WeaklyReachable M.graph Finset.univ a b →
        b ∈ M.graph.vertices → b ∈ K.toFinset := by
      intro a b ha hab hbV
      obtain ⟨u, -, hKu⟩ := mem_weakComponentsAfterRemoval.mp hK_in
      change weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u = K.toFinset at hKu
      rw [← hKu, mem_weakCompAfterRemoval] at ha ⊢
      have hdel : graphDelEdges M.graph ([] : List ℕ).toFinset = Finset.univ := by
        ext e; simp [mem_graphDelEdges]
      rw [hdel] at ha ⊢
      exact ⟨Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr hbV, by simp⟩, ha.2.trans hab⟩
    obtain ⟨A, hA_verts, hA_par, hA_disj, hA_tr⟩ :=
      multiBFS_arborescence_family W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1
    have hA_cov : ∀ v ∈ W.verts, ∃ r, ∃ hr : r ∈ M.roots, v ∈ (A r hr).verts := by
      intro v hv
      have hreach : ∃ r ∈ M.roots, Reachable M.graph Finset.univ r v := by
        rw [← distFromSet_ne_top_iff (c := M.cost)]
        exact ne_top_of_le_ne_top WithTop.coe_ne_top (hdist v hv)
      obtain ⟨hr, -⟩ :=
        traceBfs_of_reachable W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1 v hv hreach
      have hhi : W.verts.idxOf v < W.verts.length := List.idxOf_lt_length_iff.mpr hv
      have hvi : W.verts[W.verts.idxOf v]'hhi = v := List.getElem_idxOf hhi
      have hspec := multiBFS_spec W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1
        (W.verts.idxOf v) hhi
      have hsome :
          ((multiBFS W.verts W.edges W.roots).getD (W.verts.idxOf v) none).isSome = true := by
        rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hhi)]
        cases hval : (multiBFS W.verts W.edges W.roots)[W.verts.idxOf v]'(by
            rw [length_multiBFS]; exact hhi) with
        | none => exact ((hspec.1.mp hval) (by rw [hvi]; exact hreach)).elim
        | some _ => rfl
      exact ⟨(traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots) v).2, hr,
        (hA_verts _ hr v).mpr ⟨hv, hsome, rfl⟩⟩
    have hr₁_ex : ∃ r ∈ W.roots, (memNat r K && memNat r W.verts) = true := by
      obtain ⟨u₀, hu₀K⟩ := List.exists_mem_of_ne_nil K hK_ne
      obtain ⟨r, hrM, hu₀A⟩ := hA_cov u₀ (hK_sub u₀ hu₀K)
      have hrV : r ∈ W.verts := M.roots_sub r hrM
      have hrK : r ∈ K := List.mem_toFinset.mp (hK_closed (List.mem_toFinset.mpr hu₀K)
        (((A r hrM).weaklyReachable hu₀A).mono (Finset.subset_univ _)).symm hrV)
      exact ⟨r, List.mem_toFinset.mp hrM, by
        simp [(memNat_eq_true_iff _ _).mpr hrK, (memNat_eq_true_iff _ _).mpr hrV]⟩
    cases hr₁_find : W.roots.find? (fun r => memNat r K && memNat r W.verts) with
    | none =>
      obtain ⟨r, hrW, hrP⟩ := hr₁_ex
      exact absurd hrP (by simpa using List.find?_eq_none.mp hr₁_find r hrW)
    | some r₁ =>
      have hr₁W : r₁ ∈ W.roots := List.mem_of_find?_eq_some hr₁_find
      have hr₁R : r₁ ∈ M.roots := List.mem_toFinset.mpr hr₁W
      have hr₁_prop := List.find?_some hr₁_find
      simp only [Bool.and_eq_true, memNat_eq_true_iff] at hr₁_prop
      have hr₁K : r₁ ∈ K := hr₁_prop.1
      let tbl := multiBFS W.verts W.edges W.roots
      let indPos := (List.range W.edges.length).filter fun idx =>
        let e := W.edges.getD idx ((0, 0), (0, 0))
        memNat e.1.1 K && memNat e.1.2 K
      let indRaw := indPos.map fun idx => (W.edges.getD idx ((0, 0), (0, 0))).1
      let initPos := (List.range indPos.length).filter fun j =>
        let idx := indPos.getD j 0
        let e := W.edges.getD idx ((0, 0), (0, 0))
        (tbl.getD (W.verts.idxOf e.1.2) none).elim false fun entry => entry.2.2 == idx
      let GK_ind : Graph := inducedGraph M.graph K.toFinset
      have hindRaw_eq : indRaw = GK_ind.edges := indRaw_eq_induced_edges W.edges K
      have hindPos_lt : ∀ idx ∈ indPos, idx < W.edges.length := fun idx h =>
        List.mem_range.mp (List.mem_filter.mp h).1
      have hindPos_nd : indPos.Nodup := List.nodup_range.filter _
      have hlen_ind : GK_ind.edges.length = indPos.length := by
        rw [← hindRaw_eq]; simp [indRaw]
      have heMap_mem : ∀ j : Fin GK_ind.edges.length,
          let idx := indPos[j.val]'(hlen_ind ▸ j.isLt)
          let e : Fin M.graph.edges.length := ⟨idx, by
            rw [WorkInst.toMRDSTInstance_edges_length]; exact hindPos_lt idx (List.getElem_mem _)⟩
          (M.graph.edges[e]).1 ∈ K.toFinset ∧ (M.graph.edges[e]).2 ∈ K.toFinset := by
        intro j
        have hlt_p : j.val < indPos.length := hlen_ind ▸ j.isLt
        have hmem := (List.mem_filter.mp (List.getElem_mem hlt_p)).2
        have hlt := hindPos_lt _ (List.getElem_mem hlt_p)
        rw [List.getD_eq_getElem _ _ hlt] at hmem
        simp only [Bool.and_eq_true, memNat_eq_true_iff] at hmem
        let e : Fin M.graph.edges.length := ⟨indPos[j.val]'hlt_p, by
          rw [WorkInst.toMRDSTInstance_edges_length]; exact hlt⟩
        have hge : M.graph.edges[e] = (W.edges[indPos[j.val]'hlt_p]'hlt).1 := List.getElem_map _
        exact ⟨List.mem_toFinset.mpr (by rw [hge]; exact hmem.1),
          List.mem_toFinset.mpr (by rw [hge]; exact hmem.2)⟩
      let toSub : Fin GK_ind.edges.length →
          {e : Fin M.graph.edges.length // (M.graph.edges[e]).1 ∈ K.toFinset ∧
            (M.graph.edges[e]).2 ∈ K.toFinset} := fun j =>
        ⟨⟨indPos[j.val]'(hlen_ind ▸ j.isLt), by
            rw [WorkInst.toMRDSTInstance_edges_length]; exact hindPos_lt _ (List.getElem_mem _)⟩,
          heMap_mem j⟩
      have htoSub_inj : Function.Injective toSub := fun j₁ j₂ h => by
        have hval : indPos[j₁.val]'(hlen_ind ▸ j₁.isLt) = indPos[j₂.val]'(hlen_ind ▸ j₂.isLt) :=
          congrArg (fun x => x.1.val) h
        exact Fin.ext ((hindPos_nd.getElem_inj_iff).mp hval)
      have htoSub_surj : Function.Surjective toSub := by
        rintro ⟨e, h1, h2⟩
        have he_lt : e.val < W.edges.length := by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
        have hmem_ind : e.val ∈ indPos := by
          refine List.mem_filter.mpr ⟨List.mem_range.mpr he_lt, ?_⟩
          rw [List.getD_eq_getElem _ _ he_lt]
          have hge : M.graph.edges[e] = (W.edges[e.val]'he_lt).1 := List.getElem_map _
          have h1' : (W.edges[e.val]'he_lt).1.1 ∈ K := by
            rw [← hge]; exact List.mem_toFinset.mp h1
          have h2' : (W.edges[e.val]'he_lt).1.2 ∈ K := by
            rw [← hge]; exact List.mem_toFinset.mp h2
          simp [(memNat_eq_true_iff _ _).mpr h1', (memNat_eq_true_iff _ _).mpr h2']
        obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hmem_ind
        exact ⟨⟨k, hlen_ind.symm ▸ hk⟩, Subtype.ext (Fin.ext hk_eq)⟩
      let eMap : Fin GK_ind.edges.length ≃
          {e : Fin M.graph.edges.length // (M.graph.edges[e]).1 ∈ K.toFinset ∧
            (M.graph.edges[e]).2 ∈ K.toFinset} := Equiv.ofBijective toSub ⟨htoSub_inj, htoSub_surj⟩
      have heMap : ∀ j, GK_ind.edges[j] = M.graph.edges[(eMap j).1] := by
        intro j
        have hlt_ind : j.val < indRaw.length := by simp [hindRaw_eq]
        have h1 : GK_ind.edges[j] = indRaw[j.val]'hlt_ind := by
          have := congrArg (fun l => l.getD j.val (0, 0)) hindRaw_eq
          rw [List.getD_eq_getElem _ _ hlt_ind, List.getD_eq_getElem _ _ j.isLt] at this
          exact this.symm
        rw [h1]
        have hlt_pos : j.val < indPos.length := hlen_ind ▸ j.isLt
        have hlt_W := hindPos_lt _ (List.getElem_mem hlt_pos)
        simp only [indRaw, List.getElem_map, List.getD_eq_getElem _ _ hlt_W]
        change (W.edges[indPos[j.val]'hlt_pos]'hlt_W).1 =
          (W.edges.map Prod.fst)[indPos[j.val]'hlt_pos]'(by
            simp only [List.length_map]; exact hlt_W)
        rw [List.getElem_map]
      let rootsK : Finset ℕ := M.roots.filter (· ∈ K.toFinset)
      have hA_in_K : ∀ r (hr : r ∈ rootsK), (A r (Finset.mem_filter.mp hr).1).verts ⊆ K.toFinset :=
        fun r hr v hv => hK_closed (Finset.mem_filter.mp hr).2
          (((A r (Finset.mem_filter.mp hr).1).weaklyReachable hv).mono (Finset.subset_univ _))
          ((A r (Finset.mem_filter.mp hr).1).verts_sub v hv)
      let AK : ∀ r ∈ rootsK, PartialArborescence GK_ind r := fun r hr =>
        liftArbToInduced (A r (Finset.mem_filter.mp hr).1) (hA_in_K r hr) eMap heMap
      let GK_K : Graph := ⟨K, GK_ind.edges⟩
      have hVK_K : ValidGraph GK_K := by
        rw [validGraph_iff]
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        have h := (validGraph_inducedGraph M.graph K.toFinset).endpoints_mem ⟨j, hj⟩
        exact ⟨List.mem_toFinset.mp (Finset.mem_toList.mp h.1),
          List.mem_toFinset.mp (Finset.mem_toList.mp h.2)⟩
      let AK_K : ∀ r ∈ rootsK, PartialArborescence GK_K r := fun r hr =>
        { verts := (AK r hr).verts
          edges := (AK r hr).edges
          verts_sub := fun v hv =>
            List.mem_toFinset.mp (Finset.mem_toList.mp ((AK r hr).verts_sub v hv))
          root_mem := (AK r hr).root_mem
          edges_in := (AK r hr).edges_in
          root_indeg_zero := (AK r hr).root_indeg_zero
          indeg_one := (AK r hr).indeg_one
          reachable := fun v hv =>
            reachable_same_edges (V₁ := GK_ind.vertices) (V₂ := K) ((AK r hr).reachable v hv) }
      have hinit_nd : initPos.Nodup := List.nodup_range.filter _
      have hinit_lt : ∀ j ∈ initPos, j < GK_ind.edges.length := fun j hj =>
        hlen_ind.symm ▸ List.mem_range.mp (List.mem_filter.mp hj).1
      have hinit_iff : ∀ j : Fin GK_ind.edges.length,
          j.val ∈ initPos ↔ j ∈ rootsK.attach.biUnion fun x => (AK_K x.1 x.2).edges := by
        intro j
        have hlt_pos : j.val < indPos.length := hlen_ind ▸ j.isLt
        have hidx_eq : indPos.getD j.val 0 = (eMap j).1.val := by
          rw [List.getD_eq_getElem _ _ hlt_pos]; rfl
        have hlt_W : (eMap j).1.val < W.edges.length := by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact (eMap j).1.isLt
        have hpar_iff : j.val ∈ initPos ↔
            ((tbl.getD (W.verts.idxOf (M.graph.edges[(eMap j).1]).2) none).elim false
              fun entry => decide (entry.2.2 = (eMap j).1.val)) = true := by
          simp only [initPos, List.mem_filter, List.mem_range, hlt_pos, true_and, hidx_eq,
            List.getD_eq_getElem _ _ hlt_W]
          have htgt : (W.edges[(eMap j).1.val]'hlt_W).1.2 = (M.graph.edges[(eMap j).1]).2 := by
            rw [Fin.getElem_fin, WorkInst.toMRDSTInstance_edges_getElem]
          rw [htgt]
          cases tbl.getD (W.verts.idxOf (M.graph.edges[(eMap j).1]).2) none <;> simp
        rw [hpar_iff]
        constructor
        · intro hpar
          set e := (eMap j).1
          have hv2K : (M.graph.edges[e]).2 ∈ K.toFinset := (eMap j).2.2
          have hv2V : (M.graph.edges[e]).2 ∈ W.verts := hK_sub _ (List.mem_toFinset.mp hv2K)
          obtain ⟨r, hrM, hv2A⟩ := hA_cov _ hv2V
          have hrK : r ∈ K.toFinset := hK_closed hv2K
            (((A r hrM).weaklyReachable hv2A).mono (Finset.subset_univ _)).symm (M.roots_sub r hrM)
          have hr_rootsK : r ∈ rootsK := Finset.mem_filter.mpr ⟨hrM, hrK⟩
          have hv2_ne_r : (M.graph.edges[e]).2 ≠ r := by
            intro heq
            have hi : W.verts.idxOf r < W.verts.length :=
              List.idxOf_lt_length_iff.mpr (M.roots_sub r hrM)
            have hri : W.verts[W.verts.idxOf r]'hi = r := List.getElem_idxOf hi
            rw [heq, List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)] at hpar
            cases hval : tbl[W.verts.idxOf r]'(by rw [length_multiBFS]; exact hi) with
            | none => rw [hval] at hpar; simp at hpar
            | some en =>
              rcases en with ⟨d, h, p⟩
              rw [hval] at hpar
              simp only [Option.elim_some, decide_eq_true_eq] at hpar
              have hreq := ((multiBFS_spec W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1 _ hi).2
                d h p hval).2.2.1 (by rwa [hri])
              omega
          obtain ⟨e₀, ⟨he₀A, he₀_tgt⟩, -⟩ := (A r hrM).indeg_one _ hv2A hv2_ne_r
          have he₀_par := (Finset.mem_filter.mp (hA_par r hrM he₀A)).2
          dsimp only at he₀_par
          rw [he₀_tgt] at he₀_par
          have hee₀ : e = e₀ := by
            cases hval : tbl.getD (W.verts.idxOf (M.graph.edges[e]).2) none with
            | none => rw [hval] at hpar; simp at hpar
            | some en =>
              rw [hval] at hpar he₀_par
              simp only [Option.elim_some, decide_eq_true_eq] at hpar he₀_par
              exact Fin.ext (hpar.symm.trans he₀_par)
          have heA : e ∈ (A r hrM).edges := hee₀ ▸ he₀A
          refine Finset.mem_biUnion.mpr ⟨⟨r, hr_rootsK⟩, Finset.mem_attach _ _, ?_⟩
          change j ∈ (liftArbToInduced (A r hrM) (hA_in_K r hr_rootsK) eMap heMap).edges
          refine Finset.mem_image.mpr ⟨⟨e, heA⟩, Finset.mem_attach _ _, ?_⟩
          exact eMap.symm_apply_apply j
        · intro hj
          obtain ⟨⟨r, hr⟩, -, hjr⟩ := Finset.mem_biUnion.mp hj
          change j ∈ (liftArbToInduced (A r (Finset.mem_filter.mp hr).1)
            (hA_in_K r hr) eMap heMap).edges at hjr
          obtain ⟨⟨e, heA⟩, -, hj_eq⟩ := Finset.mem_image.mp hjr
          have he_val : ((eMap j).1 : ℕ) = (e : ℕ) :=
            congrArg (fun x => (x.1 : ℕ))
              ((congrArg eMap hj_eq.symm).trans (eMap.apply_symm_apply _))
          have hpar_e := (Finset.mem_filter.mp (hA_par r (Finset.mem_filter.mp hr).1 heA)).2
          have h_edge : M.graph.edges[(eMap j).1] = (W.edges.map Prod.fst)[e.1]'(e.2) := by
            change (W.edges.map Prod.fst)[((eMap j).1 : ℕ)]'((eMap j).1.2) = _
            simp only [he_val]
          rw [h_edge, he_val]
          exact hpar_e
      have hGK_conn : ∀ v ∈ K, WeaklyReachable GK_K Finset.univ r₁ v := by
        intro v hv
        obtain ⟨u, -, hKu⟩ := mem_weakComponentsAfterRemoval.mp hK_in
        change weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u = K.toFinset at hKu
        have hr₁_in : r₁ ∈ weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u := by
          rw [hKu]; exact List.mem_toFinset.mpr hr₁K
        have hv_in : v ∈ weakCompAfterRemoval M.graph ([] : List ℕ).toFinset u := by
          rw [hKu]; exact List.mem_toFinset.mpr hv
        rw [mem_weakCompAfterRemoval] at hr₁_in hv_in
        have hr₁v : WeaklyReachable M.graph Finset.univ r₁ v :=
          (hr₁_in.2.symm.trans hv_in.2).mono (Finset.subset_univ _)
        exact weaklyReachable_same_edges (V₁ := GK_ind.vertices) (V₂ := K)
          (weaklyReachable_induced_of_closed M.valid hK_closed eMap heMap
            (fun _ _ _ _ => Finset.mem_univ _) (List.mem_toFinset.mpr hr₁K) hr₁v)
      have hr₁_rootsK : r₁ ∈ rootsK := Finset.mem_filter.mpr ⟨hr₁R, List.mem_toFinset.mpr hr₁K⟩
      have hkr := kruskalExtend_spanningTree K GK_ind.edges initPos hK_nd hVK_K rootsK
        (fun r hr => List.mem_toFinset.mp (Finset.mem_filter.mp hr).2) AK_K
        (fun a ha b hb hne =>
          hA_disj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
        (fun v hv => by
          obtain ⟨r, hrI, hvA⟩ := hA_cov v (hK_sub v hv)
          have hrK : r ∈ K.toFinset := hK_closed (List.mem_toFinset.mpr hv)
            (((A r hrI).weaklyReachable hvA).mono (Finset.subset_univ _)).symm (M.roots_sub r hrI)
          exact ⟨r, Finset.mem_filter.mpr ⟨hrI, hrK⟩, hvA⟩)
        r₁ hr₁_rootsK hGK_conn hinit_nd hinit_lt hinit_iff
      obtain ⟨T'_K, -, htree_lt, htree_iff, hAKsubT'_K⟩ := hkr
      let T' : SpanningTree GK_ind r₁ :=
        { edges := T'_K.edges
          root_mem := Finset.mem_toList.mpr (List.mem_toFinset.mpr hr₁K)
          connected := fun v hv =>
            weaklyReachable_same_edges (V₁ := K) (V₂ := GK_ind.vertices)
              (T'_K.connected v (List.mem_toFinset.mp (Finset.mem_toList.mp hv)))
          acyclic := T'_K.acyclic }
      let treePos := kruskalExtend K indRaw initPos
      let edgesT := treeBfsEdges indRaw treePos
      let treeTbl := multiBFS K edgesT [r₁]
      have htree_tr :
          ∀ v ∈ K, (traceBfs K edgesT treeTbl v).1.1.toFinset = treePathVerts T' r₁ v := by
        intro v hv
        have htrK := traceBfs_treeBfsEdges_eq_treePathVerts K GK_ind.edges
          (kruskalExtend K GK_ind.edges initPos) r₁ hK_nd hVK_K T'_K htree_lt htree_iff v hv
        have htp_eq : treePathVerts T'_K r₁ v = treePathVerts T' r₁ v :=
          treePathVerts_same_edges T'_K T' rfl hv (Finset.mem_toList.mpr (List.mem_toFinset.mpr hv))
        rw [← htp_eq]
        simpa only [edgesT, treeTbl, treePos, hindRaw_eq] using htrK
      have hAKsubT' : ∀ r (hr : r ∈ rootsK), (AK r hr).edges ⊆ T'.edges := fun r hr e he =>
        hAKsubT'_K (Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, he⟩)
      obtain ⟨Tverts, Tids, T, hfind_tree, hr₁T, hTv_eq, hmask, hcost, hsep⟩ :=
        findMultiSepFromTree_spec W hwf costs hids hP hdist K hK_sub hK_heavy hK_closed r₁ hr₁R hr₁K
          A hA_verts hA_disj hA_cov hA_tr eMap heMap T' hAKsubT' edgesT treeTbl htree_tr
      refine ⟨Tverts, Tids, r₁, T, ?_, hr₁T, hTv_eq, hmask, hcost, hsep⟩
      rw [hfind_eq, hhv, Option.elim_some, findMultiSepOnComp_eq_fromTree W K r₁ hr₁_find]
      exact hfind_tree

end Papers.arxiv_2302_04747
