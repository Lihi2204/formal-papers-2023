module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.Defs
public import PaperLib.Combinatorics.SimpleGraph.AvoidingEulerian
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Avoidance-Index Bounds (`lem:avbounds`) and Walk Splicing (arXiv:2304.11021)

This module formalizes Lemma `lem:avbounds` (`Eulerian.tex:597-607`) and provides the reusable
index-based walk-splicing API used across Section 5 (`cor:multipartite` and `thm:gendoub`) of
G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits*
(`arXiv:2304.11021`):

1. **General avoidance-index upper bounds (`lem:avbounds`)**:
   - `(i)` `G.avoidanceIndex ≤ G.minDegree`;
   - `(ii)` `∀ v : V, G.avoidanceIndex ≤ (G.induce (G.neighborSet v)).indepNum`;
   - `(iii)` if `G.maxDegree = Fintype.card V - 1` then `G.avoidanceIndex = 1`, else for all `v`,
     `(G.avoidanceIndex : ℚ) ≤ ((nonNeighborDegreeSum G v : ℚ) - 2) / (G.degree v : ℚ) + 1`, and
     in particular `G.maxDegree ≤ Fintype.card V - 2 → G.avoidanceIndex ≤ n - G.maxDegree - 1`.
2. **Index-based walk splicing**:
   - `walkPrefix`, `walkSuffix`, and `spliceWalk` splice a closed subwalk `B` into a closed
     walk `w` at step `t`, preserving trail/Eulerian edge multisets (`spliceWalk_edges_perm`) and
     pairwise avoidance (`spliceWalk_areAvoidingWalks`).

## Main declarations

- `Papers.arxiv_2304_11021.nonNeighborFinset`,
  `Papers.arxiv_2304_11021.nonNeighborDegreeSum`
- `Papers.arxiv_2304_11021.count_getVert_eq_degree_of_isEulerian`
- `Papers.arxiv_2304_11021.avoidanceIndex_le_minDegree`,
  `Papers.arxiv_2304_11021.vertexAvoidanceIndex_le_indepNum_neighborSet`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_indepNum_neighborSet`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_iInf_indepNum_neighborSet`,
  `Papers.arxiv_2304_11021.avoidanceIndex_eq_one_of_maxDegree_eq_card_sub_one`,
  `vertexAvoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum`,
  `Papers.arxiv_2304_11021.avoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_nonNeighborDegreeSum_div`,
  `Papers.arxiv_2304_11021.avoidanceIndex_le_card_sub_maxDegree_sub_one`,
  `Papers.arxiv_2304_11021.lemma_avbounds`
- `Papers.arxiv_2304_11021.walkPrefix`, `Papers.arxiv_2304_11021.walkSuffix`,
  `Papers.arxiv_2304_11021.spliceWalk`, `Papers.arxiv_2304_11021.spliceWalk_areAvoidingWalks`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 5 `sec:index`):
- `lem:avbounds` (`Eulerian.tex:597-607`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### General Bounds on the Avoidance Index (`lem:avbounds`) -/

section AvoidanceBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of vertices `w ≠ v` that are not adjacent to `v` in `G`. -/
@[expose] def nonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.erase v \ G.neighborFinset v

theorem nonNeighborFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    nonNeighborFinset G v = Finset.univ.erase v \ G.neighborFinset v :=
  rfl

@[simp, grind =]
theorem mem_nonNeighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ nonNeighborFinset G v ↔ w ≠ v ∧ ¬ G.Adj v w := by
  simp [nonNeighborFinset_def]

/-- The sum `S(v)` of the degrees of all non-neighbours of `v` other than `v` itself. -/
@[expose] def nonNeighborDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ w ∈ nonNeighborFinset G v, G.degree w

theorem nonNeighborDegreeSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    nonNeighborDegreeSum G v = ∑ w ∈ nonNeighborFinset G v, G.degree w :=
  rfl

theorem card_nonNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (nonNeighborFinset G v).card = Fintype.card V - 1 - G.degree v := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦ by
    rw [mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
  rw [nonNeighborFinset_def, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem
    (Finset.mem_univ v), Finset.card_univ, card_neighborFinset_eq_degree]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma not_isIsolated_of_isEulerian_nonempty (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (v : V) : ¬ G.IsIsolated v := by
  intro hiso
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    obtain ⟨q⟩ := hG.connected.preconnected v a
    cases q with
    | nil => exact hiso b hab
    | cons hadj _ => exact hiso _ hadj

omit [DecidableEq V] in
private lemma two_le_degree_of_isEulerian_nonempty (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (v : V) : 2 ≤ G.degree v := by
  have hpos : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).mpr
      (exists_adj_iff_not_isIsolated.mpr (not_isIsolated_of_isEulerian_nonempty hG hne v))
  obtain ⟨k, hk⟩ := hG.even_degree v
  omega

omit [Fintype V] [DecidableRel G.Adj] in
private lemma card_filter_succ_eq_self {u : V} (p : G.Walk u u) (w : V) :
    (Finset.univ.filter (fun t : Fin p.length ↦ p.getVert (t.1 + 1) = w)).card =
      (Finset.univ.filter (fun t : Fin p.length ↦ p.getVert t.1 = w)).card := by
  by_cases hlen : p.length = 0
  · refine Finset.card_bij (fun t _ ↦ t) ?_ ?_ ?_ <;> intro t <;> have := t.2 <;> omega
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hlen
    let n : ℕ := p.length - 1
    have hn : p.length = n + 1 := by omega
    have hstep : ∀ t : Fin p.length,
        p.getVert (if t.1 = n then 0 else t.1 + 1) = p.getVert (t.1 + 1) := fun t ↦ by
      split_ifs with hlast
      · have hlen' : t.1 + 1 = p.length := by omega
        rw [hlen', Walk.getVert_zero, Walk.getVert_length]
      · rfl
    refine Finset.card_bij
        (fun t _ ↦ (⟨if t.1 = n then 0 else t.1 + 1, by split_ifs <;> omega⟩ : Fin p.length))
        ?_ ?_ ?_
    · intro t ht
      have ht' : p.getVert (t.1 + 1) = w := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rwa [hstep t]
    · intro t₁ _ t₂ _ h
      have hv : (if t₁.1 = n then 0 else t₁.1 + 1) = if t₂.1 = n then 0 else t₂.1 + 1 :=
        congrArg Fin.val h
      have ht₁ : t₁.1 < n + 1 := by omega
      have ht₂ : t₂.1 < n + 1 := by omega
      apply Fin.ext
      split_ifs at hv <;> omega
    · intro t ht
      have ht' : p.getVert t.1 = w := (Finset.mem_filter.mp ht).2
      let t₀ : Fin p.length := ⟨if t.1 = 0 then n else t.1 - 1, by split_ifs <;> omega⟩
      have hsucc : (if t₀.1 = n then 0 else t₀.1 + 1) = t.1 := by
        dsimp [t₀]
        have ht_lt : t.1 < n + 1 := by omega
        split_ifs <;> omega
      refine ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hsucc⟩
      have hstep0 := hstep t₀
      rw [hsucc] at hstep0
      rw [← hstep0]
      exact ht'

/-- Every closed Eulerian circuit `p : G.Walk u u` visits each vertex `w` at exactly
`G.degree w / 2` indices `t : Fin p.length` (counting `t = 0` for `u`). -/
theorem count_getVert_eq_degree_of_isEulerian {u : V} {p : G.Walk u u} (hp : p.IsEulerian)
    (w : V) :
    2 * (Finset.univ.filter (fun t : Fin p.length ↦ p.getVert t.1 = w)).card = G.degree w := by
  classical
  have he_len : p.edges.length = p.length := p.length_edges
  let S₁ : Finset (Fin p.length) := Finset.univ.filter (fun t ↦ p.getVert t.1 = w)
  let S₂ : Finset (Fin p.length) := Finset.univ.filter (fun t ↦ p.getVert (t.1 + 1) = w)
  let SE : Finset (Fin p.length) :=
    Finset.univ.filter (fun t ↦ w ∈ p.edges[t.1]'(by rw [he_len]; exact t.2))
  have hinj_e : Function.Injective
      (fun t : Fin p.length ↦ p.edges[t.1]'(by rw [he_len]; exact t.2)) := by
    intro t₁ t₂ hij
    have hnd := List.nodup_iff_injective_getElem.mp hp.isTrail.edges_nodup
    have h := hnd (a₁ := ⟨t₁.1, by rw [he_len]; exact t₁.2⟩)
      (a₂ := ⟨t₂.1, by rw [he_len]; exact t₂.2⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hdeg_se : G.degree w = SE.card := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
    symm
    refine Finset.card_bij (fun t _ ↦ p.edges[t.1]'(by rw [he_len]; exact t.2)) ?_ ?_ ?_
    · intro t ht
      have hmem : p.edges[t.1]'(by rw [he_len]; exact t.2) ∈ p.edges := List.getElem_mem _
      have hw : w ∈ p.edges[t.1]'(by rw [he_len]; exact t.2) := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hmem), hw⟩
    · intro t₁ _ t₂ _ hij
      exact hinj_e hij
    · intro e he
      obtain ⟨heE, hw⟩ := Finset.mem_filter.mp he
      have he_mem : e ∈ p.edges := hp.mem_edges_iff.mpr (mem_edgeFinset.mp heE)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_mem
      exact ⟨⟨i, by rw [← he_len]; exact hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hmem_se : ∀ t : Fin p.length, t ∈ SE ↔ t ∈ S₁ ∨ t ∈ S₂ := fun t ↦ by
    simp only [SE, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Walk.getElem_edges (by rw [he_len]; exact t.2), Sym2.mem_iff]
    tauto
  have hunion : SE = S₁ ∪ S₂ := by ext t; simp [hmem_se t]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 : p.getVert t.1 = w := (Finset.mem_filter.mp ht1).2
    have h2 : p.getVert (t.1 + 1) = w := (Finset.mem_filter.mp ht2).2
    have hadj : G.Adj (p.getVert t.1) (p.getVert (t.1 + 1)) := p.adj_getVert_succ t.2
    rw [h1, h2] at hadj
    exact G.loopless.irrefl w hadj
  have hcard_s2 : S₂.card = S₁.card := card_filter_succ_eq_self p w
  rw [hdeg_se, hunion, Finset.card_union_of_disjoint hdisj, hcard_s2, two_mul]

private lemma two_mul_card_interior_getVert_of_ne {u : V} {p : G.Walk u u} (hp : p.IsEulerian)
    {w : V} (hwu : w ≠ u) :
    2 * ((Finset.Ico 1 p.length).filter (fun t ↦ p.getVert t = w)).card = G.degree w := by
  have hcnt := count_getVert_eq_degree_of_isEulerian hp w
  rw [← hcnt]
  congr 1
  symm
  refine Finset.card_bij (fun t _ ↦ t.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro t ht
    have htw : p.getVert t.1 = w := (Finset.mem_filter.mp ht).2
    have ht0 : t.1 ≠ 0 := fun h0 ↦ hwu (by rw [← htw, h0, Walk.getVert_zero])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, t.2⟩, htw⟩
  · intro t ht
    obtain ⟨htI, htw⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨t, (Finset.mem_Ico.mp htI).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw⟩, rfl⟩

private lemma two_mul_card_interior_getVert_self {u : V} {p : G.Walk u u} (hp : p.IsEulerian)
    (hlen : 0 < p.length) :
    2 * ((Finset.Ico 1 p.length).filter (fun t ↦ p.getVert t = u)).card + 2 = G.degree u := by
  have hcnt := count_getVert_eq_degree_of_isEulerian hp u
  rw [← hcnt]
  have hcard : (Finset.univ.filter (fun t : Fin p.length ↦ p.getVert t.1 = u)).card =
      ((Finset.Ico 1 p.length).filter (fun t ↦ p.getVert t = u)).card + 1 := by
    have hinj : (Finset.univ.filter (fun t : Fin p.length ↦ p.getVert t.1 = u)).card =
        (insert 0 ((Finset.Ico 1 p.length).filter (fun t ↦ p.getVert t = u))).card := by
      refine Finset.card_bij (fun t _ ↦ t.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro t ht
        have htu : p.getVert t.1 = u := (Finset.mem_filter.mp ht).2
        rcases eq_or_ne t.1 0 with h0 | h0
        · rw [h0]
          exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, t.2⟩, htu⟩)
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨⟨0, hlen⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.getVert_zero _⟩, rfl⟩
        · obtain ⟨htI, htu⟩ := Finset.mem_filter.mp ht'
          exact ⟨⟨t, (Finset.mem_Ico.mp htI).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu⟩, rfl⟩
    rw [hinj, Finset.card_insert_of_notMem (by simp)]
  omega

/-- **Lemma `lem:avbounds` (i)**: `G.avoidanceIndex ≤ G.minDegree` for any Eulerian graph `G` with
at least one edge. -/
theorem avoidanceIndex_le_minDegree (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) :
    G.avoidanceIndex ≤ G.minDegree := by
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact (G.avoidanceIndex_le_vertexAvoidanceIndex v).trans (vertexAvoidanceIndex_le_degree hne v)

/-- Vertex-level strengthening of **Lemma `lem:avbounds` (ii)**:
`G.vertexAvoidanceIndex v ≤ (G.induce (G.neighborSet v)).indepNum`. -/
theorem vertexAvoidanceIndex_le_indepNum_neighborSet (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (v : V) :
    G.vertexAvoidanceIndex v ≤ (G.induce (G.neighborSet v)).indepNum := by
  set k := G.vertexAvoidanceIndex v
  obtain ⟨C, hC⟩ := exists_mutuallyAvoidingEulerian_vertexAvoidanceIndex hG hne v
  have hlen_gt : ∀ i : Fin k, 1 < (C i).length := fun i ↦ by
    have hcard : 1 ≤ (C i).length := by
      rw [(hC.1 i).length_eq_card_edgeFinset]
      exact Finset.card_pos.mpr hne
    by_contra hle
    have hlen1 : (C i).length = 1 := by omega
    have hadj := (C i).adj_getVert_succ (i := 0) (by omega)
    have hget1 : (C i).getVert 1 = v := by rw [← hlen1, Walk.getVert_length]
    rw [Walk.getVert_zero, hget1] at hadj
    exact G.loopless.irrefl v hadj
  let f : Fin k → G.neighborSet v := fun i ↦
    ⟨(C i).getVert 1, by
      have hpos : 0 < (C i).length := Nat.zero_lt_of_lt (hlen_gt i)
      simpa only [mem_neighborSet, Walk.getVert_zero] using (C i).adj_getVert_succ hpos⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    exact (hC.2 hne_ij).2 1 le_rfl (hlen_gt i) |>.1 (congrArg Subtype.val hij)
  let S : Finset (G.neighborSet v) := Finset.univ.map ⟨f, hinj⟩
  have hS_indep : (G.induce (G.neighborSet v)).IsIndepSet (S : Set (G.neighborSet v)) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe,
      Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
    exact (hC.2 hij).2 1 le_rfl (hlen_gt i) |>.2
  have hcardS : S.card = k := by simp [S]
  simpa only [hcardS] using hS_indep.card_le_indepNum

/-- **Lemma `lem:avbounds` (ii)**: for every vertex `v`, `G.avoidanceIndex` is at most the
independence number of the subgraph induced by the neighbours of `v`. -/
theorem avoidanceIndex_le_indepNum_neighborSet (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (v : V) :
    G.avoidanceIndex ≤ (G.induce (G.neighborSet v)).indepNum :=
  (G.avoidanceIndex_le_vertexAvoidanceIndex v).trans
    (vertexAvoidanceIndex_le_indepNum_neighborSet hG hne v)

/-- **Lemma `lem:avbounds` (ii)** (`⨅` formulation):
`G.avoidanceIndex ≤ ⨅ v : V, (G.induce (G.neighborSet v)).indepNum`. -/
theorem avoidanceIndex_le_iInf_indepNum_neighborSet (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) :
    G.avoidanceIndex ≤ ⨅ v : V, (G.induce (G.neighborSet v)).indepNum := by
  have : Nonempty V := hG.connected.nonempty
  rw [iInf]
  exact le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨v, rfl⟩
    exact avoidanceIndex_le_indepNum_neighborSet hG hne v)

/-- **Lemma `lem:avbounds` (iii), part 1**: if `G.maxDegree = Fintype.card V - 1`, then
`G.avoidanceIndex = 1`. -/
theorem avoidanceIndex_eq_one_of_maxDegree_eq_card_sub_one (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (hmax : G.maxDegree = Fintype.card V - 1) :
    G.avoidanceIndex = 1 := by
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hdegv : G.degree v = Fintype.card V - 1 := by rw [← hv, hmax]
  have h2_le : 2 ≤ G.degree v := two_le_degree_of_isEulerian_nonempty hG hne v
  have hcard3 : 3 ≤ Fintype.card V := by omega
  have hnbr : ∀ w : V, w ≠ v → G.Adj v w := by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset G v w).mp hw).ne.symm, Finset.mem_univ w⟩
    have hcard_eq : (G.neighborFinset v).card = (Finset.univ.erase v).card := by
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hdegv]
    have heq : G.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    intro w hwv
    have hmem : w ∈ G.neighborFinset v := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
    exact (mem_neighborFinset G v w).mp hmem
  have hex_u : ∃ u : V, u ≠ v := by
    by_contra! hsub
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ by
      rw [hsub a, hsub b]⟩
    omega
  obtain ⟨u, huv⟩ := hex_u
  have hu_le : G.vertexAvoidanceIndex u ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ G.vertexAvoidanceIndex u := by omega
    obtain ⟨C, hC⟩ := exists_mutuallyAvoidingEulerian_of_le hG hne h2
    have hv_supp : v ∈ (C 0).support :=
      (hC.1 0).mem_support_of_not_isIsolated (not_isIsolated_of_isEulerian_nonempty hG hne v)
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv_supp
    have hi1 : 1 ≤ i := by
      by_contra hi0
      have : i = 0 := by omega
      subst this
      rw [Walk.getVert_zero] at hi_eq
      exact huv hi_eq
    have hilt : i < (C 0).length := by
      by_contra hge
      have : i = (C 0).length := by omega
      subst this
      rw [Walk.getVert_length] at hi_eq
      exact huv hi_eq
    have hav := (hC.2 (by decide : (0 : Fin 2) ≠ 1)).2 i hi1 hilt
    rw [hi_eq] at hav
    exact hav.2 (hnbr ((C 1).getVert i) hav.1.symm)
  exact le_antisymm ((G.avoidanceIndex_le_vertexAvoidanceIndex u).trans hu_le)
    (one_le_avoidanceIndex hG hne)

/-- Key vertex-level counting bound for **Lemma `lem:avbounds` (iii)**: whenever `u ≠ v` and
`¬ G.Adj v u`, any mutually avoiding Eulerian family at `u` satisfies
`(G.vertexAvoidanceIndex u - 1) * G.degree v + 2 ≤ nonNeighborDegreeSum G v`. -/
theorem vertexAvoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum
    (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) {v u : V} (huv : u ≠ v)
    (hnadj : ¬ G.Adj v u) :
    (G.vertexAvoidanceIndex u - 1) * G.degree v + 2 ≤ nonNeighborDegreeSum G v := by
  set k := G.vertexAvoidanceIndex u
  obtain ⟨C, hC⟩ := exists_mutuallyAvoidingEulerian_vertexAvoidanceIndex hG hne u
  have hk1 : 1 ≤ k := one_le_vertexAvoidanceIndex hG hne u
  set m := G.edgeFinset.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hne
  have hlen : ∀ i : Fin k, (C i).length = m := fun i ↦ (hC.1 i).length_eq_card_edgeFinset
  let A : ℕ → Finset (Fin k) := fun t ↦ Finset.univ.filter (fun i ↦ (C i).getVert t = v)
  let B : ℕ → Finset (Fin k) := fun t ↦
    Finset.univ.filter (fun j ↦ (C j).getVert t ∈ nonNeighborFinset G v)
  have hAB : ∀ t ∈ Finset.Ico 1 m, (k - 1) * (A t).card ≤ (B t).card := by
    intro t ht
    obtain ⟨ht1, htm⟩ := Finset.mem_Ico.mp ht
    by_cases hA : (A t).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hA
      have hi₀_eq : (C i₀).getVert t = v := (Finset.mem_filter.mp hi₀).2
      have hA_sub : A t ⊆ {i₀} := fun i hi ↦ by
        rw [Finset.mem_singleton]
        by_contra hne_i
        have hlen_i : t < (C i).length := by rw [hlen]; exact htm
        have hav := (hC.2 hne_i).2 t ht1 hlen_i
        exact hav.1 ((Finset.mem_filter.mp hi).2.trans hi₀_eq.symm)
      have hA_card : (A t).card ≤ 1 := (Finset.card_le_card hA_sub).trans (by simp)
      have hB_sup : Finset.univ.erase i₀ ⊆ B t := fun j hj ↦ by
        obtain ⟨hne_j, _⟩ := Finset.mem_erase.mp hj
        have hlen_i₀ : t < (C i₀).length := by rw [hlen]; exact htm
        have hav := (hC.2 hne_j.symm).2 t ht1 hlen_i₀
        rw [hi₀_eq] at hav
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_nonNeighborFinset.mpr ⟨hav.1.symm, hav.2⟩⟩
      have hB_card : k - 1 ≤ (B t).card := by
        calc k - 1 = (Finset.univ.erase i₀ : Finset (Fin k)).card := by simp
          _ ≤ (B t).card := Finset.card_le_card hB_sup
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      simp [hA]
  have hsum_ineq : (k - 1) * ∑ t ∈ Finset.Ico 1 m, (A t).card ≤
      ∑ t ∈ Finset.Ico 1 m, (B t).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hAB
  have hLHS : 2 * ∑ t ∈ Finset.Ico 1 m, (A t).card = k * G.degree v := by
    have hswap : ∑ t ∈ Finset.Ico 1 m, (A t).card =
        ∑ i : Fin k, ((Finset.Ico 1 m).filter (fun t ↦ (C i).getVert t = v)).card := by
      simp only [A, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ i : Fin k,
        2 * ((Finset.Ico 1 m).filter (fun t ↦ (C i).getVert t = v)).card = G.degree v := fun i ↦ by
      rw [← hlen i]
      exact two_mul_card_interior_getVert_of_ne (hC.1 i) huv.symm
    simp only [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hu_mem : u ∈ nonNeighborFinset G v := mem_nonNeighborFinset.mpr ⟨huv, hnadj⟩
  have hdegu : 2 ≤ G.degree u := two_le_degree_of_isEulerian_nonempty hG hne u
  have h2_le_S : 2 ≤ nonNeighborDegreeSum G v := by
    have hle : G.degree u ≤ ∑ w ∈ nonNeighborFinset G v, G.degree w :=
      Finset.single_le_sum (f := fun w ↦ G.degree w) (fun _ _ ↦ Nat.zero_le _) hu_mem
    change G.degree u ≤ nonNeighborDegreeSum G v at hle
    omega
  have hRHS : 2 * ∑ t ∈ Finset.Ico 1 m, (B t).card = k * (nonNeighborDegreeSum G v - 2) := by
    have hswap : ∑ t ∈ Finset.Ico 1 m, (B t).card =
        ∑ j : Fin k,
          ((Finset.Ico 1 m).filter (fun t ↦ (C j).getVert t ∈ nonNeighborFinset G v)).card := by
      simp only [B, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ j : Fin k,
        2 * ((Finset.Ico 1 m).filter (fun t ↦ (C j).getVert t ∈ nonNeighborFinset G v)).card =
          nonNeighborDegreeSum G v - 2 := fun j ↦ by
      have hbi : ((Finset.Ico 1 m).filter (fun t ↦ (C j).getVert t ∈ nonNeighborFinset G v)).card =
          ∑ w ∈ nonNeighborFinset G v,
            ((Finset.Ico 1 m).filter (fun t ↦ (C j).getVert t = w)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hmem : (C j).getVert t ∈ nonNeighborFinset G v
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim), Finset.sum_eq_single ((C j).getVert t)]
          · simp
          · intro w _ hw
            simp [Ne.symm hw]
          · intro hno
            exact absurd hmem hno
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hmem h).elim)]
          refine (Finset.sum_eq_zero fun w hw ↦ ?_).symm
          have hne' : (C j).getVert t ≠ w := fun h ↦ hmem (h ▸ hw)
          simp [hne']
      rw [hbi, Finset.mul_sum, ← Finset.add_sum_erase _ _ hu_mem]
      have hself :
          2 * ((Finset.Ico 1 m).filter (fun t ↦ (C j).getVert t = u)).card = G.degree u - 2 := by
        have h := two_mul_card_interior_getVert_self (hC.1 j) (by rw [hlen j]; exact hm_pos)
        rw [hlen j] at h
        omega
      have hrest : ∑ w ∈ (nonNeighborFinset G v).erase u,
          2 * ((Finset.Ico 1 m).filter (fun t ↦ (C j).getVert t = w)).card =
          ∑ w ∈ (nonNeighborFinset G v).erase u, G.degree w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [← hlen j]
        exact two_mul_card_interior_getVert_of_ne (hC.1 j) (Finset.ne_of_mem_erase hw)
      rw [hself, hrest]
      have hS := Finset.add_sum_erase (nonNeighborFinset G v) (fun w ↦ G.degree w) hu_mem
      change G.degree u + ∑ w ∈ (nonNeighborFinset G v).erase u, G.degree w =
        nonNeighborDegreeSum G v at hS
      omega
    simp only [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hmul : k * ((k - 1) * G.degree v) ≤ k * (nonNeighborDegreeSum G v - 2) := by
    calc k * ((k - 1) * G.degree v)
        = (k - 1) * (k * G.degree v) := by ring
      _ = (k - 1) * (2 * ∑ t ∈ Finset.Ico 1 m, (A t).card) := by rw [hLHS]
      _ = 2 * ((k - 1) * ∑ t ∈ Finset.Ico 1 m, (A t).card) := by ring
      _ ≤ 2 * ∑ t ∈ Finset.Ico 1 m, (B t).card := Nat.mul_le_mul_left 2 hsum_ineq
      _ = k * (nonNeighborDegreeSum G v - 2) := hRHS
  have hle_sub : (k - 1) * G.degree v ≤ nonNeighborDegreeSum G v - 2 :=
    Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

/-- Integer form of **Lemma `lem:avbounds` (iii), part 2**: when `G.maxDegree ≤ Fintype.card V - 2`,
for every vertex `v`, `(G.avoidanceIndex - 1) * G.degree v + 2 ≤ nonNeighborDegreeSum G v`. -/
theorem avoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum
    (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty)
    (hmax : G.maxDegree ≤ Fintype.card V - 2) (v : V) :
    (G.avoidanceIndex - 1) * G.degree v + 2 ≤ nonNeighborDegreeSum G v := by
  have hdeg2 : 2 ≤ G.degree v := two_le_degree_of_isEulerian_nonempty hG hne v
  have hdeg_le : G.degree v ≤ Fintype.card V - 2 := (G.degree_le_maxDegree v).trans hmax
  have hcard2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have h0 : Fintype.card V - 2 = 0 := by omega
    omega
  have hcard_pos : 0 < (nonNeighborFinset G v).card := by
    rw [card_nonNeighborFinset]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨huv, hnadj⟩ := mem_nonNeighborFinset.mp hu
  have hvu := vertexAvoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum
    hG hne huv hnadj
  have hav_le : G.avoidanceIndex ≤ G.vertexAvoidanceIndex u :=
    G.avoidanceIndex_le_vertexAvoidanceIndex u
  have hmul : (G.avoidanceIndex - 1) * G.degree v ≤ (G.vertexAvoidanceIndex u - 1) * G.degree v :=
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hav_le 1)
  omega

/-- Rational form of **Lemma `lem:avbounds` (iii), part 2**: when
`G.maxDegree ≤ Fintype.card V - 2`, for every vertex `v`,
`(G.avoidanceIndex : ℚ) ≤ ((nonNeighborDegreeSum G v : ℚ) - 2) / G.degree v + 1`. -/
theorem avoidanceIndex_le_nonNeighborDegreeSum_div (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (hmax : G.maxDegree ≤ Fintype.card V - 2) (v : V) :
    (G.avoidanceIndex : ℚ) ≤ ((nonNeighborDegreeSum G v : ℚ) - 2) / (G.degree v : ℚ) + 1 := by
  have hnat := avoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum hG hne hmax v
  have hav1 : 1 ≤ G.avoidanceIndex := one_le_avoidanceIndex hG hne
  have hdeg2 : 2 ≤ G.degree v := two_le_degree_of_isEulerian_nonempty hG hne v
  have hdeg_pos : (0 : ℚ) < (G.degree v : ℚ) := by exact_mod_cast (by omega : 0 < G.degree v)
  have hq0 : ((G.avoidanceIndex - 1 : ℕ) : ℚ) * (G.degree v : ℚ) + 2 ≤
      (nonNeighborDegreeSum G v : ℚ) := by exact_mod_cast hnat
  rw [Nat.cast_sub hav1, Nat.cast_one] at hq0
  rw [← sub_le_iff_le_add, le_div_iff₀ hdeg_pos]
  linarith

/-- **Lemma `lem:avbounds` (iii), part 3**: when `G.maxDegree ≤ Fintype.card V - 2`,
`G.avoidanceIndex ≤ Fintype.card V - G.maxDegree - 1`. -/
theorem avoidanceIndex_le_card_sub_maxDegree_sub_one (hG : G.IsEulerianGraph)
    (hne : G.edgeFinset.Nonempty) (hmax : G.maxDegree ≤ Fintype.card V - 2) :
    G.avoidanceIndex ≤ Fintype.card V - G.maxDegree - 1 := by
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hnat := avoidanceIndex_sub_one_mul_degree_add_two_le_nonNeighborDegreeSum hG hne hmax v
  have hdeg_pos : 0 < G.maxDegree := by
    rw [hv]
    exact lt_of_lt_of_le (by omega) (two_le_degree_of_isEulerian_nonempty hG hne v)
  have hS_le : nonNeighborDegreeSum G v ≤ (Fintype.card V - 1 - G.maxDegree) * G.maxDegree := by
    calc nonNeighborDegreeSum G v
        = ∑ w ∈ nonNeighborFinset G v, G.degree w := rfl
      _ ≤ ∑ _w ∈ nonNeighborFinset G v, G.maxDegree :=
          Finset.sum_le_sum fun w _ ↦ G.degree_le_maxDegree w
      _ = (nonNeighborFinset G v).card * G.maxDegree := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card V - 1 - G.maxDegree) * G.maxDegree := by
          rw [card_nonNeighborFinset, hv]
  have hmul_lt : (G.avoidanceIndex - 1) * G.maxDegree <
      (Fintype.card V - 1 - G.maxDegree) * G.maxDegree := by
    rw [hv] at hS_le ⊢
    omega
  have hlt : G.avoidanceIndex - 1 < Fintype.card V - 1 - G.maxDegree :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  omega

/-- Combined statement of **Lemma `lem:avbounds`**: parts `(i)`, `(ii)`, and `(iii)` for any
Eulerian graph `G` with at least one edge. -/
theorem lemma_avbounds (hG : G.IsEulerianGraph) (hne : G.edgeFinset.Nonempty) :
    G.avoidanceIndex ≤ G.minDegree ∧
    (∀ v : V, G.avoidanceIndex ≤ (G.induce (G.neighborSet v)).indepNum) ∧
    (G.maxDegree = Fintype.card V - 1 → G.avoidanceIndex = 1) ∧
    (G.maxDegree ≠ Fintype.card V - 1 →
      (∀ v : V, (G.avoidanceIndex : ℚ) ≤
        ((nonNeighborDegreeSum G v : ℚ) - 2) / (G.degree v : ℚ) + 1) ∧
      G.avoidanceIndex ≤ Fintype.card V - G.maxDegree - 1) := by
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hlt_card : G.maxDegree < Fintype.card V := by
    rw [hv₀]; exact G.degree_lt_card_verts v₀
  refine ⟨avoidanceIndex_le_minDegree hG hne, avoidanceIndex_le_indepNum_neighborSet hG hne,
    avoidanceIndex_eq_one_of_maxDegree_eq_card_sub_one hG hne, fun hne_max ↦ ?_⟩
  have hmax2 : G.maxDegree ≤ Fintype.card V - 2 := by omega
  exact ⟨avoidanceIndex_le_nonNeighborDegreeSum_div hG hne hmax2,
    avoidanceIndex_le_card_sub_maxDegree_sub_one hG hne hmax2⟩

end AvoidanceBounds

/-! ### Index-Based Walk Splicing API -/

section WalkSplicing

/-- The prefix of length `min t w.length` of a walk `w : G.Walk a b`, ending at `w.getVert t`. -/
def walkPrefix {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) (t : ℕ), G.Walk a (w.getVert t)
  | _, Walk.nil, _ => Walk.nil
  | _, Walk.cons _ _, 0 => Walk.nil
  | _, Walk.cons hadj r, t + 1 => Walk.cons hadj (walkPrefix r t)

/-- The suffix of a walk `w : G.Walk a b` starting from step `t`. -/
def walkSuffix {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) (t : ℕ), G.Walk (w.getVert t) b
  | _, w, 0 => w.copy (Walk.getVert_zero w).symm rfl
  | _, Walk.nil, _ + 1 => Walk.nil
  | _, Walk.cons _ r, t + 1 =>
    (walkSuffix r t).copy (Walk.getVert_cons_succ _ _).symm rfl

@[simp]
theorem walkPrefix_length {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) {t : ℕ}, t ≤ w.length → (walkPrefix w t).length = t
  | _, Walk.nil, 0, _ => rfl
  | _, Walk.nil, _ + 1, ht => by simp only [Walk.length_nil] at ht; omega
  | _, Walk.cons _ _, 0, _ => rfl
  | _, Walk.cons _ r, t + 1, ht => by
    simp only [walkPrefix]
    exact congrArg (· + 1) (walkPrefix_length r (Nat.le_of_succ_le_succ ht))

@[simp]
theorem walkSuffix_length {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) {t : ℕ}, t ≤ w.length → (walkSuffix w t).length = w.length - t
  | _, _, 0, _ => by simp [walkSuffix]
  | _, Walk.nil, _ + 1, ht => by simp only [Walk.length_nil] at ht; omega
  | _, Walk.cons _ r, t + 1, ht => by
    dsimp only [walkSuffix]
    rw [Walk.length_copy, walkSuffix_length r (Nat.le_of_succ_le_succ ht), Walk.length_cons]
    omega

theorem walkPrefix_getVert {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) {t : ℕ}, t ≤ w.length → ∀ {k : ℕ}, k ≤ t →
      (walkPrefix w t).getVert k = w.getVert k
  | _, Walk.nil, 0, _, 0, _ => rfl
  | _, Walk.nil, 0, _, _ + 1, hk => by omega
  | _, Walk.nil, _ + 1, ht, _, _ => by simp only [Walk.length_nil] at ht; omega
  | _, Walk.cons _ _, 0, _, 0, _ => rfl
  | _, Walk.cons _ _, 0, _, _ + 1, hk => by omega
  | _, Walk.cons _ _, _ + 1, _, 0, _ => rfl
  | _, Walk.cons _ r, _ + 1, ht, _ + 1, hk => by
    simp only [walkPrefix, Walk.getVert_cons_succ]
    exact walkPrefix_getVert r (Nat.le_of_succ_le_succ ht) (Nat.le_of_succ_le_succ hk)

theorem walkSuffix_getVert {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) {t : ℕ}, t ≤ w.length → ∀ {k : ℕ}, k ≤ w.length - t →
      (walkSuffix w t).getVert k = w.getVert (t + k)
  | _, _, 0, _, _, _ => by simp [walkSuffix]
  | _, Walk.nil, _ + 1, ht, _, _ => by simp only [Walk.length_nil] at ht; omega
  | _, Walk.cons _ r, t + 1, ht, k, hk => by
    dsimp only [walkSuffix]
    have hk' : k ≤ r.length - t := by rw [Walk.length_cons] at hk; omega
    have h1 := walkSuffix_getVert r (Nat.le_of_succ_le_succ ht) hk'
    have hadd : t + 1 + k = (t + k) + 1 := by omega
    rw [Walk.getVert_copy, hadd, Walk.getVert_cons_succ]
    exact h1

theorem walkPrefix_edges_append_walkSuffix_edges {V : Type*} {G : SimpleGraph V} {b : V} :
    ∀ {a : V} (w : G.Walk a b) (t : ℕ),
      (walkPrefix w t).edges ++ (walkSuffix w t).edges = w.edges
  | _, Walk.nil, 0 => by simp [walkPrefix, walkSuffix]
  | _, Walk.nil, _ + 1 => rfl
  | _, Walk.cons _ _, 0 => by simp only [walkPrefix, walkSuffix, Walk.edges_copy]; rfl
  | _, Walk.cons _ r, t + 1 => by
    simp only [walkPrefix, walkSuffix, Walk.edges_cons, Walk.edges_copy]
    exact congrArg _ (walkPrefix_edges_append_walkSuffix_edges r t)

/-- Splice a closed walk `B` based at `w.getVert t` into `w` at step `t`. -/
@[expose] def spliceWalk {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) (t : ℕ)
    (B : G.Walk (w.getVert t) (w.getVert t)) : G.Walk u u :=
  (walkPrefix w t).append (B.append (walkSuffix w t))

theorem spliceWalk_length {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) {t : ℕ}
    (ht : t ≤ w.length) (B : G.Walk (w.getVert t) (w.getVert t)) :
    (spliceWalk w t B).length = w.length + B.length := by
  simp only [spliceWalk, Walk.length_append, walkPrefix_length w ht, walkSuffix_length w ht]
  omega

theorem spliceWalk_edges_perm {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) (t : ℕ)
    (B : G.Walk (w.getVert t) (w.getVert t)) :
    (spliceWalk w t B).edges.Perm (B.edges ++ w.edges) := by
  simp only [spliceWalk, Walk.edges_append]
  have hps := walkPrefix_edges_append_walkSuffix_edges w t
  have hp1 : ((walkPrefix w t).edges ++ (B.edges ++ (walkSuffix w t).edges)).Perm
      (B.edges ++ ((walkPrefix w t).edges ++ (walkSuffix w t).edges)) :=
    List.perm_append_comm.trans (by
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left _)
  rw [hps] at hp1
  exact hp1

theorem spliceWalk_getVert_le {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) {t : ℕ}
    (ht : t ≤ w.length) (B : G.Walk (w.getVert t) (w.getVert t)) {k : ℕ} (hk : k ≤ t) :
    (spliceWalk w t B).getVert k = w.getVert k := by
  simp only [spliceWalk]
  rw [Walk.getVert_append]
  split_ifs with hlt
  · exact walkPrefix_getVert w ht hk
  · have hkt : k = t := by rw [walkPrefix_length w ht] at hlt; omega
    subst hkt
    rw [walkPrefix_length w ht, Nat.sub_self, Walk.getVert_zero]

theorem spliceWalk_getVert_mid {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) {t : ℕ}
    (ht : t ≤ w.length) (B : G.Walk (w.getVert t) (w.getVert t)) {r : ℕ} (hr : r ≤ B.length) :
    (spliceWalk w t B).getVert (t + r) = B.getVert r := by
  simp only [spliceWalk]
  rw [Walk.getVert_append]
  split_ifs with hlt
  · rw [walkPrefix_length w ht] at hlt
    omega
  · rw [walkPrefix_length w ht, Nat.add_sub_cancel_left, Walk.getVert_append]
    split_ifs with hltB
    · rfl
    · have hrb : r = B.length := by omega
      subst hrb; rw [Walk.getVert_length, Nat.sub_self, Walk.getVert_zero]

theorem spliceWalk_getVert_ge {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) {t : ℕ}
    (ht : t ≤ w.length) (B : G.Walk (w.getVert t) (w.getVert t)) {k : ℕ}
    (hk1 : t + B.length ≤ k) (hk2 : k ≤ w.length + B.length) :
    (spliceWalk w t B).getVert k = w.getVert (k - B.length) := by
  simp only [spliceWalk]
  rw [Walk.getVert_append]
  have hplen : (walkPrefix w t).length = t := walkPrefix_length w ht
  split_ifs with hlt
  · rw [hplen] at hlt
    have hB0 : B.length = 0 := by omega
    have hkt : k = t := by omega
    subst hkt; simp [hB0, walkPrefix_getVert w ht le_rfl]
  · rw [hplen, Walk.getVert_append]
    split_ifs with hltB
    · have hkB : k - t = B.length := by omega
      have : k = t + B.length := by omega
      omega
    · rw [walkSuffix_getVert w ht (by omega)]
      congr 1; omega

theorem spliceWalk_areAvoidingWalks {V : Type*} {G : SimpleGraph V} {u : V}
    {w₁ w₂ : G.Walk u u} (hw : G.AreAvoidingWalks w₁ w₂) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t < w₁.length) {B₁ : G.Walk (w₁.getVert t) (w₁.getVert t)}
    {B₂ : G.Walk (w₂.getVert t) (w₂.getVert t)} (hB : G.AreAvoidingWalks B₁ B₂)
    (hB_nonempty : 0 < B₁.length) :
    G.AreAvoidingWalks (spliceWalk w₁ t B₁) (spliceWalk w₂ t B₂) := by
  have ht2' : t < w₂.length := hw.1 ▸ ht2
  have hB2_len : B₁.length = B₂.length := hB.1
  refine ⟨by rw [spliceWalk_length w₁ ht2.le, spliceWalk_length w₂ ht2'.le, hw.1, hB2_len],
    fun k hk1 hk_len ↦ ?_⟩
  rw [spliceWalk_length w₁ ht2.le] at hk_len
  by_cases hk_le : k < t
  · rw [spliceWalk_getVert_le w₁ ht2.le B₁ hk_le.le, spliceWalk_getVert_le w₂ ht2'.le B₂ hk_le.le]
    exact hw.2 k hk1 (hk_le.trans ht2)
  · by_cases hk_end : k < t + B₁.length
    · have hk_mid : t ≤ k := by omega
      have hkt : k = t + (k - t) := by omega
      rw [hkt, spliceWalk_getVert_mid w₁ ht2.le B₁ (by omega),
        spliceWalk_getVert_mid w₂ ht2'.le B₂ (by omega)]
      by_cases hkt0 : k = t
      · subst hkt0
        simp only [Nat.sub_self, Walk.getVert_zero]
        exact hw.2 k hk1 ht2
      · exact hB.2 (k - t) (by omega) (by omega)
    · have hk_ge : t + B₁.length ≤ k := by omega
      rw [spliceWalk_getVert_ge w₁ ht2.le B₁ hk_ge hk_len.le,
        spliceWalk_getVert_ge w₂ ht2'.le B₂ (hB2_len ▸ hk_ge) (hw.1 ▸ hB2_len ▸ hk_len.le),
        ← hB2_len]
      by_cases hkb : k = t + B₁.length
      · subst hkb
        simp only [Nat.add_sub_cancel]
        exact hw.2 t ht1 ht2
      · exact hw.2 (k - B₁.length) (by omega) (by omega)

end WalkSplicing

end Papers.arxiv_2304_11021
