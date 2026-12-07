module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.GraphPrimitives

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Polynomial-Time 7-Approximation for Feedback Vertex Set

This module implements a self-contained, polynomial-time, integer-weight local-ratio
7-approximation algorithm `fvsApprox` for Feedback Vertex Set on simple graphs, used by the
Section 4 FPT algorithm (`FeedbackVertexFPT.lean`) to compute a feedback vertex set of size
$O(\mathrm{fvn}(G))$ from an input graph alone.

## Main definitions

* `Papers.«arxiv-2308.00501».coreVerts`, `isAcyclicBool`: polynomial-time leaf stripping and
  acyclicity decision procedure.
* `Papers.«arxiv-2308.00501».findIsoCycle`: polynomial-time detection of an isolated cycle
  component inside a minimum-degree-2 subgraph.
* `Papers.«arxiv-2308.00501».fvsApprox`: polynomial-time 7-approximation for Feedback Vertex Set.

## Main results

* `Papers.«arxiv-2308.00501».isAcyclicBool_eq_true_iff`: exact correctness of `isAcyclicBool`.
* `Papers.«arxiv-2308.00501».fvs_local_ratio_bound`: for any graph with minimum degree `≥ 2` and
  no isolated cycle components, every minimal FVS `D` and every FVS `F` satisfy
  `∑ v ∈ D, (deg v - 1) ≤ 7 * ∑ v ∈ F, (deg v - 1)`.
* `Papers.«arxiv-2308.00501».fvsApprox_spec`: `fvsApprox G` is a duplicate-free feedback vertex
  set of `G` of size at most `7 * graphFVN G`.
* `Papers.«arxiv-2308.00501».computableInPolyTime_fvsApprox`: polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Local-ratio combinatorial inequalities on simple graphs -/

/-- For any finite simple graph `G` with minimum degree at least `2` and any feedback vertex set
`F`, `∑ v, (deg v - 2) ≤ 2 * ∑ v ∈ F, (deg v - 1)`. -/
theorem sum_deg_sub_two_le_two_mul_fvs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin2 : ∀ v : V, 2 ≤ G.degree v)
    {F : Finset V} (hF : G.IsFeedbackVertexSet (F : Set V)) :
    ∑ v : V, (G.degree v - 2) ≤ 2 * ∑ v ∈ F, (G.degree v - 1) := by
  classical
  have hacyc : (G.induce (F : Set V)ᶜ).IsAcyclic := isFeedbackVertexSet_iff.mp hF
  have hH_edges : (G.induce (F : Set V)ᶜ).edgeFinset.card ≤ Fintype.card { v : V // v ∉ F } := by
    have hdeg1 := hacyc.isSubgraphDegenerate_one.isDegenerate
    have h1 := hdeg1.card_edgeFinset_le
    simpa [Fintype.card_subtype] using h1
  have hH_card : Fintype.card { v : V // v ∉ F } = Fintype.card V - F.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  -- Partition `G.edgeFinset` into edges inside `Fᶜ` and edges incident to `F`
  let E_in : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∉ F)
  let E_hit : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ u ∈ F, u ∈ e)
  have hE_split : G.edgeFinset.card ≤ E_in.card + E_hit.card := by
    have hsub : G.edgeFinset ⊆ E_in ∪ E_hit := by
      intro e he
      by_cases h : ∃ u ∈ F, u ∈ e
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
      · push Not at h
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun u hu huF => h u huF hu⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hEin_le : E_in.card ≤ (G.induce (F : Set V)ᶜ).edgeFinset.card := by
    let mapE : Sym2 { v : V // v ∉ F } → Sym2 V := Sym2.map Subtype.val
    have hinj : Function.Injective mapE := Sym2.map.injective Subtype.val_injective
    have hsub : E_in ⊆ (G.induce (F : Set V)ᶜ).edgeFinset.image mapE := by
      intro e he
      obtain ⟨heG, hnotF⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∉ F := hnotF a (Sym2.mem_mk_left a b)
        have hb : b ∉ F := hnotF b (Sym2.mem_mk_right a b)
        have hadj : G.Adj a b := mem_edgeFinset.mp heG
        refine Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        exact mem_edgeFinset.mpr hadj
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hEhit_le : E_hit.card ≤ ∑ v ∈ F, G.degree v := by
    have hsub : E_hit ⊆ F.biUnion (fun v => G.incidenceFinset v) := by
      intro e he
      obtain ⟨heG, u, huF, hue⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨u, huF, mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp heG, hue⟩⟩
    calc E_hit.card ≤ (F.biUnion (fun v => G.incidenceFinset v)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ F, (G.incidenceFinset v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ F, G.degree v := by
          refine Finset.sum_congr rfl fun v _ => G.card_incidenceFinset_eq_degree v
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_V : ∑ v : V, (G.degree v - 2) + 2 * Fintype.card V = ∑ v : V, G.degree v := by
    have h1 : ∑ v : V, (G.degree v - 2 + 2) = ∑ v : V, G.degree v :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hmin2 v)
    rw [Finset.sum_add_distrib] at h1
    simpa [mul_comm] using h1
  have hsum_F : ∑ v ∈ F, (G.degree v - 1) + F.card = ∑ v ∈ F, G.degree v := by
    have h1 : ∑ v ∈ F, (G.degree v - 1 + 1) = ∑ v ∈ F, G.degree v :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (by have := hmin2 v; omega)
    rw [Finset.sum_add_distrib] at h1
    simpa using h1
  have hF_le_V : F.card ≤ Fintype.card V := Finset.card_le_univ F
  omega

/-- Every nonempty connected component `C` of `G[V₂]` in a minimum-degree-`≥ 2` graph without
isolated cycle components has at least `2` edges to `V₃` and contains at most `1` vertex of any
minimal feedback vertex set `D`. -/
theorem two_mul_card_D_deg2_le_sum_deg_V3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin2 : ∀ v : V, 2 ≤ G.degree v)
    (hno_iso : ∀ v : V, ∃ w : V, G.Reachable v w ∧ 3 ≤ G.degree w)
    {D : Finset V} (hD : G.IsFeedbackVertexSet (D : Set V))
    (hmin : ∀ u ∈ D, ¬ G.IsFeedbackVertexSet ((D.erase u : Finset V) : Set V)) :
    2 * (D.filter (fun v => G.degree v = 2)).card ≤
      ∑ v ∈ Finset.univ.filter (fun v : V => 3 ≤ G.degree v), G.degree v := by
  classical
  set V2 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 2)
  set V3 : Finset V := Finset.univ.filter (fun v : V => 3 ≤ G.degree v)
  let H : SimpleGraph { v : V // v ∈ V2 } := G.induce (V2 : Set V)
  -- Helper: any subset `S ⊆ V2` is acyclic in `G`, because a cycle in `V2` would be an isolated
  -- component of `G` with no degree-`≥ 3` vertex.
  have hH_acyc : H.IsAcyclic := by
    intro v p hp
    -- Every vertex of `p.support` has `G.degree = 2` and `≥ 2` neighbors in `p.support`!
    let S : Set V := { u : V | ∃ x : { w : V // w ∈ V2 }, x ∈ p.support ∧ x.1 = u }
    have hS_closed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S := by
      rintro a ⟨x, hx_sup, rfl⟩ b hab
      -- Rotate cycle `p` to start at `x`
      let q := p.rotate x hx_sup
      have hq_cyc : q.IsCycle := hp.rotate hx_sup
      have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
      let y1 : { w : V // w ∈ V2 } := q.getVert 1
      let y2 : { w : V // w ∈ V2 } := q.getVert (q.length - 1)
      have hy1_adj : G.Adj x.1 y1.1 := by
        have h : H.Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero] at h
        exact h
      have hy2_adj : G.Adj x.1 y2.1 := by
        have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
        have heq : q.length - 1 + 1 = q.length := by omega
        rw [heq, Walk.getVert_length] at h
        exact h.symm
      have hy1_sup : y1 ∈ p.support := by
        have h : y1 ∈ q.support := Walk.getVert_mem_support q 1
        rwa [Walk.mem_support_rotate_iff] at h
      have hy2_sup : y2 ∈ p.support := by
        have h : y2 ∈ q.support := Walk.getVert_mem_support q (q.length - 1)
        rwa [Walk.mem_support_rotate_iff] at h
      have hy12_ne : y1.1 ≠ y2.1 := by
        intro heq
        have hsub : y1 = y2 := Subtype.ext heq
        have hnd := hq_cyc.support_nodup
        have ht1 : q.support[1]'(by rw [Walk.length_support]; omega) = y1 :=
          (Walk.getVert_eq_support_getElem q (by omega)).symm
        have ht2 : q.support[q.length - 1]'(by rw [Walk.length_support]; omega) = y2 :=
          (Walk.getVert_eq_support_getElem q (by omega)).symm
        have htail_len : q.support.tail.length = q.length := by
          rw [List.length_tail, Walk.length_support]; omega
        have he1 : q.support.tail[0]'(by omega) = y1 := by
          rw [List.getElem_tail]; exact ht1
        have he2 : q.support.tail[q.length - 2]'(by omega) = y2 := by
          rw [List.getElem_tail]
          simp [show q.length - 2 + 1 = q.length - 1 by omega, ht2]
        have hinj : (⟨0, by omega⟩ : Fin q.support.tail.length) = ⟨q.length - 2, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) (by dsimp only; rw [he1, he2]; exact hsub)
        have h0eq : (0 : ℕ) = q.length - 2 := congrArg Fin.val hinj
        omega
      -- Since `G.degree x.1 = 2`, `{y1.1, y2.1} = G.neighborFinset x.1`, so `b ∈ {y1.1, y2.1}`!
      have hdeg2 : (G.neighborFinset x.1).card = 2 := by
        rw [G.card_neighborFinset_eq_degree]
        exact (Finset.mem_filter.mp x.2).2
      have hpair_sub : ({y1.1, y2.1} : Finset V) ⊆ G.neighborFinset x.1 := by
        intro z hz
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hy1_adj
        · rw [Finset.mem_singleton.mp hz']; exact hy2_adj
      have hpair_eq : ({y1.1, y2.1} : Finset V) = G.neighborFinset x.1 :=
        Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hy12_ne, hdeg2])
      have hb_in : b ∈ ({y1.1, y2.1} : Finset V) := by
        rw [hpair_eq, mem_neighborFinset]; exact hab
      rcases Finset.mem_insert.mp hb_in with rfl | hb'
      · exact ⟨y1, hy1_sup, rfl⟩
      · rw [Finset.mem_singleton.mp hb']; exact ⟨y2, hy2_sup, rfl⟩
    -- Now `v.1 ∈ S` can reach some `w` with `3 ≤ G.degree w`, hence `w ∈ S ⊆ V2`, contradiction!
    obtain ⟨w, hreach, hw3⟩ := hno_iso v.1
    obtain ⟨walk⟩ := hreach
    have hwalk_S : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b wk ha
      induction wk with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hS_closed _ ha _ hadj)
    obtain ⟨x, _, rfl⟩ := hwalk_S walk ⟨v, Walk.start_mem_support p, rfl⟩
    have hx2 : G.degree x.1 = 2 := (Finset.mem_filter.mp x.2).2
    omega
  -- Property 1: Every connected component `C` of `H` contains at most `1` vertex of `D`.
  have hcomp_D_le1 : ∀ C : H.ConnectedComponent,
      (Finset.univ.filter (fun x : { v : V // v ∈ V2 } => H.connectedComponentMk x = C ∧
        x.1 ∈ D)).card ≤ 1 := by
    intro C
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hxC : H.connectedComponentMk x = C := (Finset.mem_filter.mp hx).2.1
    have hxD : x.1 ∈ D := (Finset.mem_filter.mp hx).2.2
    have hyC : H.connectedComponentMk y = C := (Finset.mem_filter.mp hy).2.1
    have hyD : y.1 ∈ D := (Finset.mem_filter.mp hy).2.2
    have hnot : ¬ G.IsFeedbackVertexSet ((D.erase x.1 : Finset V) : Set V) := hmin x.1 hxD
    rw [isFeedbackVertexSet_iff] at hnot
    -- Extract a cycle `p` in `G - (D.erase x.1)`
    have hex_cyc : ∃ (a : { v : V // v ∉ D.erase x.1 })
        (p : (G.induce ((D.erase x.1 : Finset V) : Set V)ᶜ).Walk a a), p.IsCycle := by
      by_contra hno; push Not at hno; exact hnot (fun a p hp => hno a p hp)
    obtain ⟨a, p, hp⟩ := hex_cyc
    -- `p` must visit `x.1` (otherwise `p` lives in `G - D`, contradicting `hD`)
    have hx_not_er : x.1 ∉ D.erase x.1 := Finset.notMem_erase x.1 D
    have hx_in_p : (⟨x.1, hx_not_er⟩ : { v : V // v ∉ D.erase x.1 }) ∈ p.support := by
      by_contra hx_not
      have hacycD : (G.induce (D : Set V)ᶜ).IsAcyclic := isFeedbackVertexSet_iff.mp hD
      have hnotD : ∀ z ∈ p.support, z.1 ∉ D := fun z hz hzD => by
        by_cases hzx : z.1 = x.1
        · have hzeq : z = ⟨x.1, hx_not_er⟩ := Subtype.ext hzx
          exact hx_not (hzeq ▸ hz)
        · exact z.2 (Finset.mem_erase.mpr ⟨hzx, hzD⟩)
      let emb : G.induce (D : Set V)ᶜ ↪g G.induce ((D.erase x.1 : Finset V) : Set V)ᶜ :=
        { toFun := fun v => ⟨v.1, fun h => v.2 (Finset.erase_subset x.1 D h)⟩
          inj' := fun u w h =>
            Subtype.ext (congrArg (Subtype.val : { v : V // v ∉ D.erase x.1 } → V) h)
          map_rel_iff' := Iff.rfl }
      have hlift : ∀ {u v : { w : V // w ∉ D.erase x.1 }}
          (wk : (G.induce ((D.erase x.1 : Finset V) : Set V)ᶜ).Walk u v)
          (hu : u.1 ∉ D) (hv : v.1 ∉ D) (_hwk : ∀ z ∈ wk.support, z.1 ∉ D),
          ∃ q : (G.induce (D : Set V)ᶜ).Walk ⟨u.1, hu⟩ ⟨v.1, hv⟩, q.map emb.toHom = wk := by
        intro u v wk
        induction wk with
        | nil =>
          intro hu hv _
          exact ⟨Walk.nil, rfl⟩
        | @cons u' v' w' hadj tail ih =>
          intro hu hv hwk
          have hv' : v'.1 ∉ D := hwk v' (List.mem_cons_of_mem _ (Walk.start_mem_support tail))
          obtain ⟨q', hq'⟩ := ih hv' hv (fun z hz => hwk z (List.mem_cons_of_mem _ hz))
          have hadj' : (G.induce (D : Set V)ᶜ).Adj ⟨u'.1, hu⟩ ⟨v'.1, hv'⟩ := hadj
          exact ⟨Walk.cons hadj' q', by simp [hq']⟩
      have haD : a.1 ∉ D := hnotD a (Walk.start_mem_support p)
      obtain ⟨q, hq⟩ := hlift p haD haD hnotD
      have hq_cyc : q.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have hmap := hp.edges_nodup
          rw [← hq, Walk.edges_map] at hmap
          exact List.Nodup.of_map _ hmap
        · intro hnil
          rw [hnil] at hq
          exact hp.ne_nil hq.symm
        · have hmap := hp.support_nodup
          rw [← hq, Walk.support_map, ← List.map_tail] at hmap
          exact List.Nodup.of_map _ hmap
      exact hacycD q hq_cyc
    -- Also `p` cannot visit `y.1`, since `y.1 ∈ D.erase x.1`
    have hy_in_er : y.1 ∈ D.erase x.1 :=
      Finset.mem_erase.mpr ⟨fun heq => hxy (Subtype.ext heq.symm), hyD⟩
    -- Take a shortest (path) walk in `H` from `x` to `y`
    have hreach_xy : H.Reachable x y := ConnectedComponent.exact (hxC.trans hyC.symm)
    obtain ⟨wxy⟩ := hreach_xy
    let path := wxy.toPath
    -- Every vertex of `p.support` that lies in `V2` has BOTH of its `G`-neighbors in `p.support`!
    have hp_closed : ∀ z ∈ p.support, z.1 ∈ V2 → ∀ b, G.Adj z.1 b →
        ∃ hb : b ∉ D.erase x.1, (⟨b, hb⟩ : { v : V // v ∉ D.erase x.1 }) ∈ p.support := by
      intro z hz hzV2 b hzb
      let q := p.rotate z hz
      have hq_cyc : q.IsCycle := hp.rotate hz
      have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
      let y1 := q.getVert 1
      let y2 := q.getVert (q.length - 1)
      have hy1_adj : G.Adj z.1 y1.1 := by
        have h := q.adj_getVert_succ (i := 0) (by omega); simpa [y1, q] using h
      have hy2_adj : G.Adj z.1 y2.1 := by
        have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
        have heq : q.length - 1 + 1 = q.length := by omega
        rw [heq, Walk.getVert_length] at h; exact h.symm
      have hy1_sup : y1 ∈ p.support := by
        have h : y1 ∈ q.support := Walk.getVert_mem_support q 1
        rwa [Walk.mem_support_rotate_iff] at h
      have hy2_sup : y2 ∈ p.support := by
        have h : y2 ∈ q.support := Walk.getVert_mem_support q (q.length - 1)
        rwa [Walk.mem_support_rotate_iff] at h
      have hy12_ne : y1.1 ≠ y2.1 := by
        intro heq
        have hsub : y1 = y2 := Subtype.ext heq
        have hnd := hq_cyc.support_nodup
        have ht1 : q.support[1]'(by rw [Walk.length_support]; omega) = y1 :=
          (Walk.getVert_eq_support_getElem q (by omega)).symm
        have ht2 : q.support[q.length - 1]'(by rw [Walk.length_support]; omega) = y2 :=
          (Walk.getVert_eq_support_getElem q (by omega)).symm
        have htail_len : q.support.tail.length = q.length := by
          rw [List.length_tail, Walk.length_support]; omega
        have he1 : q.support.tail[0]'(by omega) = y1 := by
          rw [List.getElem_tail]; exact ht1
        have he2 : q.support.tail[q.length - 2]'(by omega) = y2 := by
          rw [List.getElem_tail]
          simp [show q.length - 2 + 1 = q.length - 1 by omega, ht2]
        have hinj : (⟨0, by omega⟩ : Fin q.support.tail.length) = ⟨q.length - 2, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) (by dsimp only; rw [he1, he2]; exact hsub)
        have h0eq : (0 : ℕ) = q.length - 2 := congrArg Fin.val hinj
        omega
      have hdeg2 : (G.neighborFinset z.1).card = 2 := by
        rw [G.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hzV2).2
      have hpair_sub : ({y1.1, y2.1} : Finset V) ⊆ G.neighborFinset z.1 := by
        intro w hw; rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hy1_adj
        · rw [Finset.mem_singleton.mp hw']; exact hy2_adj
      have hpair_eq : ({y1.1, y2.1} : Finset V) = G.neighborFinset z.1 :=
        Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hy12_ne, hdeg2])
      have hb_in : b ∈ ({y1.1, y2.1} : Finset V) := by
        rw [hpair_eq, mem_neighborFinset]; exact hzb
      rcases Finset.mem_insert.mp hb_in with rfl | hb'
      · exact ⟨y1.2, hy1_sup⟩
      · rw [Finset.mem_singleton.mp hb']; exact ⟨y2.2, hy2_sup⟩
    -- Walk along `wxy` from `x` to `y`: by induction every vertex along `wxy` lands in `p.support`!
    have hwalk_p : ∀ {u v : { w : V // w ∈ V2 }}, H.Walk u v →
        (∃ hu : u.1 ∉ D.erase x.1, (⟨u.1, hu⟩ : { w : V // w ∉ D.erase x.1 }) ∈ p.support) →
        ∃ hv : v.1 ∉ D.erase x.1, (⟨v.1, hv⟩ : { w : V // w ∉ D.erase x.1 }) ∈ p.support := by
      intro u v wk hu
      induction wk with
      | nil => exact hu
      | @cons u' v' w' hadj _ ih =>
        obtain ⟨hu', hsup⟩ := hu
        exact ih (hp_closed ⟨u'.1, hu'⟩ hsup u'.2 v'.1 hadj)
    obtain ⟨hy_not_er, _⟩ := hwalk_p wxy ⟨hx_not_er, hx_in_p⟩
    exact hy_not_er hy_in_er
  -- Property 2: Every connected component `C` of `H` has at least `2` edges leaving `C` to `V3`.
  let compVerts (C : H.ConnectedComponent) : Finset V :=
    (Finset.univ.filter (fun x : { v : V // v ∈ V2 } => H.connectedComponentMk x = C)).image
      Subtype.val
  let compCross (C : H.ConnectedComponent) : Finset (V × V) :=
    (compVerts C ×ˢ V3).filter (fun e => G.Adj e.1 e.2)
  have hcomp_cross_ge2 : ∀ C : H.ConnectedComponent, 2 ≤ (compCross C).card := by
    intro C
    set S := compVerts C
    have hSne : S.Nonempty := by
      obtain ⟨x, rfl⟩ := C.exists_rep
      exact ⟨x.1, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    have hS_V2 : ∀ v ∈ S, v ∈ V2 := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact x.2
    have hS_acyc : (G.induce (S : Set V)).IsAcyclic := by
      -- `G.induce S` embeds into `H`, which is acyclic
      let f : G.induce (S : Set V) ↪g H :=
        { toFun := fun v => ⟨v.1, hS_V2 v.1 v.2⟩
          inj' := fun a b h => Subtype.ext (congrArg (Subtype.val : { v : V // v ∈ V2 } → V) h)
          map_rel_iff' := Iff.rfl }
      intro v p hp
      exact hH_acyc (p.map f.toHom) (hp.map f.injective)
    have hS_edges : (G.induce (S : Set V)).edgeFinset.card ≤ S.card - 1 := by
      have hdeg1 := hS_acyc.isSubgraphDegenerate_one
      let U : Finset { v // v ∈ S } := Finset.univ
      have h1 := hdeg1.card_edgeFinset_induce_le_mul_sub_one (S := U)
      have hiso : (G.induce (S : Set V)).induce (U : Set _) ≃g G.induce (S : Set V) :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, Finset.mem_univ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have heqE : ((G.induce (S : Set V)).induce (U : Set _)).edgeFinset.card =
          (G.induce (S : Set V)).edgeFinset.card := by
        simp only [SimpleGraph.edgeFinset, Set.toFinset_card]
        exact Fintype.card_congr hiso.mapEdgeSet
      have hcardU : U.card = S.card := by
        rw [Finset.card_univ, Fintype.card_coe]
      rw [heqE, hcardU, one_mul] at h1
      exact h1
    -- Count degrees of vertices in `S`: every neighbor of `v ∈ S` lies in `S` or `V3`!
    have hnbr_split : ∀ v ∈ S,
        G.degree v =
          (S.filter (fun w => G.Adj v w)).card + (V3.filter (fun w => G.Adj v w)).card := by
      intro v hv
      rw [← G.card_neighborFinset_eq_degree]
      have hdisj : Disjoint (S.filter (fun w => G.Adj v w)) (V3.filter (fun w => G.Adj v w)) := by
        rw [Finset.disjoint_left]
        intro w hwS hwV3
        have h2 : G.degree w = 2 := (Finset.mem_filter.mp (hS_V2 w (Finset.mem_filter.mp hwS).1)).2
        have h3 : 3 ≤ G.degree w := (Finset.mem_filter.mp (Finset.mem_filter.mp hwV3).1).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext w
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hadj
        by_cases hw3 : 3 ≤ G.degree w
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw3⟩, hadj⟩
        · have hw2 : w ∈ V2 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hmin2 w; omega⟩
          left
          refine ⟨?_, hadj⟩
          obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hv
          have hxC' : H.connectedComponentMk x = C := (Finset.mem_filter.mp hxC).2
          have hadjH : H.Adj x ⟨w, hw2⟩ := hadj
          exact Finset.mem_image.mpr ⟨⟨w, hw2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← hxC']; exact (ConnectedComponent.eq.mpr hadjH.reachable).symm⟩, rfl⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    have hsum_deg : ∑ v ∈ S, G.degree v = 2 * S.card := by
      calc ∑ v ∈ S, G.degree v = ∑ _v ∈ S, 2 :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp (hS_V2 v hv)).2
        _ = 2 * S.card := by simp [mul_comm]
    have hsum_in : ∑ v ∈ S, (S.filter (fun w => G.Adj v w)).card =
        2 * (G.induce (S : Set V)).edgeFinset.card := by
      rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
      rw [← Finset.sum_attach S]
      refine Finset.sum_bij (fun x _ => (⟨x.1, x.2⟩ : { w // w ∈ (S : Set V) }))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
        (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun x _ => ?_)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have himg : ((G.induce (S : Set V)).neighborFinset ⟨x.1, x.2⟩).image Subtype.val =
          S.filter (fun w => G.Adj x.1 w) := by
        ext w
        simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨u, hadj, h⟩ => h ▸ ⟨u.2, hadj⟩, fun ⟨hwS, hadj⟩ => ⟨⟨w, hwS⟩, hadj, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hsum_cross : ∑ v ∈ S, (V3.filter (fun w => G.Adj v w)).card = (compCross C).card := by
      have hbi : compCross C =
          S.biUnion (fun v => (V3.filter (fun w => G.Adj v w)).image (v, ·)) := by
        ext ⟨a, b⟩
        simp only [compCross, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, hb⟩, hadj⟩ => ⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩,
          fun ⟨_, ha, _, ⟨hb, hadj⟩, rfl, rfl⟩ => ⟨⟨ha, hb⟩, hadj⟩⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp he2
        exact hab (Prod.mk.inj h2).1.symm
    have hsum_split : ∑ v ∈ S, G.degree v =
        ∑ v ∈ S, (S.filter (fun w => G.Adj v w)).card +
        ∑ v ∈ S, (V3.filter (fun w => G.Adj v w)).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hnbr_split
    have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    omega
  -- Sum over all connected components `C : H.ConnectedComponent`
  have hD_le_comps : (D.filter (fun v => G.degree v = 2)).card ≤
      Fintype.card H.ConnectedComponent := by
    have hpart : (D.filter (fun v => G.degree v = 2)).card =
        ∑ C : H.ConnectedComponent,
          (Finset.univ.filter (fun x : { v : V // v ∈ V2 } =>
            H.connectedComponentMk x = C ∧ x.1 ∈ D)).card := by
      have hbi : (Finset.univ.filter (fun x : { v : V // v ∈ V2 } => x.1 ∈ D)) =
          Finset.univ.biUnion (fun C : H.ConnectedComponent =>
            Finset.univ.filter (fun x : { v : V // v ∈ V2 } =>
              H.connectedComponentMk x = C ∧ x.1 ∈ D)) := by
        ext x; simp
      have himg : (Finset.univ.filter (fun x : { v : V // v ∈ V2 } => x.1 ∈ D)).image Subtype.val =
          D.filter (fun v => G.degree v = 2) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hxD, h⟩ => h ▸ ⟨hxD, (Finset.mem_filter.mp x.2).2⟩,
          fun ⟨hvD, hv2⟩ => ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩, hvD, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective, hbi,
        Finset.card_biUnion]
      intro C1 _ C2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.1.symm.trans (Finset.mem_filter.mp hx2).2.1)
    rw [hpart]
    calc ∑ C : H.ConnectedComponent,
          (Finset.univ.filter (fun x : { v : V // v ∈ V2 } =>
            H.connectedComponentMk x = C ∧ x.1 ∈ D)).card
        ≤ ∑ _C : H.ConnectedComponent, 1 := Finset.sum_le_sum fun C _ => hcomp_D_le1 C
      _ = Fintype.card H.ConnectedComponent := by simp
  have hcomps_le_V3 : 2 * Fintype.card H.ConnectedComponent ≤ ∑ v ∈ V3, G.degree v := by
    let allDarts : Finset (V × V) := (V3 ×ˢ Finset.univ).filter (fun e => G.Adj e.1 e.2)
    have hall_card : allDarts.card = ∑ v ∈ V3, G.degree v := by
      have hbi : allDarts = V3.biUnion (fun v => (G.neighborFinset v).image (v, ·)) := by
        ext ⟨a, b⟩
        simp only [allDarts, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_image, mem_neighborFinset, Prod.mk.injEq]
        exact ⟨fun ⟨ha, hadj⟩ => ⟨a, ha, b, hadj, rfl, rfl⟩,
          fun ⟨_, ha, _, hadj, rfl, rfl⟩ => ⟨ha, hadj⟩⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          G.card_neighborFinset_eq_degree]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp he2
        exact hab (Prod.mk.inj h2).1.symm
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset H.ConnectedComponent))
        (fun C => (compCross C).image Prod.swap) := by
      intro C1 _ C2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨⟨u1, w1⟩, h1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨⟨u2, w2⟩, h2, hswap⟩ := Finset.mem_image.mp he2
      have hu : u1 = u2 := (Prod.mk.inj hswap).2.symm
      subst hu
      obtain ⟨x1, hx1, rfl⟩ :=
        Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      obtain ⟨x2, hx2, hx12⟩ :=
        Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      have : x1 = x2 := Subtype.ext hx12.symm
      subst this
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hsub : (Finset.univ.biUnion (fun C : H.ConnectedComponent =>
        (compCross C).image Prod.swap)) ⊆ allDarts := by
      intro e he
      obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
      obtain ⟨⟨u, w⟩, hmem, rfl⟩ := Finset.mem_image.mp heC
      obtain ⟨huw, hadj⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp huw).2, Finset.mem_univ _⟩, hadj.symm⟩
    calc 2 * Fintype.card H.ConnectedComponent
        = ∑ _C : H.ConnectedComponent, 2 := by simp [mul_comm]
      _ ≤ ∑ C : H.ConnectedComponent, (compCross C).card :=
          Finset.sum_le_sum fun C _ => hcomp_cross_ge2 C
      _ = ∑ C : H.ConnectedComponent, ((compCross C).image Prod.swap).card :=
          Finset.sum_congr rfl fun C _ =>
            (Finset.card_image_of_injective _ Prod.swap_injective).symm
      _ = (Finset.univ.biUnion (fun C : H.ConnectedComponent =>
            (compCross C).image Prod.swap)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ allDarts.card := Finset.card_le_card hsub
      _ = ∑ v ∈ V3, G.degree v := hall_card
  omega

/-- **7-Approximation Local-Ratio Inequality**: in any finite simple graph `G` with minimum degree
`≥ 2` and no isolated cycle components, every minimal FVS `D` and every FVS `F` satisfy
`∑ v ∈ D, (deg v - 1) ≤ 7 * ∑ v ∈ F, (deg v - 1)`. -/
theorem fvs_local_ratio_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin2 : ∀ v : V, 2 ≤ G.degree v)
    (hno_iso : ∀ v : V, ∃ w : V, G.Reachable v w ∧ 3 ≤ G.degree w)
    {D F : Finset V}
    (hD : G.IsFeedbackVertexSet (D : Set V))
    (hmin : ∀ u ∈ D, ¬ G.IsFeedbackVertexSet ((D.erase u : Finset V) : Set V))
    (hF : G.IsFeedbackVertexSet (F : Set V)) :
    ∑ v ∈ D, (G.degree v - 1) ≤ 7 * ∑ v ∈ F, (G.degree v - 1) := by
  classical
  set V3 : Finset V := Finset.univ.filter (fun v : V => 3 ≤ G.degree v)
  have hD_split : ∑ v ∈ D, (G.degree v - 1) =
      (D.filter (fun v => G.degree v = 2)).card +
      ∑ v ∈ D.filter (fun v => 3 ≤ G.degree v), (G.degree v - 1) := by
    have hdisj : Disjoint (D.filter (fun v => G.degree v = 2))
        (D.filter (fun v => 3 ≤ G.degree v)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : D = D.filter (fun v => G.degree v = 2) ∪ D.filter (fun v => 3 ≤ G.degree v) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        have := hmin2 v
        by_cases h2 : G.degree v = 2
        · exact Or.inl ⟨hv, h2⟩
        · exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj]
    congr 1
    calc ∑ v ∈ D.filter (fun v => G.degree v = 2), (G.degree v - 1)
        = ∑ _v ∈ D.filter (fun v => G.degree v = 2), 1 :=
          Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      _ = (D.filter (fun v => G.degree v = 2)).card := by simp
  have hV2 := two_mul_card_D_deg2_le_sum_deg_V3 G hmin2 hno_iso hD hmin
  have hDV3_le : ∑ v ∈ D.filter (fun v => 3 ≤ G.degree v), (G.degree v - 1) ≤
      ∑ v ∈ V3, (G.degree v - 1) :=
    Finset.sum_le_sum_of_subset fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  have hV3_deg : ∑ v ∈ V3, G.degree v ≤ 3 * ∑ v ∈ V3, (G.degree v - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have h3 : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    omega
  have hV3_deg1 : ∑ v ∈ V3, (G.degree v - 1) ≤ 2 * ∑ v ∈ V3, (G.degree v - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have h3 : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    omega
  have hV3_eq_all : ∑ v ∈ V3, (G.degree v - 2) = ∑ v : V, (G.degree v - 2) := by
    refine Finset.sum_subset (Finset.subset_univ V3) fun v _ hvNot => ?_
    have : ¬ (3 ≤ G.degree v) := fun h => hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hmin2 v
    omega
  have hlow := sum_deg_sub_two_le_two_mul_fvs G hmin2 hF
  change 2 * (D.filter (fun v => G.degree v = 2)).card ≤ ∑ v ∈ V3, G.degree v at hV2
  omega

/-- On an isolated cycle component `C` (nonempty, closed under adjacency, every vertex of degree
`2`), every FVS intersects `C` and every minimal FVS intersects `C` in at most `1` vertex. -/
theorem fvs_isolated_cycle_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset V} (hCne : C.Nonempty)
    (hC_conn : ∀ u (hu : u ∈ C), ∀ w (hw : w ∈ C), (G.induce (C : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩)
    (hC_closed : ∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C)
    (hC_deg2 : ∀ u ∈ C, G.degree u = 2)
    {D F : Finset V}
    (hD : G.IsFeedbackVertexSet (D : Set V))
    (hmin : ∀ u ∈ D, ¬ G.IsFeedbackVertexSet ((D.erase u : Finset V) : Set V))
    (hF : G.IsFeedbackVertexSet (F : Set V)) :
    (D ∩ C).card ≤ 1 ∧ 1 ≤ (F ∩ C).card := by
  classical
  constructor
  · rw [Finset.card_le_one]
    intro u hu w hw
    by_contra huw
    obtain ⟨huD, huC⟩ := Finset.mem_inter.mp hu
    obtain ⟨hwD, hwC⟩ := Finset.mem_inter.mp hw
    have hnot : ¬ G.IsFeedbackVertexSet ((D.erase u : Finset V) : Set V) := hmin u huD
    rw [isFeedbackVertexSet_iff] at hnot
    apply hnot
    -- Show `G.induce (D.erase u)ᶜ` is acyclic using `isSubgraphDegenerate_one_iff_isAcyclic`
    rw [← isSubgraphDegenerate_one_iff_isAcyclic, isSubgraphDegenerate_iff]
    intro S hSfin hSne
    -- Split: either `S` has a vertex outside `C` or `S ⊆ C \ {w}`!
    by_cases hS_C : ∃ x ∈ S, x.1 ∉ C
    · -- Consider `S' := S ∩ { x | x.1 ∉ C }`: this lives inside `G - D` since `u ∈ C`!
      let S' : Set { v : V // v ∉ D.erase u } := { x ∈ S | x.1 ∉ C }
      have hS'ne : S'.Nonempty := hS_C
      have hS'fin : S'.Finite := hSfin.subset (fun _ hx => hx.1)
      have hacycD := (isFeedbackVertexSet_iff.mp hD).isSubgraphDegenerate_one
      let T : Set { v : V // v ∉ D } :=
        { y : { v : V // v ∉ D } | ∃ x ∈ S', x.1 = y.1 }
      have hTfin : T.Finite := Set.toFinite T
      have hTne : T.Nonempty := by
        obtain ⟨x, hxS, hxNotC⟩ := hS'ne
        have hxNotD : x.1 ∉ D := fun hxD => by
          by_cases hxu : x.1 = u
          · rw [hxu] at hxNotC; exact hxNotC huC
          · exact x.2 (Finset.mem_erase.mpr ⟨hxu, hxD⟩)
        exact ⟨⟨x.1, hxNotD⟩, x, ⟨hxS, hxNotC⟩, rfl⟩
      obtain ⟨y, ⟨x, ⟨hxS, hxNotC⟩, hxy⟩, hydeg⟩ :=
        (isSubgraphDegenerate_iff.mp hacycD) T hTfin hTne
      refine ⟨x, hxS, ?_⟩
      -- Clean injection `{ z ∈ S | G.Adj x.1 z.1 } ↪ { z ∈ T | G.Adj y.1 z.1 }`
      have hcard_le : { z ∈ S | (G.induce ((D.erase u : Finset V) : Set V)ᶜ).Adj x z }.ncard ≤
          { z ∈ T | (G.induce (D : Set V)ᶜ).Adj y z }.ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        refine Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)
        obtain ⟨z, ⟨hzS, hadj⟩, rfl⟩ := hv
        have hzNotC : z.1 ∉ C := fun hzC => hxNotC (hC_closed z.1 hzC x.1 hadj.symm)
        have hzNotD : z.1 ∉ D := fun hzD => by
          by_cases hzu : z.1 = u
          · rw [hzu] at hzNotC; exact hzNotC huC
          · exact z.2 (Finset.mem_erase.mpr ⟨hzu, hzD⟩)
        refine ⟨⟨z.1, hzNotD⟩, ⟨⟨z, ⟨hzS, hzNotC⟩, rfl⟩, ?_⟩, rfl⟩
        change G.Adj y.1 z.1
        rw [← hxy]; exact hadj
      exact hcard_le.trans hydeg
    · -- All vertices of `S` lie in `C \ {w}`! Pick `x ∈ S` at minimum `G[C]`-distance to `w`!
      push Not at hS_C
      have hS_sub : ∀ x ∈ S, x.1 ∈ C ∧ x.1 ≠ w := fun x hx =>
        ⟨hS_C x hx, fun hxw => x.2 (hxw ▸ Finset.mem_erase.mpr ⟨Ne.symm huw, hwD⟩)⟩
      -- Pick `x ∈ S` minimizing `(G.induce C).dist ⟨x.1, _⟩ ⟨w, hwC⟩`
      let Sf : Finset { v : V // v ∉ D.erase u } := hSfin.toFinset
      have hSf_ne : Sf.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
      let distW (x : { v : V // v ∉ D.erase u }) : ℕ :=
        if hx : x.1 ∈ C then (G.induce (C : Set V)).dist ⟨x.1, hx⟩ ⟨w, hwC⟩ else 0
      obtain ⟨x, hxSf, hxMin⟩ := Sf.exists_min_image distW hSf_ne
      have hxS : x ∈ S := (Set.Finite.mem_toFinset hSfin).mp hxSf
      obtain ⟨hxC, hxne⟩ := hS_sub x hxS
      have hreach : (G.induce (C : Set V)).Reachable ⟨x.1, hxC⟩ ⟨w, hwC⟩ := hC_conn x.1 hxC w hwC
      obtain ⟨wk, hwk_len⟩ := hreach.exists_walk_length_eq_dist
      cases wk with
      | nil => exact (hxne rfl).elim
      | @cons _ b _ hadj tail =>
        -- `b.1` is adjacent to `x.1` in `G` and `b.1 ∉ Subtype.val '' S` (by minimality)
        have hb_notS : ∀ z ∈ S, z.1 ≠ b.1 := by
          intro z hzS hzb
          have hzSf : z ∈ Sf := (Set.Finite.mem_toFinset hSfin).mpr hzS
          have hle := hxMin z hzSf
          have hzC : z.1 ∈ C := (hS_sub z hzS).1
          have hd_z : (G.induce (C : Set V)).dist ⟨z.1, hzC⟩ ⟨w, hwC⟩ ≤ tail.length := by
            have hzeq : (⟨z.1, hzC⟩ : { v : V // v ∈ (C : Set V) }) = b := Subtype.ext hzb
            rw [hzeq]
            exact SimpleGraph.dist_le tail
          have hdx : distW x = tail.length + 1 := by
            simp only [distW, hxC, ↓reduceDIte, ← hwk_len]
            rfl
          have hdz : distW z = (G.induce (C : Set V)).dist ⟨z.1, hzC⟩ ⟨w, hwC⟩ := by
            simp only [distW, hzC, ↓reduceDIte]
          omega
        -- Since `G.degree x.1 = 2` and `b.1 ∈ G.neighborFinset x.1` is NOT in `S`, `x` has `≤ 1`
        -- neighbor in `S`!
        refine ⟨x, hxS, ?_⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        have hsub : Subtype.val ''
            { z ∈ S | (G.induce ((D.erase u : Finset V) : Set V)ᶜ).Adj x z } ⊆
            ((G.neighborFinset x.1).erase b.1 : Set V) := by
          rintro v ⟨z, ⟨hzS, hadj'⟩, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_erase, mem_neighborFinset]
          exact ⟨hb_notS z hzS, hadj'⟩
        calc (Subtype.val '' { z ∈ S | (G.induce ((D.erase u : Finset V) : Set V)ᶜ).Adj x z }).ncard
            ≤ (((G.neighborFinset x.1).erase b.1 : Finset V) : Set V).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ((G.neighborFinset x.1).erase b.1).card := Set.ncard_coe_finset _
          _ = (G.neighborFinset x.1).card - 1 :=
              Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x.1 b.1).mpr hadj)
          _ = 1 := by rw [G.card_neighborFinset_eq_degree, hC_deg2 x.1 hxC]
  · -- `1 ≤ (F ∩ C).card`: otherwise `C ⊆ Fᶜ`, contradicting acyclicity of `G - F`!
    by_contra h0
    have hempty : F ∩ C = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdisj : ∀ v ∈ C, v ∉ F := fun v hvC hvF => by
      have : v ∈ F ∩ C := Finset.mem_inter.mpr ⟨hvF, hvC⟩
      rw [hempty] at this; exact Finset.notMem_empty v this
    have hacycF := (isFeedbackVertexSet_iff.mp hF).isSubgraphDegenerate_one
    let S : Set { v : V // v ∉ F } := { y | y.1 ∈ C }
    have hSne : S.Nonempty := by
      obtain ⟨v, hvC⟩ := hCne
      exact ⟨⟨v, hdisj v hvC⟩, hvC⟩
    obtain ⟨y, hyC, hydeg⟩ := (isSubgraphDegenerate_iff.mp hacycF) S (Set.toFinite _) hSne
    have heq : Subtype.val '' { z ∈ S | (G.induce (F : Set V)ᶜ).Adj y z } =
        (G.neighborFinset y.1 : Set V) := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_neighborFinset, S]
      constructor
      · rintro ⟨z, ⟨_, hadj⟩, rfl⟩; exact hadj
      · intro hadj
        have hvC : v ∈ C := hC_closed y.1 hyC v hadj
        exact ⟨⟨v, hdisj v hvC⟩, ⟨hvC, hadj⟩, rfl⟩
    have hcard2 : { z ∈ S | (G.induce (F : Set V)ᶜ).Adj y z }.ncard = 2 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq, Set.ncard_coe_finset,
        G.card_neighborFinset_eq_degree, hC_deg2 y.1 hyC]
    change { z ∈ S | (G.induce (F : Set V)ᶜ).Adj y z }.ncard ≤ 1 at hydeg
    omega

/-! ### Polynomial-time leaf stripping, acyclicity, and isolated-cycle detection -/

/-- One pass of leaf stripping on an active vertex subset `vs`: keeps vertices with at least `2`
neighbors in `vs`. -/
def stripLeavesOnce (G : Graph) (vs : List ℕ) : List ℕ :=
  vs.filter (fun v => decide (2 ≤ (vs.filter (fun w => G.adjBool v w)).length))

/-- Iteratively strip all degree-`≤ 1` vertices starting from `vs` (for `n` steps). -/
def coreVertsFrom (G : Graph) (vs : List ℕ) : List ℕ :=
  (stripLeavesOnce G)^[vs.length] vs

/-- The 2-core vertex list of `G` obtained by exhaustive leaf stripping. -/
def coreVerts (G : Graph) : List ℕ :=
  coreVertsFrom G G.distinctVertices

/-- Polynomial-time acyclicity test: `G` is acyclic iff its 2-core is empty. -/
def isAcyclicBool (G : Graph) : Bool :=
  (coreVerts G).isEmpty

/-- `stripLeavesOnce` produces a sublist of `vs`. -/
theorem stripLeavesOnce_sublist (G : Graph) (vs : List ℕ) :
    List.Sublist (stripLeavesOnce G vs) vs :=
  List.filter_sublist

/-- Fixed point lemma: iterating a sublist-shrinking function `vs.length` times reaches a fixed
point. -/
private theorem sublist_iter_fixpoint {f : List ℕ → List ℕ}
    (hsub : ∀ l, List.Sublist (f l) l) (l : List ℕ) :
    f (f^[l.length] l) = f^[l.length] l := by
  have haux : ∀ (m : ℕ) (xs : List ℕ), xs.length ≤ m → f (f^[m] xs) = f^[m] xs := by
    intro m
    induction m with
    | zero =>
      intro xs hlen
      have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simpa using List.sublist_nil.mp (hsub [])
    | succ m ih =>
      intro xs hlen
      by_cases heq : f xs = xs
      · have hfix : ∀ t, f^[t] xs = xs := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, heq]
        rw [hfix (m + 1), heq]
      · have hlt : (f xs).length < xs.length := by
          have hle := (hsub xs).length_le
          by_contra hge
          have hlen_eq : (f xs).length = xs.length := by omega
          exact heq ((hsub xs).eq_of_length hlen_eq)
        rw [Function.iterate_succ_apply]
        exact ih (f xs) (by omega)
  exact haux l.length l le_rfl

/-- `coreVertsFrom G vs` is a sublist of `vs` and a fixed point of `stripLeavesOnce G`. -/
theorem coreVertsFrom_sublist_fixpoint (G : Graph) (vs : List ℕ) :
    List.Sublist (coreVertsFrom G vs) vs ∧
      stripLeavesOnce G (coreVertsFrom G vs) = coreVertsFrom G vs := by
  have hsub : ∀ t, List.Sublist ((stripLeavesOnce G)^[t] vs) vs := by
    intro t; induction t with
    | zero => exact List.Sublist.refl _
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (stripLeavesOnce_sublist G _).trans ih
  exact ⟨hsub vs.length, sublist_iter_fixpoint (stripLeavesOnce_sublist G) vs⟩

/-- Every vertex in `coreVertsFrom G vs` has at least `2` neighbors in `coreVertsFrom G vs`. -/
theorem coreVertsFrom_deg_ge_two {G : Graph} {vs : List ℕ} {v : ℕ}
    (hv : v ∈ coreVertsFrom G vs) :
    2 ≤ ((coreVertsFrom G vs).filter (fun w => G.adjBool v w)).length := by
  have hfix := (coreVertsFrom_sublist_fixpoint G vs).2
  rw [← hfix] at hv
  have h := (List.mem_filter.mp hv).2
  simpa using h

/-- `coreVerts G` is duplicate-free and contained in `G.vertices`. -/
theorem coreVerts_basic (G : Graph) :
    (coreVerts G).Nodup ∧ (∀ v ∈ coreVerts G, v ∈ G.vertices) := by
  have hsub := (coreVertsFrom_sublist_fixpoint G G.distinctVertices).1
  exact ⟨(Graph.nodup_distinctVertices G).sublist hsub,
    fun v hv => Graph.mem_distinctVertices.mp (hsub.subset hv)⟩

/-- No cycle of `G` can contain any vertex stripped during `stripLeavesOnce`: if `S ⊆ G.vertices`
is closed under having degree `≥ 2` in `S`, then `S ⊆ coreVerts G`. -/
theorem subset_coreVerts_of_deg_ge_two {G : Graph} {S : Finset ℕ}
    (hSG : ∀ v ∈ S, v ∈ G.vertices)
    (hSdeg : ∀ v ∈ S, 2 ≤ (S.filter (fun w => G.adjBool v w)).card) :
    ∀ v ∈ S, v ∈ coreVerts G := by
  have hstep : ∀ t, ∀ v ∈ S, v ∈ (stripLeavesOnce G)^[t] G.distinctVertices := by
    intro t
    induction t with
    | zero =>
      intro v hv
      exact Graph.mem_distinctVertices.mpr (hSG v hv)
    | succ t ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      refine List.mem_filter.mpr ⟨ih v hv, ?_⟩
      simp only [decide_eq_true_eq]
      have hnd : ((stripLeavesOnce G)^[t] G.distinctVertices).Nodup := by
        have hsub : ∀ k, List.Sublist ((stripLeavesOnce G)^[k] G.distinctVertices)
            G.distinctVertices := by
          intro k; induction k with
          | zero => exact List.Sublist.refl _
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact (stripLeavesOnce_sublist G _).trans ihk
        exact (Graph.nodup_distinctVertices G).sublist (hsub t)
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      refine (hSdeg v hv).trans (Finset.card_le_card fun w hw => ?_)
      obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ih w hwS, hadj⟩)
  exact hstep G.distinctVertices.length

/-- Exact specification of `isAcyclicBool`: `isAcyclicBool G = true ↔ G.induced.IsAcyclic`. -/
theorem isAcyclicBool_eq_true_iff (G : Graph) :
    isAcyclicBool G = true ↔ G.induced.IsAcyclic := by
  classical
  unfold isAcyclicBool
  rw [List.isEmpty_iff]
  constructor
  · intro hnil
    -- Prove every nonempty `S ⊆ G.vertices` has a vertex of degree `≤ 1` in `S`
    rw [← isSubgraphDegenerate_one_iff_isAcyclic, isSubgraphDegenerate_iff]
    intro S hSfin hSne
    by_contra hno
    push Not at hno
    let Sf : Finset ℕ := (hSfin.toFinset).image Subtype.val
    have hSG : ∀ v ∈ Sf, v ∈ G.vertices := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact x.2
    have hSdeg : ∀ v ∈ Sf, 2 ≤ (Sf.filter (fun w => G.adjBool v w)).card := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hxS : x ∈ S := (Set.Finite.mem_toFinset hSfin).mp hx
      have hgt := hno x hxS
      have himg : Subtype.val '' { w ∈ S | G.induced.Adj x w } =
          ((Sf.filter (fun w => G.adjBool x.1 w) : Finset ℕ) : Set ℕ) := by
        ext u
        simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Sf,
          Finset.mem_image, Set.Finite.mem_toFinset, Graph.adjBool_eq_true_iff]
        constructor
        · rintro ⟨w, ⟨hwS, hadj⟩, rfl⟩
          exact ⟨⟨w, hwS, rfl⟩, hadj⟩
        · rintro ⟨⟨w, hwS, rfl⟩, hadj⟩
          exact ⟨w, ⟨hwS, hadj⟩, rfl⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset] at hgt
      omega
    obtain ⟨x, hxS⟩ := hSne
    have hxSf : x.1 ∈ Sf := Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset hSfin).mpr hxS, rfl⟩
    have hmem := subset_coreVerts_of_deg_ge_two hSG hSdeg x.1 hxSf
    rw [hnil] at hmem
    cases hmem
  · intro hacyc
    by_contra hne
    obtain ⟨hnd, hmem⟩ := coreVerts_basic G
    let S : Set { u // u ∈ G.vertices } := { x | x.1 ∈ coreVerts G }
    have hSne : S.Nonempty := by
      obtain ⟨v, _, hv⟩ := List.exists_cons_of_ne_nil hne
      have hv_in : v ∈ coreVerts G := by rw [hv]; exact List.mem_cons_self ..
      exact ⟨⟨v, hmem v hv_in⟩, hv_in⟩
    obtain ⟨x, hxS, hxdeg⟩ :=
      (isSubgraphDegenerate_iff.mp hacyc.isSubgraphDegenerate_one) S (Set.toFinite _) hSne
    have himg : Subtype.val '' { w ∈ S | G.induced.Adj x w } =
        (((coreVerts G).filter (fun w => G.adjBool x.1 w)).toFinset : Set ℕ) := by
      ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
        List.mem_filter, Graph.adjBool_eq_true_iff, S]
      constructor
      · rintro ⟨w, ⟨hwC, hadj⟩, rfl⟩; exact ⟨hwC, hadj⟩
      · rintro ⟨huC, hadj⟩; exact ⟨⟨u, hmem u huC⟩, ⟨huC, hadj⟩, rfl⟩
    have hcard : { w ∈ S | G.induced.Adj x w }.ncard =
        ((coreVerts G).filter (fun w => G.adjBool x.1 w)).length := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup (hnd.filter _)]
    have hge2 : 2 ≤ ((coreVerts G).filter (fun w => G.adjBool x.1 w)).length :=
      coreVertsFrom_deg_ge_two hxS
    change { w ∈ S | G.induced.Adj x w }.ncard ≤ 1 at hxdeg
    omega

/-- Any FVS of `G[coreVerts G]` is also an FVS of `G` (since vertices outside `coreVerts G` cannot
participate in any cycle). -/
theorem isAcyclic_deleteVerts_iff_core (G : Graph) (D : List ℕ) :
    (deleteVerts G D).induced.IsAcyclic ↔
    (deleteVerts (deleteVerts G (G.distinctVertices.filter (fun v => !(coreVerts G).any (· == v))))
      D).induced.IsAcyclic := by
  classical
  set out := G.distinctVertices.filter (fun v => !(coreVerts G).any (· == v))
  set coreG := deleteVerts G out
  have hcore_mem : ∀ v, v ∈ coreG.vertices ↔ v ∈ coreVerts G := by
    intro v
    simp only [coreG, mem_deleteVerts_vertices, out, List.mem_filter, Graph.mem_distinctVertices,
      Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    constructor
    · rintro ⟨hvG, hnot⟩
      by_contra hvC
      exact hnot ⟨hvG, fun w hw hwv => hvC (hwv ▸ hw)⟩
    · intro hvC
      exact ⟨(coreVerts_basic G).2 v hvC, fun h => h.2 v hvC rfl⟩
  constructor
  · intro hacyc
    -- `deleteVerts coreG D` embeds into `deleteVerts G D`
    let f : (deleteVerts coreG D).induced ↪g (deleteVerts G D).induced :=
      { toFun := fun x => ⟨x.1, by
          obtain ⟨hxC, hxNotD⟩ := mem_deleteVerts_vertices.mp x.2
          exact mem_deleteVerts_vertices.mpr ⟨(coreVerts_basic G).2 x.1 ((hcore_mem x.1).mp hxC),
            hxNotD⟩⟩
        inj' := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : { v // v ∈ (deleteVerts G D).vertices } → ℕ) h)
        map_rel_iff' := by
          intro a b
          simp only [coreG, deleteVerts_induced_adj_iff]
          rfl }
    intro v p hp
    exact hacyc (p.map f.toHom) (hp.map f.injective)
  · intro hacyc
    -- Suppose `deleteVerts G D` is not acyclic -> its 2-core is nonempty -> subset of `coreVerts G`
    rw [← isAcyclicBool_eq_true_iff] at hacyc ⊢
    unfold isAcyclicBool at hacyc ⊢
    rw [List.isEmpty_iff] at hacyc ⊢
    by_contra hne
    set C := coreVerts (deleteVerts G D)
    obtain ⟨hCnd, hCmem⟩ := coreVerts_basic (deleteVerts G D)
    have hCG : ∀ v ∈ C.toFinset, v ∈ G.vertices := fun v hv =>
      (mem_deleteVerts_vertices.mp (hCmem v (List.mem_toFinset.mp hv))).1
    have hCdeg : ∀ v ∈ C.toFinset, 2 ≤ (C.toFinset.filter (fun w => G.adjBool v w)).card := by
      intro v hv
      have hvC : v ∈ C := List.mem_toFinset.mp hv
      have hge := coreVertsFrom_deg_ge_two hvC
      have heq : (C.filter (fun w => (deleteVerts G D).adjBool v w)).toFinset =
          C.toFinset.filter (fun w => G.adjBool v w) := by
        ext w
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Graph.adjBool_eq_true_iff]
        constructor
        · rintro ⟨hwC, hadj⟩
          exact ⟨hwC, (deleteVerts_induced_adj_iff G D ⟨v, hCmem v hvC⟩ ⟨w, hCmem w hwC⟩).mp hadj⟩
        · rintro ⟨hwC, hadj⟩
          exact ⟨hwC, (deleteVerts_induced_adj_iff G D ⟨v, hCmem v hvC⟩ ⟨w, hCmem w hwC⟩).mpr hadj⟩
      rw [← heq, List.toFinset_card_of_nodup (hCnd.filter _)]
      exact hge
    have hC_in_core : ∀ v ∈ C, v ∈ coreVerts G := fun v hv =>
      subset_coreVerts_of_deg_ge_two hCG hCdeg v (List.mem_toFinset.mpr hv)
    -- Therefore `C ⊆ (deleteVerts coreG D).vertices` with degree `≥ 2`, so `C ⊆ coreVerts (...)`!
    have hC_in_coreD : ∀ v ∈ C.toFinset, v ∈ (deleteVerts coreG D).vertices := fun v hv => by
      have hvC : v ∈ C := List.mem_toFinset.mp hv
      exact mem_deleteVerts_vertices.mpr
        ⟨(hcore_mem v).mpr (hC_in_core v hvC), (mem_deleteVerts_vertices.mp (hCmem v hvC)).2⟩
    have hC_deg_coreD : ∀ v ∈ C.toFinset,
        2 ≤ (C.toFinset.filter (fun w => (deleteVerts coreG D).adjBool v w)).card := by
      intro v hv
      have hvC : v ∈ C := List.mem_toFinset.mp hv
      refine (hCdeg v hv).trans (Finset.card_le_card fun w hw => ?_)
      obtain ⟨hwC, hadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hwC, ?_⟩
      rw [Graph.adjBool_eq_true_iff] at hadj ⊢
      exact (deleteVerts_induced_adj_iff coreG D ⟨v, hC_in_coreD v hv⟩
        ⟨w, hC_in_coreD w hwC⟩).mpr
        ((deleteVerts_induced_adj_iff G out ⟨v, (hcore_mem v).mpr (hC_in_core v hvC)⟩
          ⟨w, (hcore_mem w).mpr (hC_in_core w (List.mem_toFinset.mp hwC))⟩).mpr hadj)
    obtain ⟨v, _, hv⟩ := List.exists_cons_of_ne_nil hne
    have hvC : v ∈ C := by rw [hv]; exact List.mem_cons_self ..
    have hmem := subset_coreVerts_of_deg_ge_two hC_in_coreD hC_deg_coreD v
      (List.mem_toFinset.mpr hvC)
    rw [hacyc] at hmem
    cases hmem

/-- Restrict a graph `G` to its 2-core by deleting all vertices outside `coreVerts G`. -/
def restrictToCore (G : Graph) : Graph :=
  deleteVerts G (G.distinctVertices.filter (fun v => !(coreVerts G).any (· == v)))

/-- Every vertex of `restrictToCore G` is in `coreVerts G` and has degree at least `2`. -/
theorem restrictToCore_vertices_iff (G : Graph) (v : ℕ) :
    v ∈ (restrictToCore G).vertices ↔ v ∈ coreVerts G := by
  simp only [restrictToCore, mem_deleteVerts_vertices, List.mem_filter,
    Graph.mem_distinctVertices, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  constructor
  · rintro ⟨hvG, hnot⟩
    by_contra hvC
    exact hnot ⟨hvG, fun w hw hwv => hvC (hwv ▸ hw)⟩
  · intro hvC
    exact ⟨(coreVerts_basic G).2 v hvC, fun h => h.2 v hvC rfl⟩

/-- Every vertex of `(restrictToCore G).induced` has degree at least `2`. -/
theorem restrictToCore_degree_ge_two (G : Graph) (v : { u // u ∈ (restrictToCore G).vertices }) :
    2 ≤ (restrictToCore G).induced.degree v := by
  classical
  have hvC : v.1 ∈ coreVerts G := (restrictToCore_vertices_iff G v.1).mp v.2
  have hge := coreVertsFrom_deg_ge_two hvC
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have himg : ((restrictToCore G).induced.neighborFinset v).image Subtype.val =
      ((coreVerts G).filter (fun w => G.adjBool v.1 w)).toFinset := by
    ext w
    simp only [Finset.mem_image, mem_neighborFinset, List.mem_toFinset, List.mem_filter,
      Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨u, hadj, rfl⟩
      exact ⟨(restrictToCore_vertices_iff G u.1).mp u.2,
        (deleteVerts_induced_adj_iff G _ v u).mp hadj⟩
    · rintro ⟨hwC, hadj⟩
      refine ⟨⟨w, (restrictToCore_vertices_iff G w).mpr hwC⟩, ?_, rfl⟩
      exact (deleteVerts_induced_adj_iff G _ v ⟨w, (restrictToCore_vertices_iff G w).mpr hwC⟩).mpr
        hadj
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
    List.toFinset_card_of_nodup ((coreVerts_basic G).1.filter _)]
  exact hge

/-! ### Connected-component BFS and isolated-cycle detection -/

/-- One BFS expansion step inside `G.distinctVertices`. -/
def bfsStep (G : Graph) (R : List ℕ) : List ℕ :=
  G.distinctVertices.filter (fun u => R.any (· == u) || R.any (fun r => G.adjBool r u))

/-- Connected component of `v₀` in `G` (as a duplicate-free sublist of `G.distinctVertices`). -/
def compOf (G : Graph) (v₀ : ℕ) : List ℕ :=
  (bfsStep G)^[G.distinctVertices.length] [v₀]

/-- Test whether a vertex `v₀` of `G` belongs to an isolated cycle component (every vertex in its
component has degree exactly `2` in `G`). -/
def isIsoCycleComp (G : Graph) (v₀ : ℕ) : Bool :=
  let C := compOf G v₀
  !C.isEmpty && C.all (fun u => (G.distinctVertices.filter (fun w => G.adjBool u w)).length == 2)

/-- Find an isolated cycle component in `G` (returning the component vertex list, or `none` if
every component contains a vertex of degree `≠ 2`). -/
def findIsoCycle (G : Graph) : Option (List ℕ) :=
  match G.distinctVertices.find? (fun v => isIsoCycleComp G v) with
  | none => none
  | some v₀ => some (compOf G v₀)

/-- `compOf G v₀` captures exact reachability from `v₀` in `G.induced`. -/
theorem compOf_spec {G : Graph} {v₀ : ℕ} (hv₀ : v₀ ∈ G.vertices) :
    (compOf G v₀).Nodup ∧ (∀ v ∈ compOf G v₀, v ∈ G.vertices) ∧
    (∀ u : { w // w ∈ G.vertices }, u.1 ∈ compOf G v₀ ↔ G.induced.Reachable ⟨v₀, hv₀⟩ u) := by
  have hsub_t : ∀ t ≥ 1, ((bfsStep G)^[t] [v₀]).Nodup ∧
      (∀ v ∈ (bfsStep G)^[t] [v₀], v ∈ G.vertices) := by
    intro t ht
    cases t with
    | zero => omega
    | succ t' =>
      rw [Function.iterate_succ_apply']
      exact ⟨(Graph.nodup_distinctVertices G).filter _,
        fun v hv => Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1⟩
  have hmono : ∀ t, ∀ u ∈ (bfsStep G)^[t] [v₀], u ∈ G.vertices →
      u ∈ (bfsStep G)^[t + 1] [v₀] := by
    intro t u hu huG
    rw [Function.iterate_succ_apply']
    refine List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr huG, ?_⟩
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact Or.inl ⟨u, hu, rfl⟩
  have hstep_adj : ∀ t (u w : { x // x ∈ G.vertices }),
      u.1 ∈ (bfsStep G)^[t] [v₀] → G.induced.Adj u w → w.1 ∈ (bfsStep G)^[t + 1] [v₀] := by
    intro t u w hu hadj
    rw [Function.iterate_succ_apply']
    refine List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr w.2, ?_⟩
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨u.1, hu, (Graph.adjBool_eq_true_iff G u.1 w.1).mpr hadj⟩
  have hsound : ∀ t (u : { x // x ∈ G.vertices }),
      u.1 ∈ (bfsStep G)^[t] [v₀] → G.induced.Reachable ⟨v₀, hv₀⟩ u := by
    intro t
    induction t with
    | zero =>
      intro u hu
      have heq : u.1 = v₀ := List.mem_singleton.mp hu
      have : u = ⟨v₀, hv₀⟩ := Subtype.ext heq
      rw [this]
    | succ t ih =>
      intro u hu
      rw [Function.iterate_succ_apply'] at hu
      obtain ⟨_, hor⟩ := List.mem_filter.mp hu
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hor
      rcases hor with ⟨r, hr, rfl⟩ | ⟨r, hr, hadj⟩
      · exact ih u hr
      · have hrG : r ∈ G.vertices := by
          cases t with
          | zero => rw [List.mem_singleton.mp hr]; exact hv₀
          | succ t' => exact (hsub_t (t' + 1) (by omega)).2 r hr
        have hadjG : G.induced.Adj ⟨r, hrG⟩ u := (Graph.adjBool_eq_true_iff G r u.1).mp hadj
        exact (ih ⟨r, hrG⟩ hr).trans hadjG.reachable
  -- Clean reachability induction on walk length
  have hreach_mem : ∀ (u : { x // x ∈ G.vertices }),
      G.induced.Reachable ⟨v₀, hv₀⟩ u → u.1 ∈ compOf G v₀ := by
    have haux : ∀ (k : ℕ) (u : { x // x ∈ G.vertices }),
        (∃ wk : G.induced.Walk ⟨v₀, hv₀⟩ u, wk.length = k) →
        u.1 ∈ (bfsStep G)^[k] [v₀] := by
      intro k
      induction k with
      | zero =>
        rintro u ⟨wk, hlen⟩
        cases wk with
        | nil => exact List.mem_cons_self ..
        | cons _ _ => simp at hlen
      | succ k ih =>
        rintro u ⟨wk, hlen⟩
        set wk' := wk.reverse
        cases hrev : wk' with
        | nil =>
          have : wk.length = 0 := by
            have h1 : wk.length = wk'.length := (Walk.length_reverse wk).symm
            rw [h1, hrev]; rfl
          omega
        | @cons _ p _ hadj tail =>
          have hp_len : tail.reverse.length = k := by
            have h1 : wk.length = wk'.length := (Walk.length_reverse wk).symm
            rw [hrev] at h1
            simp only [Walk.length_cons, Walk.length_reverse] at h1 ⊢
            omega
          have hp_mem := ih p ⟨tail.reverse, hp_len⟩
          exact hstep_adj k p u hp_mem hadj.symm
    intro u hreach
    obtain ⟨wk⟩ := hreach
    let p := wk.toPath
    have hplen : p.1.length < G.distinctVertices.length := by
      have hnd := p.2.support_nodup
      have hlen_sup : p.1.support.length = p.1.length + 1 := Walk.length_support p.1
      have hsub : (p.1.support.map Subtype.val).toFinset ⊆ G.distinctVertices.toFinset := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr x.2)
      have hnd_m : (p.1.support.map Subtype.val).Nodup :=
        hnd.map Subtype.val_injective
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd_m, List.length_map,
        List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G)] at hc
      omega
    have hbase := haux p.1.length u ⟨p.1, rfl⟩
    have hup : ∀ m, u.1 ∈ (bfsStep G)^[p.1.length + m] [v₀] := by
      intro m; induction m with
      | zero => simpa using hbase
      | succ m ihm => rw [← Nat.add_assoc]; exact hmono _ u.1 ihm u.2
    have heq :
        p.1.length + (G.distinctVertices.length - p.1.length) = G.distinctVertices.length := by
      omega
    simpa [compOf, heq] using hup (G.distinctVertices.length - p.1.length)
  have hpos : 1 ≤ G.distinctVertices.length := by
    have : v₀ ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv₀
    exact List.length_pos_of_mem this
  obtain ⟨hnd, hmem⟩ := hsub_t G.distinctVertices.length hpos
  exact ⟨hnd, hmem, fun u => ⟨hsound G.distinctVertices.length u, hreach_mem u⟩⟩

/-! ### Integer-weight local-ratio 7-approximation `fvsApprox` -/

/-- Lookup weight of `v` in an association list `w : List (ℕ × ℕ)` (defaulting to `0`). -/
def lookupW (w : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  match w.find? (fun p => p.1 == v) with
  | none => 0
  | some p => p.2

/-- Degree of vertex `v` in `G` (exact when `v ∈ G.vertices`). -/
def degInGraph (G : Graph) (v : ℕ) : ℕ :=
  (G.distinctVertices.filter (fun u => G.adjBool v u)).length

/-- One forward local-ratio iteration on `(curG, w)`:
1. Restrict to 2-core `C = restrictToCore curG`.
2. If `C` is empty, emit no batch (`(curG, w, [])`).
3. If `findIsoCycle C = some cyc`, subtract `min_{v ∈ cyc} w(v)` on `cyc`, collect zero-weight
   vertices `Z`, delete `Z` from `C`.
4. Otherwise (`δ(C) ≥ 2`, no isolated cycle), pick `u*` minimizing `w(u) / (deg_C(u) - 1)`,
   update `w'(v) := w(v) * (deg(u*) - 1) - w(u*) * (deg(v) - 1)`, collect zero-weight vertices `Z`,
   and delete `Z` from `C`. -/
def fvsForwardStep (state : Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) :
    Graph × List (ℕ × ℕ) × List (Graph × List ℕ) :=
  let curG := restrictToCore state.1
  let w := state.2.1
  let trace := state.2.2
  let vs := curG.distinctVertices
  if vs.isEmpty then (curG, w, trace)
  else
    match findIsoCycle curG with
    | some cyc =>
      let minW := cyc.foldl (fun acc v => min acc (lookupW w v)) (lookupW w (cyc.getD 0 0))
      let w' := vs.map (fun v =>
        (v, if cyc.any (· == v) then lookupW w v - minW else lookupW w v))
      let Z := vs.filter (fun v => lookupW w' v == 0)
      (deleteVerts curG Z, w', (curG, Z) :: trace)
    | none =>
      let u0 := vs.getD 0 0
      let uStar := vs.foldl (fun best v =>
        let wb := lookupW w best
        let db := degInGraph curG best - 1
        let wv := lookupW w v
        let dv := degInGraph curG v - 1
        if wv * db < wb * dv then v else best) u0
      let wu := lookupW w uStar
      let du := degInGraph curG uStar - 1
      let w' := vs.map (fun v => (v, lookupW w v * du - wu * (degInGraph curG v - 1)))
      let Z := vs.filter (fun v => lookupW w' v == 0)
      (deleteVerts curG Z, w', (curG, Z) :: trace)

/-- Prune redundant vertices from `Z` relative to `curG` on top of an already-minimal FVS
`D_sub`. -/
def fvsPruneBatch (curG : Graph) (D_sub Z : List ℕ) : List ℕ :=
  Z.foldl (fun acc z =>
    let rest := acc.filter (fun u => decide (u ≠ z))
    if isAcyclicBool (deleteVerts curG rest) then rest else acc) (D_sub ++ Z)

/-- Full polynomial-time 7-approximation algorithm for Feedback Vertex Set. -/
def fvsApprox (G : Graph) : List ℕ :=
  let n := G.distinctVertices.length
  let w0 := G.distinctVertices.map (fun v => (v, 1))
  let trace := ((fvsForwardStep)^[n] (G, w0, [])).2.2
  trace.foldl (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) []

/-! ### Public equation lemmas for downstream modules -/

theorem stripLeavesOnce_eq (G : Graph) (vs : List ℕ) :
    stripLeavesOnce G vs =
      vs.filter (fun v => decide (2 ≤ (vs.filter (fun w => G.adjBool v w)).length)) := by
  rfl

theorem coreVertsFrom_eq (G : Graph) (vs : List ℕ) :
    coreVertsFrom G vs = (stripLeavesOnce G)^[vs.length] vs := by
  rfl

theorem coreVerts_eq (G : Graph) : coreVerts G = coreVertsFrom G G.distinctVertices := by
  rfl

theorem isAcyclicBool_eq (G : Graph) : isAcyclicBool G = (coreVerts G).isEmpty := by
  rfl

theorem restrictToCore_eq (G : Graph) :
    restrictToCore G =
      deleteVerts G (G.distinctVertices.filter (fun v => !(coreVerts G).any (· == v))) := by
  rfl

theorem bfsStep_eq (G : Graph) (R : List ℕ) :
    bfsStep G R =
      G.distinctVertices.filter (fun u => R.any (· == u) || R.any (fun r => G.adjBool r u)) := by
  rfl

theorem compOf_eq (G : Graph) (v₀ : ℕ) :
    compOf G v₀ = (bfsStep G)^[G.distinctVertices.length] [v₀] := by
  rfl

theorem isIsoCycleComp_eq (G : Graph) (v₀ : ℕ) :
    isIsoCycleComp G v₀ =
      (!(compOf G v₀).isEmpty &&
        (compOf G v₀).all (fun u =>
          (G.distinctVertices.filter (fun w => G.adjBool u w)).length == 2)) := by
  rfl

theorem findIsoCycle_eq (G : Graph) :
    findIsoCycle G =
      match G.distinctVertices.find? (fun v => isIsoCycleComp G v) with
      | none => none
      | some v₀ => some (compOf G v₀) := by
  rfl

theorem lookupW_eq (w : List (ℕ × ℕ)) (v : ℕ) :
    lookupW w v =
      match w.find? (fun p => p.1 == v) with
      | none => 0
      | some p => p.2 := by
  rfl

theorem degInGraph_eq (G : Graph) (v : ℕ) :
    degInGraph G v = (G.distinctVertices.filter (fun u => G.adjBool v u)).length := by
  rfl

theorem fvsForwardStep_eq (state : Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) :
    fvsForwardStep state =
      let curG := restrictToCore state.1
      let w := state.2.1
      let trace := state.2.2
      let vs := curG.distinctVertices
      if vs.isEmpty then (curG, w, trace)
      else
        match findIsoCycle curG with
        | some cyc =>
          let minW := cyc.foldl (fun acc v => min acc (lookupW w v)) (lookupW w (cyc.getD 0 0))
          let w' := vs.map (fun v =>
            (v, if cyc.any (· == v) then lookupW w v - minW else lookupW w v))
          let Z := vs.filter (fun v => lookupW w' v == 0)
          (deleteVerts curG Z, w', (curG, Z) :: trace)
        | none =>
          let u0 := vs.getD 0 0
          let uStar := vs.foldl (fun best v =>
            let wb := lookupW w best
            let db := degInGraph curG best - 1
            let wv := lookupW w v
            let dv := degInGraph curG v - 1
            if wv * db < wb * dv then v else best) u0
          let wu := lookupW w uStar
          let du := degInGraph curG uStar - 1
          let w' := vs.map (fun v => (v, lookupW w v * du - wu * (degInGraph curG v - 1)))
          let Z := vs.filter (fun v => lookupW w' v == 0)
          (deleteVerts curG Z, w', (curG, Z) :: trace) := by
  rfl

theorem fvsPruneBatch_eq (curG : Graph) (D_sub Z : List ℕ) :
    fvsPruneBatch curG D_sub Z =
      Z.foldl (fun acc z =>
        let rest := acc.filter (fun u => decide (u ≠ z))
        if isAcyclicBool (deleteVerts curG rest) then rest else acc) (D_sub ++ Z) := by
  rfl

theorem fvsApprox_eq (G : Graph) :
    fvsApprox G =
      let n := G.distinctVertices.length
      let w0 := G.distinctVertices.map (fun v => (v, 1))
      let trace := ((fvsForwardStep)^[n] (G, w0, [])).2.2
      trace.foldl (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) [] := by
  rfl

end Papers.arxiv_2308_00501
