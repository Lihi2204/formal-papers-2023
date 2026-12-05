module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08892.Defs

import CslibFrontier.Algorithms.Lean.Matroid.Union
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nash–Williams Arboricity and Minimum-Degree Subgraphs (`arXiv:2304.08892`, Section 5.1)

This module formalizes Section 5.1 of Haeupler, Hershkowitz, and Tan, *Parallel Greedy Spanners*
(`arXiv:2304.08892`):

## Main results

* `Papers.«arxiv-2304.08892».arboricity_le_iff_forall_induce_edges_le`: Nash–Williams arboricity
  characterization (`\label{lem:NW}`, `main.tex:640-645`), proved via Edmonds' matroid covering
  theorem (`Cslib.Algorithms.Lean.Matroid.exists_partition_indep_const_iff`).
* `Papers.«arxiv-2304.08892».connected_card_edges_add_one_ge`: Lemma 3 (`\label{lem:arbHelp}`,
  `main.tex:647-649`).
* `Papers.«arxiv-2304.08892».exists_induce_minDeg_ge_half_avg`: Lemma 4 (`\label{lem:minDeg}`,
  `main.tex:653-655`).
* `Papers.«arxiv-2304.08892».exists_induce_minDeg_ge_half_arboricity`: Lemma 2
  (`\label{lem:highMinDeg}`, `main.tex:634-636`).
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-! ### 1. Nash–Williams Characterization (`\label{lem:NW}`) and Arboricity Helpers -/

/-- Every unordered pair `e : Sym2 V` contains at least one element. -/
private lemma sym2_exists_mem (e : Sym2 V) : ∃ x : V, x ∈ e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- Finite type instance on connected components of a graph on a finite vertex type. -/
@[instance_reducible]
private noncomputable def fintypeConnectedComponent [Finite V] (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  exact Fintype.ofFinite _

/-- If `I ⊆ G.edgeSet`, then `SimpleGraph.fromEdgeSet I` has edge set exactly `I`. -/
private lemma edgeSet_fromEdgeSet_of_subset {G : SimpleGraph V} {I : Set (Sym2 V)}
    (hI : I ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet I).edgeSet = I := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun hd ↦ G.not_isDiag_of_mem_edgeSet (hI he) hd⟩⟩

/-- The sum of component vertex counts equals `|V|`. -/
private lemma sum_card_connectedComponent_supp [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, C.supp.ncard = Fintype.card V := by
  classical
  have h1 : ∀ C : G.ConnectedComponent,
      C.supp.ncard = (Finset.univ.filter fun x : V ↦ x ∈ C.supp).card := fun C ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp
  simp_rw [h1]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset G.ConnectedComponent))
    (f := G.connectedComponentMk) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rfl

/-- The sum of component edge counts equals `|E(G)|`. -/
private lemma sum_ncard_edgeSet_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, (G.induce C.supp).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : IsEmpty V
  · have hE0 : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u _ => intro _; exact IsEmpty.false u
    have hC0 : IsEmpty G.ConnectedComponent := ⟨fun C ↦ IsEmpty.false C.nonempty_supp.some⟩
    simp [hE0]
  · rw [not_isEmpty_iff] at hV
    have h1 : ∀ C : G.ConnectedComponent,
        (G.induce C.supp).edgeSet.ncard =
          (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ C.supp).card := fun C ↦ by
      rw [← (G.induce C.supp).coe_edgeFinset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.map_mk]
          refine ⟨he, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact a.2
          · exact b.2
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have ha := he.2 a (Sym2.mem_mk_left a b)
          have hb := he.2 b (Sym2.mem_mk_right a b)
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
    simp_rw [h1]
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    let edgeComp : Sym2 V → G.ConnectedComponent := fun e ↦
      G.connectedComponentMk (Classical.choose (sym2_exists_mem e))
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := G.edgeFinset) (t := (Finset.univ : Finset G.ConnectedComponent))
      (f := edgeComp) (fun _ _ ↦ Finset.mem_univ _)
    rw [hpart]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    congr 1; ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hall_e⟩
      refine ⟨he, ?_⟩
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp
        (hall_e _ (Classical.choose_spec (sym2_exists_mem e)))
    · rintro ⟨he, hce⟩
      refine ⟨he, fun x hx ↦ ?_⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hce]
      have hmem₀ := Classical.choose_spec (sym2_exists_mem e)
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := heG
        dsimp only [edgeComp]
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hmem₀ with h0 | h0
        · rw [h0]
        · rw [h0]; exact SimpleGraph.ConnectedComponent.sound hab.reachable
        · rw [h0]; exact SimpleGraph.ConnectedComponent.sound hab.symm.reachable
        · rw [h0]

/-- In any finite acyclic graph `F`, `|E(F)| + #components(F) = |V|`. -/
private lemma isAcyclic_ncard_edgeSet_add_card_components [Fintype V]
    {F : SimpleGraph V} [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    F.edgeSet.ncard + Fintype.card F.ConnectedComponent = Fintype.card V := by
  classical
  have hcomp_tree : ∀ C : F.ConnectedComponent,
      (F.induce C.supp).edgeSet.ncard + 1 = C.supp.ncard := fun C ↦ by
    have hacyc : C.toSimpleGraph.IsAcyclic := by
      intro v c hc
      let hom : C.toSimpleGraph →g F := ⟨Subtype.val, fun h ↦ h⟩
      have hc' : (c.map hom).IsCycle := hc.map (f := hom) Subtype.val_injective
      exact hF (c.map hom) hc'
    have htree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hacyc⟩
    have hcard : C.toSimpleGraph.edgeFinset.card + 1 = Fintype.card C.supp := htree.card_edgeFinset
    have h1 : (F.induce C.supp).edgeSet.ncard = C.toSimpleGraph.edgeFinset.card := by
      change C.toSimpleGraph.edgeSet.ncard = _
      rw [← C.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h2 : C.supp.ncard = Fintype.card C.supp := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  calc F.edgeSet.ncard + Fintype.card F.ConnectedComponent
      = (∑ C : F.ConnectedComponent, (F.induce C.supp).edgeSet.ncard) +
          ∑ _C : F.ConnectedComponent, (1 : ℕ) := by
        rw [sum_ncard_edgeSet_connectedComponent, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_one]
    _ = ∑ C : F.ConnectedComponent, ((F.induce C.supp).edgeSet.ncard + 1) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ C : F.ConnectedComponent, C.supp.ncard := Finset.sum_congr rfl fun C _ ↦ hcomp_tree C
    _ = Fintype.card V := sum_card_connectedComponent_supp F

/-- A finite acyclic graph on `V` has at most `|V| - 1` edges. -/
private lemma isAcyclic_ncard_edgeSet_le [Fintype V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.edgeSet.ncard ≤ Fintype.card V - 1 := by
  let _ : Fintype F.ConnectedComponent := fintypeConnectedComponent F
  by_cases hV : IsEmpty V
  · have hE0 : F.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u _ => intro _; exact IsEmpty.false u
    simp [hE0]
  · rw [not_isEmpty_iff] at hV
    have hsum := isAcyclic_ncard_edgeSet_add_card_components hF
    have hpos : 1 ≤ Fintype.card F.ConnectedComponent := by
      have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary V)⟩
      exact Fintype.card_pos
    omega

/-- Adding an edge `{u, v}` whose endpoints are not connected in an acyclic graph `F` preserves
acyclicity. -/
private lemma isAcyclic_sup_fromEdgeSet_singleton {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u v : V} (hnot : ¬ F.Reachable u v) :
    (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  classical
  let F' := F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  intro w c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · -- Rotate c so it visits u (or v) and extract a walk in F between u and v.
    have hne_uv : u ≠ v := fun h ↦ hnot (h ▸ SimpleGraph.Reachable.refl u)
    have hF_edge : ∀ e ∈ c.edges, e ≠ s(u, v) → e ∈ F.edgeSet := fun e he hne ↦ by
      have hm := SimpleGraph.Walk.edges_subset_edgeSet c he
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet] at hm
      rcases hm with h1 | h2
      · exact h1
      · exact absurd (Set.mem_singleton_iff.mp h2.1) hne
    -- Split c at the unique occurrence of s(u, v) by induction on a trail containing s(u, v).
    have hreach_of_trail : ∀ {a b : V} (p : F'.Walk a b), p.IsTrail → s(u, v) ∈ p.edges →
        (F.Reachable a u ∧ F.Reachable v b) ∨ (F.Reachable a v ∧ F.Reachable u b) := by
      intro a b p hp hmp
      induction p with
      | nil => simp at hmp
      | @cons a x b hax q ih =>
        have hnodup := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmp
        have hq_trail : q.IsTrail := hp.of_cons
        rcases hmp with heq | hmq
        · -- First edge s(a, x) = s(u, v), so q avoids s(u, v) and lies completely in F!
          have hq_not : s(u, v) ∉ q.edges := by rw [heq]; exact hnodup.1
          have hq_reach : F.Reachable x b := by
            clear ih hnodup hp hax heq hq_trail
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy r ihr =>
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq_not
              have hxyF : F.Adj x y := by
                rcases hxy with h1 | h2
                · exact h1
                · rw [SimpleGraph.fromEdgeSet_adj] at h2
                  exact absurd (Set.mem_singleton_iff.mp h2.1).symm hq_not.1
              exact hxyF.reachable.trans (ihr hq_not.2)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hq_reach⟩
          · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hq_reach⟩
        · -- s(u, v) occurs in q, so s(a, x) ≠ s(u, v) and s(a, x) is an edge of F!
          have hne_ax : s(u, v) ≠ s(a, x) := fun h ↦ hnodup.1 (h ▸ hmq)
          have haxF : F.Adj a x := by
            rcases hax with h1 | h2
            · exact h1
            · rw [SimpleGraph.fromEdgeSet_adj] at h2
              exact absurd (Set.mem_singleton_iff.mp h2.1).symm hne_ax
          rcases ih hq_trail hmq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨haxF.reachable.trans h1, h2⟩
          · exact Or.inr ⟨haxF.reachable.trans h1, h2⟩
    rcases hreach_of_trail c hc.isTrail hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · -- No edge of c is s(u, v), so c lies entirely inside F.
    have hc_in_F : ∀ e ∈ c.edges, e ∈ F.edgeSet := fun e he ↦ by
      have hm := SimpleGraph.Walk.edges_subset_edgeSet c he
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet] at hm
      rcases hm with h1 | h2
      · exact h1
      · exact absurd (Set.mem_singleton_iff.mp h2.1 ▸ he) hmem
    -- Transfer c into F via transfer.
    let cF : F.Walk w w := c.transfer F fun e he ↦ hc_in_F e he
    have hcF_cycle : cF.IsCycle := hc.transfer fun e he ↦ hc_in_F e he
    exact hF cF hcF_cycle

/-- The finite cycle (graphic) matroid of a simple graph `G` on `[Fintype V]`. -/
private noncomputable def graphicMatroid [Fintype V] (G : SimpleGraph V) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := G.edgeSet) (Set.toFinite _)
    (Indep := fun I ↦ I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic)
    (indep_empty := ⟨Set.empty_subset _, by
      simp only [SimpleGraph.fromEdgeSet_empty]
      intro v c hc
      have hlen := hc.three_le_length
      cases c with
      | nil => simp at hlen
      | cons h _ => exact h⟩)
    (indep_subset := fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, fun v c hc ↦
      hJ.2 (c.mapLe (SimpleGraph.fromEdgeSet_mono hIJ))
        (hc.mapLe (SimpleGraph.fromEdgeSet_mono hIJ))⟩)
    (indep_aug := by
      classical
      intro I J hI hJ hlt
      let FI := SimpleGraph.fromEdgeSet I
      let FJ := SimpleGraph.fromEdgeSet J
      let _ : Fintype FI.ConnectedComponent := fintypeConnectedComponent FI
      let _ : Fintype FJ.ConnectedComponent := fintypeConnectedComponent FJ
      have hI_edges : FI.edgeSet = I := edgeSet_fromEdgeSet_of_subset hI.1
      have hJ_edges : FJ.edgeSet = J := edgeSet_fromEdgeSet_of_subset hJ.1
      have hsumI : I.ncard + Fintype.card FI.ConnectedComponent = Fintype.card V := by
        simpa [FI, hI_edges] using isAcyclic_ncard_edgeSet_add_card_components hI.2
      have hsumJ : J.ncard + Fintype.card FJ.ConnectedComponent = Fintype.card V := by
        simpa [FJ, hJ_edges] using isAcyclic_ncard_edgeSet_add_card_components hJ.2
      have hcomp_lt : Fintype.card FJ.ConnectedComponent < Fintype.card FI.ConnectedComponent := by
        omega
      -- There must be an edge s(u, v) ∈ J whose endpoints lie in different components of FI.
      have hex : ∃ e ∈ J, Sym2.lift ⟨fun u v ↦ ¬ FI.Reachable u v,
          fun u v ↦ propext ⟨fun h hr ↦ h hr.symm, fun h hr ↦ h hr.symm⟩⟩ e := by
        by_contra hall
        push Not at hall
        have hreach_imp : ∀ u v : V, FJ.Reachable u v → FI.Reachable u v := by
          intro u v ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab q ih =>
            have hmJ : s(a, b) ∈ J := by rw [← hJ_edges]; exact hab
            have h1 : FI.Reachable a b := by
              have h := hall s(a, b) hmJ
              simp only [Sym2.lift_mk, not_not] at h
              exact h
            exact h1.trans ih
        -- Build surjection FJ.ConnectedComponent → FI.ConnectedComponent.
        let f : FJ.ConnectedComponent → FI.ConnectedComponent :=
          Quot.lift FI.connectedComponentMk (fun u v h ↦ SimpleGraph.ConnectedComponent.sound
            (hreach_imp u v h))
        have hf_surj : Function.Surjective f := fun C ↦ by
          obtain ⟨v, hv⟩ := C.nonempty_supp
          refine ⟨FJ.connectedComponentMk v, ?_⟩
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv
        have hle := Fintype.card_le_of_surjective f hf_surj
        omega
      obtain ⟨e, heJ, hnot_reach⟩ := hex
      induction e using Sym2.ind with
      | _ u v =>
        dsimp only [Sym2.lift_mk] at hnot_reach
        have hne_uv : u ≠ v := G.ne_of_adj (hJ.1 heJ)
        have hnotI : s(u, v) ∉ I := fun hI' ↦ by
          have hadj : FI.Adj u v := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hI', hne_uv⟩
          exact hnot_reach hadj.reachable
        refine ⟨s(u, v), heJ, hnotI, Set.insert_subset (hJ.1 heJ) hI.1, ?_⟩
        have hsup : SimpleGraph.fromEdgeSet (insert s(u, v) I) =
            FI ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
          ext a b
          simp only [FI, SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          tauto
        rw [hsup]
        exact isAcyclic_sup_fromEdgeSet_singleton hI.2 hnot_reach)
    (subset_ground := fun _ hI ↦ hI.1)).matroid

/-- Characterization of `arboricity G ≤ k` in terms of `k`-forest edge partitions. -/
lemma arboricity_le_iff_exists_acyclic_edgePartition [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    arboricity G ≤ k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set ℕ := {m : ℕ | ∃ F : Fin m → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)}
  have hS_ne : S.Nonempty := by
    refine ⟨G.edgeFinset.card, ?_⟩
    let eG : Fin G.edgeFinset.card ≃ G.edgeFinset :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
    let F : Fin G.edgeFinset.card → SimpleGraph V := fun i ↦
      SimpleGraph.fromEdgeSet {(eG i).1}
    have hF_edge : ∀ i, (F i).edgeSet = {(eG i).1} := fun i ↦
      edgeSet_fromEdgeSet_of_subset (Set.singleton_subset_iff.mpr (G.mem_edgeFinset.mp (eG i).2))
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro i v c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
      have hsub : ∀ x ∈ c.edges, x = (eG i).1 := fun x hx ↦ by
        have hm := SimpleGraph.Walk.edges_subset_edgeSet c hx
        rw [hF_edge i] at hm
        exact Set.mem_singleton_iff.mp hm
      cases he : c.edges with
      | nil =>
        have : c.length = 0 := by rw [← SimpleGraph.Walk.length_edges, he]; rfl
        omega
      | cons x xs =>
        cases xs with
        | nil =>
          have : c.length = 1 := by rw [← SimpleGraph.Walk.length_edges, he]; rfl
          omega
        | cons y ys =>
          rw [he] at hnodup
          have hx := hsub x (by rw [he]; simp)
          have hy := hsub y (by rw [he]; simp)
          exact (List.nodup_cons.mp hnodup).1 (by simp [hx, hy])
    · intro i u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have hm := G.mem_edgeFinset.mp (eG i).2
      rw [← huv.1] at hm
      exact hm
    · refine le_antisymm (iSup_le fun i u v huv ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at huv
        have hm := G.mem_edgeFinset.mp (eG i).2
        rw [← huv.1] at hm
        exact hm) fun u v huv ↦ ?_
      rw [SimpleGraph.iSup_adj]
      let i := eG.symm ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
      refine ⟨i, ?_⟩
      have hi : (eG i).1 = s(u, v) := by simp [i]
      rw [SimpleGraph.fromEdgeSet_adj, hi]
      exact ⟨rfl, G.ne_of_adj huv⟩
    · intro i j hij
      rw [hF_edge i, hF_edge j, Set.disjoint_singleton]
      exact fun heq ↦ hij (eG.injective (Subtype.ext heq))
  have hup : ∀ {m₁ m₂ : ℕ}, m₁ ∈ S → m₁ ≤ m₂ → m₂ ∈ S := by
    rintro m₁ m₂ ⟨F, hAcyc, hLe, hSup, hDisj⟩ hle
    let F' : Fin m₂ → SimpleGraph V := fun i ↦
      if h : i.1 < m₁ then F ⟨i.1, h⟩ else ⊥
    refine ⟨F', ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [F']
      split_ifs with h
      · exact hAcyc ⟨i.1, h⟩
      · intro v c hc
        have hlen := hc.three_le_length
        cases c with
        | nil => simp at hlen
        | cons hadj _ => exact hadj
    · intro i
      dsimp only [F']
      split_ifs with h
      · exact hLe ⟨i.1, h⟩
      · exact bot_le
    · refine le_antisymm
        (iSup_le fun i ↦ by dsimp only [F']; split_ifs <;> [exact hLe _; exact bot_le]) ?_
      rw [← hSup]
      refine iSup_le fun i ↦ ?_
      have hi : i.1 < m₂ := lt_of_lt_of_le i.2 hle
      refine le_iSup_of_le ⟨i.1, hi⟩ ?_
      simp [F', i.2]
    · intro i j hij
      dsimp only [F']
      split_ifs with hi hj
      · exact hDisj fun h ↦ hij (Fin.ext (congrArg (fun x : Fin m₁ ↦ x.1) h))
      · simp
      · simp
      · simp
  rw [arboricity_eq_sInf]
  exact ⟨fun hle ↦ hup (Nat.sInf_mem hS_ne) hle, fun hk ↦ Nat.sInf_le hk⟩

/-- **Nash–Williams Theorem (`\label{lem:NW}`, `main.tex:640-645`)**: a finite graph `G` has
arboricity at most `α` if and only if every vertex subset `U ⊆ V` spans at most `α * (|U| - 1)`
edges. Proved via Edmonds' matroid covering theorem
(`Cslib.Algorithms.Lean.Matroid.exists_partition_indep_const_iff`) on `graphicMatroid G`. -/
theorem arboricity_le_iff_forall_induce_edges_le [Finite V]
    (G : SimpleGraph V) (α : ℕ) :
    arboricity G ≤ α ↔
      ∀ U : Finset V, (G.induce (U : Set V)).edgeSet.ncard ≤ α * (U.card - 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [arboricity_le_iff_exists_acyclic_edgePartition]
  constructor
  · rintro ⟨F, hAcyc, hLe, hSup, _⟩ U
    -- Every edge of G[U] belongs to some F_i[U], and each F_i[U] is acyclic so has ≤ |U| - 1 edges.
    have hsub : (G.induce (U : Set V)).edgeFinset ⊆
        Finset.univ.biUnion fun i : Fin α ↦ ((F i).induce (U : Set V)).edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u.1 v.1 := he
        rw [← hSup, SimpleGraph.iSup_adj] at huv
        obtain ⟨i, hi⟩ := huv
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mpr hi⟩
    have hcard_i : ∀ i : Fin α, ((F i).induce (U : Set V)).edgeFinset.card ≤ U.card - 1 := by
      intro i
      have hacyc_i : ((F i).induce (U : Set V)).IsAcyclic := fun v c hc ↦
        hAcyc i (c.map ⟨Subtype.val, fun h ↦ h⟩) (hc.map Subtype.val_injective)
      have hle := isAcyclic_ncard_edgeSet_le hacyc_i
      have hcard_U : Fintype.card (U : Set V) = U.card := by simp
      rw [← ((F i).induce (U : Set V)).coe_edgeFinset, Set.ncard_coe_finset, hcard_U] at hle
      exact hle
    calc (G.induce (U : Set V)).edgeSet.ncard
        = (G.induce (U : Set V)).edgeFinset.card := by
          rw [← (G.induce (U : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
      _ ≤ (Finset.univ.biUnion fun i : Fin α ↦ ((F i).induce (U : Set V)).edgeFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin α, ((F i).induce (U : Set V)).edgeFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin α, (U.card - 1) := Finset.sum_le_sum fun i _ ↦ hcard_i i
      _ = α * (U.card - 1) := by simp
  · intro hU
    -- Use Edmonds' matroid covering theorem on `graphicMatroid G`.
    let M : Matroid (Sym2 V) := graphicMatroid G
    have hM_indep : ∀ I : Set (Sym2 V),
        M.Indep I ↔ I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic := fun I ↦ by
      simp [M, graphicMatroid, IndepMatroid.ofFinite_indep]
    have hcond : ∀ T ⊆ G.edgeFinset, (T.card : ℕ∞) ≤ (α : ℕ∞) * M.eRk (T : Set (Sym2 V)) := by
      intro T hTG
      have hT_sub : (T : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ G.mem_edgeFinset.mp (hTG he)
      let H : SimpleGraph V := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
      let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
      have hH_le : H ≤ G := fun u v huv ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at huv
        exact hT_sub huv.1
      have hH_edges : H.edgeSet = (T : Set (Sym2 V)) := edgeSet_fromEdgeSet_of_subset hT_sub
      -- Construct a spanning forest B ⊆ T of H by picking a spanning tree in each component of H.
      let Tcomp : ∀ C : H.ConnectedComponent, SimpleGraph C.supp := fun C ↦
        Classical.choose C.connected_toSimpleGraph.exists_isTree_le
      have hTcomp_spec : ∀ C : H.ConnectedComponent,
          Tcomp C ≤ C.toSimpleGraph ∧ (Tcomp C).IsTree := fun C ↦
        Classical.choose_spec C.connected_toSimpleGraph.exists_isTree_le
      let Bcomp : H.ConnectedComponent → Set (Sym2 V) := fun C ↦
        Sym2.map Subtype.val '' (Tcomp C).edgeSet
      let B : Set (Sym2 V) := ⋃ C : H.ConnectedComponent, Bcomp C
      have hB_sub_T : B ⊆ (T : Set (Sym2 V)) := by
        rw [← hH_edges]
        refine Set.iUnion_subset fun C e he ↦ ?_
        obtain ⟨e', he', rfl⟩ := he
        induction e' using Sym2.ind with
        | _ a b => exact (hTcomp_spec C).1 he'
      have hB_acyc : (SimpleGraph.fromEdgeSet B).IsAcyclic := by
        intro v c hc
        let C : H.ConnectedComponent := H.connectedComponentMk v
        have hFB_le_H : SimpleGraph.fromEdgeSet B ≤ H := fun a b hab ↦ by
          rw [SimpleGraph.fromEdgeSet_adj] at hab
          rw [← SimpleGraph.mem_edgeSet, hH_edges]
          exact hB_sub_T hab.1
        have hsupp_in_C : ∀ w ∈ c.support, w ∈ C.supp := fun w hw ↦ by
          have hreach : H.Reachable v w :=
            ⟨(c.takeUntil w hw).mapLe hFB_le_H⟩
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff C w).mpr
            (SimpleGraph.ConnectedComponent.sound hreach).symm
        have hedge_in_TC : ∀ e ∈ c.edges, ∀ (a b : C.supp), e = s(a.1, b.1) →
            (Tcomp C).Adj a b := by
          intro e he a b hab
          have hmB : e ∈ B := by
            have hm := SimpleGraph.Walk.edges_subset_edgeSet c he
            rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
            exact hm.1
          obtain ⟨C', e', he', heq⟩ := Set.mem_iUnion.mp hmB
          induction e' using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk] at heq
            have hCeq : C' = C := by
              have hx_mem : x.1 ∈ s(a.1, b.1) := by rw [← hab, ← heq]; exact Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hx_mem with hxa | hxb
              · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C' x.1).mp x.2
                have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mp a.2
                rw [hxa] at h1; exact h1.symm.trans h2
              · have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C' x.1).mp x.2
                have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C b.1).mp b.2
                rw [hxb] at h1; exact h1.symm.trans h2
            subst hCeq
            have heq' : s(x, y) = s(a, b) :=
              Sym2.map.injective Subtype.val_injective (by simpa using heq.trans hab)
            have hadj : (Tcomp C).Adj x y := he'
            change s(a, b) ∈ (Tcomp C).edgeSet
            rw [← heq']
            exact hadj
        -- Induce c onto Tcomp C.
        let hc_ind := c.induce C.supp hsupp_in_C
        have hsupp_map_gen : ∀ {x y : V} (p : (SimpleGraph.fromEdgeSet B).Walk x y)
            (hp : ∀ w ∈ p.support, w ∈ C.supp),
            (p.induce C.supp hp).support.map Subtype.val = p.support := by
          intro x y p
          induction p with
          | nil => intro _; rfl
          | @cons a b d hab p ih =>
            intro hp
            change (⟨a, hp a (by simp)⟩ ::
              (p.induce C.supp fun w hw ↦ hp w (List.mem_cons_of_mem a hw)).support).map
                Subtype.val = a :: p.support
            simp only [List.map_cons]
            exact congrArg (a :: ·) (ih _)
        have hsupp_map : hc_ind.support.map Subtype.val = c.support := hsupp_map_gen c hsupp_in_C
        have hedges_map_gen : ∀ {x y : V} (p : (SimpleGraph.fromEdgeSet B).Walk x y)
            (hp : ∀ w ∈ p.support, w ∈ C.supp),
            (p.induce C.supp hp).edges.map (Sym2.map Subtype.val) = p.edges := by
          intro x y p
          induction p with
          | nil => intro _; rfl
          | @cons a b d hab p ih =>
            intro hp
            change (s(⟨a, hp a (by simp)⟩, ⟨b, hp b (by simp)⟩) ::
              (p.induce C.supp fun w hw ↦ hp w (List.mem_cons_of_mem a hw)).edges).map
                (Sym2.map Subtype.val) = s(a, b) :: p.edges
            simp only [List.map_cons, Sym2.map_mk]
            exact congrArg (s(a, b) :: ·) (ih _)
        have hedges_map : hc_ind.edges.map (Sym2.map Subtype.val) = c.edges :=
          hedges_map_gen c hsupp_in_C
        have hc_ind_cycle : hc_ind.IsCycle := by
          refine ⟨⟨⟨List.Nodup.of_map _ (hedges_map.symm ▸ hc.isTrail.edges_nodup)⟩, ?_⟩, ?_⟩
          · intro hnil
            have hlen := congrArg List.length hsupp_map
            rw [hnil] at hlen
            simp only [SimpleGraph.Walk.support_nil, List.map_singleton, List.length_singleton]
              at hlen
            cases c with
            | nil => exact hc.ne_nil rfl
            | cons _ _ => simp at hlen
          · refine List.Nodup.of_map Subtype.val ?_
            have htail : hc_ind.support.tail.map Subtype.val = c.support.tail := by
              rw [← hsupp_map]
              cases hc_ind.support <;> rfl
            rw [htail]
            exact hc.support_nodup
        have hc_in_TC : ∀ e ∈ hc_ind.edges, e ∈ (Tcomp C).edgeSet := fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            have hmap : s(a.1, b.1) ∈ c.edges := by
              rw [← hedges_map]
              exact List.mem_map.mpr ⟨s(a, b), he, rfl⟩
            exact hedge_in_TC s(a.1, b.1) hmap a b rfl
        exact (hTcomp_spec C).2.isAcyclic (hc_ind.transfer (Tcomp C) hc_in_TC)
          (hc_ind_cycle.transfer hc_in_TC)
      have hB_indep : M.Indep B := (hM_indep B).mpr ⟨hB_sub_T.trans hT_sub, hB_acyc⟩
      -- Compute B.ncard = ∑ C, (C.supp.ncard - 1).
      have hB_disj :
          Pairwise fun C₁ C₂ : H.ConnectedComponent ↦ Disjoint (Bcomp C₁) (Bcomp C₂) := by
        intro C₁ C₂ hne
        rw [Set.disjoint_left]
        intro e he₁ he₂
        obtain ⟨e₁, _, rfl⟩ := he₁
        obtain ⟨e₂, _, heq⟩ := he₂
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            simp only [Sym2.map_mk] at heq
            have ha₁_mem : a₁.1 ∈ s(a₂.1, b₂.1) := by rw [heq]; exact Sym2.mem_mk_left _ _
            have hC1 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ a₁.1).mp a₁.2
            rcases Sym2.mem_iff.mp ha₁_mem with h | h
            · have hC2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ a₂.1).mp a₂.2
              rw [h] at hC1; exact hne (hC1.symm.trans hC2)
            · have hC2 := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ b₂.1).mp b₂.2
              rw [h] at hC1; exact hne (hC1.symm.trans hC2)
      have hB_ncard : B.ncard = ∑ C : H.ConnectedComponent, (C.supp.ncard - 1) := by
        have hunion_card : (⋃ C ∈ (Finset.univ : Finset H.ConnectedComponent), Bcomp C).ncard =
            ∑ C ∈ (Finset.univ : Finset H.ConnectedComponent), (Bcomp C).ncard := by
          have hcoe : (⋃ C ∈ (Finset.univ : Finset H.ConnectedComponent), Bcomp C) =
              ((Finset.univ : Finset H.ConnectedComponent).biUnion fun C ↦ (Bcomp C).toFinset :
                Set (Sym2 V)) := by
            ext e; simp
          rw [hcoe, Set.ncard_coe_finset, Finset.card_biUnion (fun C₁ _ C₂ _ h ↦
            Finset.disjoint_left.mpr fun e h1 h2 ↦
              Set.disjoint_left.mp (hB_disj h) (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h2))]
          refine Finset.sum_congr rfl fun C _ ↦ (Set.ncard_eq_toFinset_card' (Bcomp C)).symm
        have hBeq : B = ⋃ C ∈ (Finset.univ : Finset H.ConnectedComponent), Bcomp C := by
          ext e; simp [B]
        rw [hBeq, hunion_card]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        have hinj : Function.Injective (Sym2.map (Subtype.val : C.supp → V)) :=
          Sym2.map.injective Subtype.val_injective
        rw [Set.ncard_image_of_injective _ hinj, ← (Tcomp C).coe_edgeFinset, Set.ncard_coe_finset]
        have htree_card := (hTcomp_spec C).2.card_edgeFinset
        have hsupp_card : C.supp.ncard = Fintype.card C.supp := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
        omega
      -- Bound T.card ≤ α * B.ncard ≤ α * M.eRk T.
      have hT_le : T.card ≤ α * B.ncard := by
        rw [hB_ncard, Finset.mul_sum]
        have hTcard_eq : T.card = ∑ C : H.ConnectedComponent, (H.induce C.supp).edgeSet.ncard := by
          rw [sum_ncard_edgeSet_connectedComponent, hH_edges, Set.ncard_coe_finset]
        rw [hTcard_eq]
        refine Finset.sum_le_sum fun C _ ↦ ?_
        let UC : Finset V := Finset.univ.filter (· ∈ C.supp)
        have hUC_coe : (UC : Set V) = C.supp := by ext x; simp [UC]
        have hUC_card : UC.card = C.supp.ncard := by rw [← Set.ncard_coe_finset, hUC_coe]
        have hle_G : (H.induce C.supp).edgeSet.ncard ≤ (G.induce (UC : Set V)).edgeSet.ncard := by
          rw [← hUC_coe]
          exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (fun a b hab ↦ hH_le hab))
            (Set.toFinite _)
        exact hle_G.trans (hUC_card ▸ hU UC)
      have hB_le_eRk : (B.ncard : ℕ∞) ≤ M.eRk (T : Set (Sym2 V)) := by
        rw [(Set.toFinite B).cast_ncard_eq]
        exact hB_indep.encard_le_eRk_of_subset hB_sub_T
      calc (T.card : ℕ∞)
          ≤ ((α * B.ncard : ℕ) : ℕ∞) := Nat.cast_le.mpr hT_le
        _ = (α : ℕ∞) * (B.ncard : ℕ∞) := Nat.cast_mul α B.ncard
        _ ≤ (α : ℕ∞) * M.eRk (T : Set (Sym2 V)) :=
            mul_le_mul_of_nonneg_left hB_le_eRk zero_le
    obtain ⟨P, hP_indep, hP_disj, hP_union⟩ :=
      (Cslib.Algorithms.Lean.Matroid.exists_partition_indep_const_iff M α G.edgeFinset).mpr hcond
    let F : Fin α → SimpleGraph V := fun i ↦ SimpleGraph.fromEdgeSet (P i : Set (Sym2 V))
    have hP_sub : ∀ i, (P i : Set (Sym2 V)) ⊆ G.edgeSet := fun i ↦ ((hM_indep _).mp (hP_indep i)).1
    have hF_edge : ∀ i, (F i).edgeSet = (P i : Set (Sym2 V)) := fun i ↦
      edgeSet_fromEdgeSet_of_subset (hP_sub i)
    refine ⟨F, fun i ↦ ((hM_indep _).mp (hP_indep i)).2, fun i u v huv ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at huv; exact hP_sub i huv.1, ?_, ?_⟩
    · refine le_antisymm (iSup_le fun i u v huv ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at huv; exact hP_sub i huv.1) fun u v huv ↦ ?_
      rw [SimpleGraph.iSup_adj]
      have hm : s(u, v) ∈ Finset.univ.biUnion P := hP_union.symm ▸ G.mem_edgeFinset.mpr huv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
      exact ⟨i, by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hi, G.ne_of_adj huv⟩⟩
    · intro i j hij
      rw [hF_edge i, hF_edge j]
      exact Finset.disjoint_coe.mpr (hP_disj hij)

/-- A graph with at most one edge is acyclic. -/
private lemma isAcyclic_fromEdgeSet_singleton (e : Sym2 V) :
    (SimpleGraph.fromEdgeSet {e}).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
  have hsub : ∀ x ∈ c.edges, x = e := fun x hx ↦ by
    have hm := SimpleGraph.Walk.edges_subset_edgeSet c hx
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    exact Set.mem_singleton_iff.mp hm.1
  cases he : c.edges with
  | nil =>
    have : c.length = 0 := by rw [← SimpleGraph.Walk.length_edges, he]; rfl
    omega
  | cons x xs =>
    cases xs with
    | nil =>
      have : c.length = 1 := by rw [← SimpleGraph.Walk.length_edges, he]; rfl
      omega
    | cons y ys =>
      have hx : x = e := hsub x (by rw [he]; simp)
      have hy : y = e := hsub y (by rw [he]; simp)
      rw [he] at hnodup
      have hne : x ≠ y := (List.nodup_cons.mp hnodup).1 |> fun h hxy ↦ h (by simp [hxy])
      exact hne (hx.trans hy.symm)

/-- **Lemma 3 (`\label{lem:arbHelp}`, `main.tex:647-649`)**: for every connected finite graph
`G = (V, E)`, `|V| - 1 + arboricity G ≤ |E| + 1`. -/
theorem connected_card_edges_add_one_ge [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    Fintype.card V - 1 + arboricity G ≤ G.edgeSet.ncard + 1 := by
  classical
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
  have hTsub : T.edgeFinset ⊆ G.edgeFinset :=
    SimpleGraph.edgeFinset_mono hTG
  let R : Finset (Sym2 V) := G.edgeFinset \ T.edgeFinset
  have hRcard : R.card + T.edgeFinset.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card hTsub
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  -- Decompose G into T plus one single-edge forest per edge in R.
  have harb_le : arboricity G ≤ 1 + R.card := by
    rw [arboricity_le_iff_exists_acyclic_edgePartition]
    let eR : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let F : Fin (1 + R.card) → SimpleGraph V := fun i ↦
      if h0 : i.1 = 0 then T
      else SimpleGraph.fromEdgeSet {(eR ⟨i.1 - 1, by omega⟩).1}
    have hF_edge : ∀ j : Fin R.card,
        (SimpleGraph.fromEdgeSet {(eR j).1}).edgeSet = {(eR j).1} := fun j ↦
      edgeSet_fromEdgeSet_of_subset (Set.singleton_subset_iff.mpr
        (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (eR j).2).1))
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [F]
      split_ifs
      · exact hTtree.isAcyclic
      · exact isAcyclic_fromEdgeSet_singleton _
    · intro i
      dsimp only [F]
      split_ifs
      · exact hTG
      · intro u v huv
        rw [SimpleGraph.fromEdgeSet_adj] at huv
        have hmem : s(u, v) = (eR ⟨i.1 - 1, by omega⟩).1 := huv.1
        have hmG : (eR ⟨i.1 - 1, by omega⟩).1 ∈ G.edgeSet :=
          G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (eR ⟨i.1 - 1, by omega⟩).2).1
        rw [← hmem] at hmG
        exact hmG
    · refine le_antisymm (iSup_le fun i ↦ ?_) ?_
      · dsimp only [F]
        split_ifs
        · exact hTG
        · intro u v huv
          rw [SimpleGraph.fromEdgeSet_adj] at huv
          have hmG : (eR ⟨i.1 - 1, by omega⟩).1 ∈ G.edgeSet :=
            G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (eR ⟨i.1 - 1, by omega⟩).2).1
          rw [← huv.1] at hmG
          exact hmG
      · intro u v huv
        rw [SimpleGraph.iSup_adj]
        by_cases hT : T.Adj u v
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp [F, hT]
        · have hmR : s(u, v) ∈ R := Finset.mem_sdiff.mpr
            ⟨G.mem_edgeFinset.mpr huv, fun h ↦ hT (T.mem_edgeFinset.mp h)⟩
          let j : Fin R.card := eR.symm ⟨s(u, v), hmR⟩
          refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
          have hj_eq : (eR j).1 = s(u, v) := by simp [j]
          have hne0 : (⟨j.1 + 1, by omega⟩ : Fin (1 + R.card)).1 ≠ 0 := by simp
          simp only [F, hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, hj_eq,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, true_and]
          exact G.ne_of_adj huv
    · intro i₁ i₂ hne
      rw [Set.disjoint_left]
      intro e he₁ he₂
      dsimp only [F] at he₁ he₂
      split_ifs at he₁ with h1
      · split_ifs at he₂ with h2
        · exact hne (Fin.ext (by omega))
        · rw [hF_edge] at he₂
          have heq : e = (eR ⟨i₂.1 - 1, by omega⟩).1 := he₂
          have hnotT : (eR ⟨i₂.1 - 1, by omega⟩).1 ∉ T.edgeFinset :=
            (Finset.mem_sdiff.mp (eR ⟨i₂.1 - 1, by omega⟩).2).2
          rw [← heq] at hnotT
          exact hnotT (T.mem_edgeFinset.mpr he₁)
      · split_ifs at he₂ with h2
        · rw [hF_edge] at he₁
          have heq : e = (eR ⟨i₁.1 - 1, by omega⟩).1 := he₁
          have hnotT : (eR ⟨i₁.1 - 1, by omega⟩).1 ∉ T.edgeFinset :=
            (Finset.mem_sdiff.mp (eR ⟨i₁.1 - 1, by omega⟩).2).2
          rw [← heq] at hnotT
          exact hnotT (T.mem_edgeFinset.mpr he₂)
        · rw [hF_edge] at he₁ he₂
          have heq : (eR ⟨i₁.1 - 1, by omega⟩).1 = (eR ⟨i₂.1 - 1, by omega⟩).1 :=
            he₁.symm.trans he₂
          have hinj : (⟨i₁.1 - 1, by omega⟩ : Fin R.card) = ⟨i₂.1 - 1, by omega⟩ :=
            eR.injective (Subtype.ext heq)
          have hval : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val hinj
          exact hne (Fin.ext (by omega))
  omega

/-- Handshaking lemma for induced subgraphs: removing one vertex `u₀` from `U` decreases the sum
of induced degrees by `2 * deg_{G[U]}(u₀)`. -/
private lemma sum_induce_deg_erase [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (u₀ : U) :
    (∑ v : U, ((G.induce (U : Set V)).neighborSet v).ncard) =
      (∑ v : U.erase u₀.1, ((G.induce ((U.erase u₀.1 : Finset V) : Set V)).neighborSet v).ncard) +
        2 * ((G.induce (U : Set V)).neighborSet u₀).ncard := by
  classical
  have hsum_eq : ∀ W : Finset V,
      (∑ v : W, ((G.induce (W : Set V)).neighborSet v).ncard) =
        2 * (G.induce (W : Set V)).edgeFinset.card := fun W ↦ by
    have h1 : ∀ v : W, ((G.induce (W : Set V)).neighborSet v).ncard =
        (G.induce (W : Set V)).degree v := fun v ↦
      ncard_neighborSet_eq_degree (G.induce (W : Set V)) v
    simp_rw [h1]
    exact (G.induce (W : Set V)).sum_degrees_eq_twice_card_edges
  rw [hsum_eq U, hsum_eq (U.erase u₀.1),
    ncard_neighborSet_eq_degree (G.induce (U : Set V)) u₀,
    ← (G.induce (U : Set V)).card_incidenceFinset_eq_degree u₀]
  have hedge_split : (G.induce (U : Set V)).edgeFinset.card =
      (G.induce ((U.erase u₀.1 : Finset V) : Set V)).edgeFinset.card +
        ((G.induce (U : Set V)).incidenceFinset u₀).card := by
    let inc := (G.induce (U : Set V)).incidenceFinset u₀
    have hsub : inc ⊆ (G.induce (U : Set V)).edgeFinset := fun e he ↦
      (G.induce (U : Set V)).mem_edgeFinset.mpr
        ((G.induce (U : Set V)).mem_incidenceFinset.mp he).1
    rw [← Finset.card_sdiff_add_card_eq_card hsub]
    congr 1
    symm
    let incl : (U.erase u₀.1 : Finset V) → U := fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hincl_inj : Function.Injective incl := fun a b h ↦
      Subtype.ext (congrArg (fun z : U ↦ z.1) h)
    refine Finset.card_bij (fun e _ ↦ Sym2.map incl e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, Sym2.map_mk, inc,
          SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq, not_and]
        refine ⟨he, fun _ hmem ↦ ?_⟩
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · exact (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h1.symm)
        · exact (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h2.symm)
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective hincl_inj h
    · intro e he
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, inc,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq, not_and] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hnot : u₀ ∉ s(a, b) := he.2 he.1
        have ha : a.1 ∈ U.erase u₀.1 := Finset.mem_erase.mpr
          ⟨fun h ↦ hnot (by rw [show u₀ = a from Subtype.ext h.symm]; exact Sym2.mem_mk_left a b),
           a.2⟩
        have hb : b.1 ∈ U.erase u₀.1 := Finset.mem_erase.mpr
          ⟨fun h ↦ hnot (by rw [show u₀ = b from Subtype.ext h.symm]; exact Sym2.mem_mk_right a b),
           b.2⟩
        exact ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
  omega

/-- **Lemma 4 (`\label{lem:minDeg}`, `main.tex:653-655`)**: every nonempty finite graph `G` with
average degree `ρ` contains a nonempty induced subgraph `G[U]` of minimum degree at least `ρ / 2`.
-/
theorem exists_induce_minDeg_ge_half_avg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    let ρ : ℝ := (∑ u : V, ((G.neighborSet u).ncard : ℝ)) / (Fintype.card V : ℝ)
    ∃ U : Finset V, U.Nonempty ∧
      ∀ u : U, ρ / 2 ≤ (((G.induce (U : Set V)).neighborSet u).ncard : ℝ) := by
  classical
  intro ρ
  have hρ_nn : 0 ≤ ρ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
  · refine ⟨Finset.univ, Finset.univ_nonempty, fun u ↦ ?_⟩
    rw [← hρ0, zero_div]
    exact Nat.cast_nonneg _
  · -- Strong induction on |U| maintaining ∑_{u ∈ U} deg_{G[U]}(u) ≥ ρ * |U|.
    have hind : ∀ k : ℕ, ∀ U : Finset V, U.card ≤ k → U.Nonempty →
        ρ * (U.card : ℝ) ≤ ∑ u : U, (((G.induce (U : Set V)).neighborSet u).ncard : ℝ) →
        ∃ W : Finset V, W.Nonempty ∧
          ∀ w : W, ρ / 2 ≤ (((G.induce (W : Set V)).neighborSet w).ncard : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro U hk hne _
        have hpos := Finset.card_pos.mpr hne
        omega
      | succ k ih =>
        intro U hk hne havg
        by_cases hall : ∀ u : U, ρ / 2 ≤ (((G.induce (U : Set V)).neighborSet u).ncard : ℝ)
        · exact ⟨U, hne, hall⟩
        · push Not at hall
          obtain ⟨u₀, hu₀_lt⟩ := hall
          have hcard2 : 2 ≤ U.card := by
            by_contra hlt2
            have h1 : U.card = 1 := by
              have hpos := Finset.card_pos.mpr hne; omega
            have hdeg0 : ∀ u : U, ((G.induce (U : Set V)).neighborSet u).ncard = 0 := fun u ↦ by
              have hemp : (G.induce (U : Set V)).neighborSet u = ∅ := by
                ext w
                simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
                intro hadj
                have hne' : u.1 ≠ w.1 := G.ne_of_adj hadj
                have h2 : 2 ≤ U.card := Finset.one_lt_card.mpr ⟨u.1, u.2, w.1, w.2, hne'⟩
                omega
              simp [hemp]
            have hsum0 : ∑ u : U, (((G.induce (U : Set V)).neighborSet u).ncard : ℝ) = 0 := by
              simp [hdeg0]
            rw [hsum0, h1, Nat.cast_one, mul_one] at havg
            linarith
          let U' : Finset V := U.erase u₀.1
          have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem u₀.2
          have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by omega)
          have hsplit := sum_induce_deg_erase G U u₀
          have hsplit_r : (∑ v : U, (((G.induce (U : Set V)).neighborSet v).ncard : ℝ)) =
              (∑ v : U', (((G.induce (U' : Set V)).neighborSet v).ncard : ℝ)) +
                2 * (((G.induce (U : Set V)).neighborSet u₀).ncard : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hsplit
            simpa [U', Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
          have hU'_avg : ρ * (U'.card : ℝ) ≤
              ∑ v : U', (((G.induce (U' : Set V)).neighborSet v).ncard : ℝ) := by
            have hcard_r : (U'.card : ℝ) = (U.card : ℝ) - 1 := by
              rw [hU'_card, Nat.cast_sub (by omega : 1 ≤ U.card), Nat.cast_one]
            rw [hcard_r]
            linarith
          exact ih U' (by omega) hU'_ne hU'_avg
    -- Apply induction to U = Finset.univ.
    have huniv_avg : ρ * ((Finset.univ : Finset V).card : ℝ) ≤
        ∑ u : (Finset.univ : Finset V),
          (((G.induce ((Finset.univ : Finset V) : Set V)).neighborSet u).ncard : ℝ) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := V)
      have hL : ρ * ((Finset.univ : Finset V).card : ℝ) =
          ∑ u : V, ((G.neighborSet u).ncard : ℝ) := by
        dsimp only [ρ]
        rw [Finset.card_univ, div_mul_cancel₀ _ hcard_pos.ne']
      rw [hL]
      have hR : (∑ u : (Finset.univ : Finset V),
            (((G.induce ((Finset.univ : Finset V) : Set V)).neighborSet u).ncard : ℝ)) =
          ∑ u : V, ((G.neighborSet u).ncard : ℝ) := by
        let e : (Finset.univ : Finset V) ≃ V :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        refine Set.ncard_congr (fun w _ ↦ w.1) (fun _ hw ↦ hw)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, Finset.mem_univ w⟩, hw, rfl⟩)
      linarith
    exact hind (Finset.univ : Finset V).card Finset.univ le_rfl Finset.univ_nonempty huniv_avg

/-- **Lemma 2 (`\label{lem:highMinDeg}`, `main.tex:634-636`)**: every nonempty finite graph `G`
contains a nonempty induced subgraph `G[U]` with minimum degree at least `arboricity G / 2`. -/
theorem exists_induce_minDeg_ge_half_arboricity [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ U : Finset V, U.Nonempty ∧
      ∀ u : U, (arboricity G : ℝ) / 2 ≤ (((G.induce (U : Set V)).neighborSet u).ncard : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set α : ℕ := arboricity G
  by_cases hα0 : α = 0
  · refine ⟨Finset.univ, Finset.univ_nonempty, fun u ↦ ?_⟩
    rw [hα0, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  · have hα1 : 1 ≤ α := by omega
    have hnot : ¬ arboricity G ≤ α - 1 := by omega
    rw [arboricity_le_iff_forall_induce_edges_le] at hnot
    push Not at hnot
    obtain ⟨U₀, hU₀_gt⟩ := hnot
    -- Find a connected component C of G[U₀] violating |E(C)| ≤ (α - 1) * (|C| - 1).
    let G₀ : SimpleGraph U₀ := G.induce (U₀ : Set V)
    let _ : Fintype G₀.ConnectedComponent := fintypeConnectedComponent G₀
    have hex_comp : ∃ C : G₀.ConnectedComponent,
        (α - 1) * (C.supp.ncard - 1) < (G₀.induce C.supp).edgeSet.ncard := by
      by_contra hall
      push Not at hall
      have hU₀_ne : U₀.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hE0 : G₀.edgeSet = ∅ := by
          ext e
          simp only [Set.mem_empty_iff_false, iff_false]
          induction e using Sym2.ind with
          | _ u _ =>
            intro _
            have hu : u.1 ∈ (∅ : Finset V) := by simpa [hemp] using u.2
            exact Finset.notMem_empty _ hu
        change (α - 1) * (U₀.card - 1) < G₀.edgeSet.ncard at hU₀_gt
        rw [hE0, Set.ncard_empty] at hU₀_gt
        omega
      have hcomp_ne : Nonempty G₀.ConnectedComponent := by
        obtain ⟨x, hx⟩ := hU₀_ne
        exact ⟨G₀.connectedComponentMk ⟨x, hx⟩⟩
      have hsum_v : ∑ C : G₀.ConnectedComponent, C.supp.ncard = U₀.card := by
        rw [sum_card_connectedComponent_supp G₀, Fintype.card_coe]
      have hsum_e : ∑ C : G₀.ConnectedComponent, (G₀.induce C.supp).edgeSet.ncard =
          G₀.edgeSet.ncard := sum_ncard_edgeSet_connectedComponent G₀
      have hcomp_pos : ∀ C : G₀.ConnectedComponent, 1 ≤ C.supp.ncard := fun C ↦ by
        obtain ⟨x, hx⟩ := C.nonempty_supp
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
      have hsum_sub : (∑ C : G₀.ConnectedComponent, (C.supp.ncard - 1)) +
          Fintype.card G₀.ConnectedComponent = U₀.card := by
        have h1 : ∀ C : G₀.ConnectedComponent, (C.supp.ncard - 1) + 1 = C.supp.ncard :=
          fun C ↦ Nat.sub_add_cancel (hcomp_pos C)
        calc (∑ C : G₀.ConnectedComponent, (C.supp.ncard - 1)) +
              Fintype.card G₀.ConnectedComponent
            = ∑ C : G₀.ConnectedComponent, ((C.supp.ncard - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ = ∑ C : G₀.ConnectedComponent, C.supp.ncard := Finset.sum_congr rfl fun C _ ↦ h1 C
          _ = U₀.card := hsum_v
      have hcard_ge1 : 1 ≤ Fintype.card G₀.ConnectedComponent := Fintype.card_pos
      have hsum_le : ∑ C : G₀.ConnectedComponent, (C.supp.ncard - 1) ≤ U₀.card - 1 := by omega
      have htot : G₀.edgeSet.ncard ≤ (α - 1) * (U₀.card - 1) := by
        calc G₀.edgeSet.ncard
            = ∑ C : G₀.ConnectedComponent, (G₀.induce C.supp).edgeSet.ncard := hsum_e.symm
          _ ≤ ∑ C : G₀.ConnectedComponent, (α - 1) * (C.supp.ncard - 1) :=
              Finset.sum_le_sum fun C _ ↦ hall C
          _ = (α - 1) * ∑ C : G₀.ConnectedComponent, (C.supp.ncard - 1) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (α - 1) * (U₀.card - 1) := Nat.mul_le_mul_left _ hsum_le
      change (α - 1) * (U₀.card - 1) < G₀.edgeSet.ncard at hU₀_gt
      omega
    obtain ⟨C, hC_gt⟩ := hex_comp
    -- Map C.supp to a Finset U ⊆ V with G[U] ≃g C.toSimpleGraph (connected!).
    let U : Finset V := U₀.filter fun v ↦ ∃ hv : v ∈ U₀, (⟨v, hv⟩ : U₀) ∈ C.supp
    let eU : C.supp ≃ U :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.1.2, x.2⟩⟩
        invFun := fun y ↦
          let h := Finset.mem_filter.mp y.2
          ⟨⟨y.1, h.1⟩, by rcases h.2 with ⟨_, hc⟩; exact hc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let isoU : C.toSimpleGraph ≃g G.induce (U : Set V) :=
      { toEquiv := eU
        map_rel_iff' := Iff.rfl }
    have hU_conn : (G.induce (U : Set V)).Connected := by
      have hc : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
      have : Nonempty U := ⟨eU (Classical.choice hc.nonempty)⟩
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨p⟩ := hc.preconnected (isoU.symm x) (isoU.symm y)
      exact ⟨(p.map isoU.toHom).copy (by simp) (by simp)⟩
    have hU_card : U.card = C.supp.ncard := by
      rw [← Fintype.card_coe U, ← Fintype.card_congr eU, Set.ncard_eq_toFinset_card']
      exact (Set.toFinset_card C.supp).symm
    have hU_edges : (G.induce (U : Set V)).edgeSet.ncard = (G₀.induce C.supp).edgeSet.ncard := by
      rw [← (G.induce (U : Set V)).coe_edgeFinset, Set.ncard_coe_finset,
        ← (G₀.induce C.supp).coe_edgeFinset, Set.ncard_coe_finset]
      exact (isoU.card_edgeFinset_eq).symm
    have hU_gt : (α - 1) * (U.card - 1) < (G.induce (U : Set V)).edgeSet.ncard := by
      rw [hU_card, hU_edges]; exact hC_gt
    -- arboricity (G[U]) ≥ α by Nash–Williams.
    have harb_U : α ≤ arboricity (G.induce (U : Set V)) := by
      by_contra hlt
      have hle : arboricity (G.induce (U : Set V)) ≤ α - 1 := by omega
      rw [arboricity_le_iff_forall_induce_edges_le] at hle
      have h1 := hle (Finset.univ : Finset (U : Set V))
      have hcard_univ : (Finset.univ : Finset (U : Set V)).card = U.card := by simp
      have hedge_univ : ((G.induce (U : Set V)).induce
          ((Finset.univ : Finset (U : Set V)) : Set (U : Set V))).edgeSet.ncard =
          (G.induce (U : Set V)).edgeSet.ncard := by
        let e' : (Finset.univ : Finset (U : Set V)) ≃ (U : Set V) :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let iso' : (G.induce (U : Set V)).induce
              ((Finset.univ : Finset (U : Set V)) : Set (U : Set V)) ≃g
            G.induce (U : Set V) :=
          { toEquiv := e'
            map_rel_iff' := Iff.rfl }
        rw [← ((G.induce (U : Set V)).induce _).coe_edgeFinset, Set.ncard_coe_finset,
          ← (G.induce (U : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
        exact iso'.card_edgeFinset_eq
      rw [hcard_univ, hedge_univ] at h1
      omega
    -- Combine hU_gt and Lemma 3 (connected_card_edges_add_one_ge) to get 2 * |E(U)| ≥ α * |U|.
    have harb_help := connected_card_edges_add_one_ge hU_conn
    have hcard_U_set : Fintype.card (U : Set V) = U.card := by simp
    rw [hcard_U_set] at harb_help
    have hU_ge2 : 2 ≤ U.card := by
      by_contra hlt2
      have hE0 : (G.induce (U : Set V)).edgeSet = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        induction e using Sym2.ind with
        | _ a b =>
          intro hadj
          have hne : a.1 ≠ b.1 := G.ne_of_adj hadj
          have h2 : 2 ≤ U.card := Finset.one_lt_card.mpr ⟨a.1, a.2, b.1, b.2, hne⟩
          omega
      rw [hE0, Set.ncard_empty] at hU_gt
      omega
    have h2E : α * U.card ≤ 2 * (G.induce (U : Set V)).edgeSet.ncard := by
      have h1 : (α - 1) * (U.card - 1) + 1 ≤ (G.induce (U : Set V)).edgeSet.ncard := hU_gt
      have h2 : U.card - 1 + α ≤ (G.induce (U : Set V)).edgeSet.ncard + 1 :=
        le_trans (Nat.add_le_add_left harb_U _) harb_help
      have h3 : (α - 1) * (U.card - 1) + (U.card - 1) = α * (U.card - 1) := by
        calc (α - 1) * (U.card - 1) + (U.card - 1)
            = (α - 1 + 1) * (U.card - 1) := by ring
          _ = α * (U.card - 1) := by rw [Nat.sub_add_cancel hα1]
      have h4 : α * (U.card - 1) + α = α * U.card := by
        calc α * (U.card - 1) + α = α * (U.card - 1 + 1) := by ring
          _ = α * U.card := by rw [Nat.sub_add_cancel (by omega : 1 ≤ U.card)]
      omega
    -- Apply Lemma 4 (exists_induce_minDeg_ge_half_avg) to G[U].
    have : Nonempty (U : Set V) := Fintype.card_pos_iff.mp (by rw [hcard_U_set]; omega)
    obtain ⟨W', hW'_ne, hW'_deg⟩ := exists_induce_minDeg_ge_half_avg (G.induce (U : Set V))
    have hρ_ge : (α : ℝ) ≤
        (∑ u : (U : Set V), (((G.induce (U : Set V)).neighborSet u).ncard : ℝ)) /
          (Fintype.card (U : Set V) : ℝ) := by
      have hUpos : (0 : ℝ) < (Fintype.card (U : Set V) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := (U : Set V))
      rw [le_div_iff₀ hUpos]
      have hsum : (∑ u : (U : Set V), ((G.induce (U : Set V)).neighborSet u).ncard) =
          2 * (G.induce (U : Set V)).edgeSet.ncard := by
        have h1 : ∀ u : (U : Set V), ((G.induce (U : Set V)).neighborSet u).ncard =
            (G.induce (U : Set V)).degree u := fun u ↦
          ncard_neighborSet_eq_degree (G.induce (U : Set V)) u
        simp_rw [h1]
        rw [← (G.induce (U : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
        exact (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges
      have hsum_r : (∑ u : (U : Set V), (((G.induce (U : Set V)).neighborSet u).ncard : ℝ)) =
          2 * ((G.induce (U : Set V)).edgeSet.ncard : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hsum
        simpa [Nat.cast_sum, Nat.cast_mul] using this
      rw [hsum_r, hcard_U_set]
      exact_mod_cast h2E
    let W : Finset V := W'.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨W, hW'_ne.map, fun w ↦ ?_⟩
    have hw_mem : w.1 ∈ W := w.2
    obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_map.mp hw_mem
    let w' : W' := ⟨u, hu_mem⟩
    have hdeg_eq : ((G.induce (W : Set V)).neighborSet w).ncard =
        (((G.induce (U : Set V)).induce (W' : Set (U : Set V))).neighborSet w').ncard := by
      refine Set.ncard_congr (fun x _ ↦ ⟨(Finset.mem_map.mp x.2).choose,
        (Finset.mem_map.mp x.2).choose_spec.1⟩) ?_ ?_ ?_
      · intro x hx
        have hspec := (Finset.mem_map.mp x.2).choose_spec.2
        change G.Adj u.1 (Finset.mem_map.mp x.2).choose.1
        have h1 : G.Adj w.1 x.1 := hx
        rwa [← hu_eq, ← hspec] at h1
      · intro x₁ x₂ _ _ h
        have h1 := (Finset.mem_map.mp x₁.2).choose_spec.2
        have h2 := (Finset.mem_map.mp x₂.2).choose_spec.2
        have hc : (Finset.mem_map.mp x₁.2).choose.1 = (Finset.mem_map.mp x₂.2).choose.1 :=
          congrArg (fun z : W' ↦ z.1.1) h
        exact Subtype.ext (by dsimp at h1 h2; rw [← h1, ← h2, hc])
      · intro y hy
        have hym : y.1.1 ∈ W := Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩
        have hadj : G.Adj w.1 y.1.1 := by
          have h1 : G.Adj u.1 y.1.1 := hy
          rwa [← hu_eq]
        refine ⟨⟨y.1.1, hym⟩, hadj, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        exact (Finset.mem_map.mp hym).choose_spec.2
    rw [hdeg_eq]
    have h1 := hW'_deg w'
    linarith


end Papers.arxiv_2304_08892
