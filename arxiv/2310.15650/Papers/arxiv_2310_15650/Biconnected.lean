/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxin Ma, Hongliang Lu, "A
   characterization on orientations of graphs avoiding given lists on out-degrees",
   arXiv:2310.15650, https://arxiv.org/abs/2310.15650v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15650/README.md.
-/

public import Papers.arxiv_2310_15650.WalkFlip
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Section 2: Orientations of 2-Connected Dense Graphs

This module formalizes Section 2 of Xinxin Ma and Hongliang Lu, *A characterization on orientations
of graphs avoiding given lists on out-degrees* (`arXiv:2310.15650v1`):

* `lemma_prop1`: any dense pair `(G, H)` admits an orientation feasible outside a
  chosen vertex `u` (along with `lemma_prop1_of_step` for localized density off `u`).
* `observation_ob1_i`, `observation_ob1_ii`, `observation_ob1_iii`, `observation_ob1`: basic
  properties of `D^+_{G,H}(u)`.
* `lemma_prop_parity2`: for any non-cut vertex `u`, `D^+_{G,H}(u)` either
  contains two consecutive integers or consists of all odd or all even integers in `[0, d_G(u)]`
  (along with `lemma_prop_parity2_of_step` for localized density off `u`, used on component blocks
  `compInduced G x C` in Section 3).
* `lemma_2_conn_parity`: if `(G, H)` is dense and admits no
  `H`-orientation, every non-cut vertex has fixed parity.
* `theorem_3`: characterization of `H`-orientations on 2-connected dense graphs via
  all vertices having fixed parity and `|V^1| ≡ e(G) [MOD 2]`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Lemma `\label{prop1}` (`L140-159`): `lemma_prop1`, `lemma_prop1_of_step`.
* Observation `\label{Ob1}` (`L167-175`): `observation_ob1`, `observation_ob1_i`,
  `observation_ob1_ii`, `observation_ob1_iii`.
* Lemma `\label{prop_parity2}` (`L178-202`): `lemma_prop_parity2`, `lemma_prop_parity2_of_step`.
* Lemma `\label{2-conn-parity}` (`L203-210`): `lemma_2_conn_parity`.
* Theorem `\label{3}` (`L212-226`): `theorem_3`, `theorem_3_of_forall_not_isCutVertex`.

## Formalization Notes

None.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

section PrefixHelper

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Given a simple path `P : G.Walk a b` and a vertex `v ≠ a` on `P` satisfying `Bad v`, extracts
the first vertex `x ≠ a` on `P` satisfying `Bad x` together with the prefix subpath `Q : Walk a x`
whose internal vertices satisfy `¬ Bad`. -/
private lemma exists_prefix_first_bad [G.Loopless] {a b : α} {P : G.Walk a b} (hP : P.IsPath)
    (Bad : V(G) → Prop) (hex : ∃ v : V(G), v.1 ∈ P.support ∧ v.1 ≠ a ∧ Bad v) :
    ∃ (x : V(G)) (Q : G.Walk a x.1),
      Q.IsPath ∧ x.1 ≠ a ∧ Bad x ∧
        (∀ f ∈ Q.edges, f ∈ P.edges) ∧
        (∀ z ∈ Q.support, z ∈ P.support) ∧
        ((∀ hbV : b ∈ V(G), ¬ Bad ⟨b, hbV⟩) → b ∉ Q.support) ∧
        (∀ z : V(G), z.1 ∈ Q.support → z.1 ≠ a → z ≠ x → ¬ Bad z) := by
  classical
  induction P with
  | nil =>
    obtain ⟨v, hv, hne, _⟩ := hex
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv hne
  | @cons a y b e hxy q ih =>
    have hq : q.IsPath := ((Walk.isPath_cons e hxy q).mp hP).1
    have ha_not_q : a ∉ q.support := ((Walk.isPath_cons e hxy q).mp hP).2
    have hab_ne : a ≠ b := fun heq ↦ ha_not_q (heq ▸ q.end_mem_support)
    have hyV : y ∈ V(G) := hxy.right_mem
    by_cases hyBad : Bad ⟨y, hyV⟩
    · refine ⟨⟨y, hyV⟩, hxy.toWalk, (IsLink.isPath_toWalk_iff hxy).mpr hxy.ne, hxy.ne.symm,
        hyBad, ?_, ?_, ?_, ?_⟩
      · intro f hf
        rw [IsLink.edges_toWalk, List.mem_singleton] at hf
        subst hf
        rw [Walk.edges_cons]
        exact List.mem_cons_self
      · intro z hz
        rw [IsLink.support_toWalk] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [Walk.support_cons]
        rcases hz with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ q.start_mem_support
      · intro hb hz
        rw [IsLink.support_toWalk] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hab_ne rfl
        · exact hb hyV hyBad
      · intro z hz hza hzx
        rw [IsLink.support_toWalk] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact absurd rfl hza
        · exact absurd (Subtype.ext rfl) hzx
    · have hex_q : ∃ v : V(G), v.1 ∈ q.support ∧ v.1 ≠ y ∧ Bad v := by
        obtain ⟨v, hvP, hva, hvBad⟩ := hex
        rw [Walk.support_cons, List.mem_cons] at hvP
        have hvq : v.1 ∈ q.support := hvP.resolve_left hva
        have hvy : v.1 ≠ y := fun heq ↦ hyBad ((Subtype.ext heq : v = ⟨y, hyV⟩) ▸ hvBad)
        exact ⟨v, hvq, hvy, hvBad⟩
      obtain ⟨x, Q', hQ', hxne, hxBad, hQ'e, hQ's, hQ'b, hQ'int⟩ := ih hq hex_q
      have ha_not_Q' : a ∉ Q'.support := fun hmem ↦ ha_not_q (hQ's a hmem)
      let Q : G.Walk a x.1 := Walk.cons e hxy Q'
      have hQ : Q.IsPath := (Walk.isPath_cons e hxy Q').mpr ⟨hQ', ha_not_Q'⟩
      refine ⟨x, Q, hQ, fun heq ↦ ha_not_Q' (heq ▸ Q'.end_mem_support), hxBad, ?_, ?_, ?_, ?_⟩
      · intro f hf
        simp only [Q, Walk.edges_cons, List.mem_cons] at hf ⊢
        rcases hf with rfl | hf'
        · exact Or.inl rfl
        · exact Or.inr (hQ'e f hf')
      · intro z hz
        simp only [Q, Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hQ's z hz')
      · intro hb hz
        simp only [Q, Walk.support_cons, List.mem_cons] at hz
        rcases hz with heq | hz'
        · exact hab_ne heq.symm
        · exact (hQ'b hb) hz'
      · intro z hz hza hzx
        simp only [Q, Walk.support_cons, List.mem_cons] at hz
        have hzQ' : z.1 ∈ Q'.support := hz.resolve_left hza
        by_cases hzy : z.1 = y
        · exact (Subtype.ext hzy : z = ⟨y, hyV⟩) ▸ hyBad
        · exact hQ'int z hzQ' hzy hzx

end PrefixHelper

section Section2Lemmas

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma outdegree_le_degree [Fintype E(G)] (o : G.Orientation) (v : V(G)) :
    o.outdegree v ≤ G.degree v.1 := by
  have h := o.indegree_add_outdegree_eq_degree v
  omega

/-- Localization of Lemma `\label{prop1}` requiring the dense step property only at vertices
`v ≠ u`. -/
theorem lemma_prop1_of_step (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (hconn : G.Connected) (H : V(G) → Set ℕ) (u : V(G))
    (hstep : ∀ v : V(G), v ≠ u → ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v) :
    ∃ o : G.Orientation, ∀ v : V(G), v ≠ u → o.outdegree v ∈ H v := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let badFinset : G.Orientation → Finset V(G) := fun o ↦
    Finset.univ.filter fun v ↦ v ≠ u ∧ o.outdegree v ∉ H v
  let cardSet : Set ℕ := {k : ℕ | ∃ o : G.Orientation, (badFinset o).card = k}
  have hne : cardSet.Nonempty := ⟨_, Graph.Orientation.ofEdgeEnds G, rfl⟩
  let _ : DecidablePred (· ∈ cardSet) := Classical.decPred _
  obtain ⟨o, ho_card⟩ := Nat.find_spec hne
  have ho_min : ∀ o' : G.Orientation, (badFinset o).card ≤ (badFinset o').card := by
    intro o'
    rw [ho_card]
    exact Nat.find_min' hne ⟨o', rfl⟩
  by_cases hempty : badFinset o = ∅
  · refine ⟨o, fun v hv ↦ ?_⟩
    by_contra hnout
    have hmem : v ∈ badFinset o := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hnout⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  · exfalso
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hv₀_spec := (Finset.mem_filter.mp hv₀).2
    obtain ⟨P₀, hP₀⟩ := (hconn.reachable u.2 v₀.2).exists_isPath
    obtain ⟨v, P, hP, hvu, hv_bad, -, -, -, hP_good⟩ :=
      exists_prefix_first_bad hP₀ (fun z ↦ o.outdegree z ∉ H z)
        ⟨v₀, P₀.end_mem_support, fun heq ↦ hv₀_spec.1 (Subtype.ext heq), hv₀_spec.2⟩
    have hv_ne : v ≠ u := fun heq ↦ hvu (congrArg Subtype.val heq)
    let o₁ := o.flipEdges {e | e ∈ P.edges}
    have hP_rev : P.reverse.IsPath := (Walk.isPath_reverse P).mpr hP
    obtain ⟨x, Q, hQ, hxv, hx_bad, hQP_rev, hQs_rev, -, hQ_good⟩ :=
      exists_prefix_first_bad hP_rev (fun z ↦ z = u ∨ o₁.outdegree z ∉ H z)
        ⟨u, P.reverse.end_mem_support, hvu.symm, Or.inl rfl⟩
    have hQP : ∀ f ∈ Q.edges, f ∈ P.edges := by
      intro f hf
      have hf' := hQP_rev f hf
      rwa [Walk.edges_reverse, List.mem_reverse] at hf'
    let o₂ := o.flipEdges {e | e ∈ Q.edges}
    have hsub_PQ : {e : β | e ∈ Q.edges} ⊆ {e : β | e ∈ P.edges} := fun _ hf ↦ hQP _ hf
    have ho₂_v : o₂.outdegree v ∈ H v := by
      have hinc1 : incidentEdgeCountIn G {e | e ∈ Q.edges} v = 1 :=
        incidentEdgeCountIn_isPath_endpoints G hQ hxv.symm v (Or.inl rfl)
      have hdiff := outdegree_flipEdges_abs_eq_one_of_incident_one G o {e | e ∈ Q.edges} v hinc1
      exact mem_of_notMem_of_abs_eq_one (hstep v hv_ne)
        (outdegree_le_degree o v) (outdegree_le_degree o₂ v) hv_bad hdiff
    have ho₂_good : ∀ w : V(G), w ≠ u → o.outdegree w ∈ H w → o₂.outdegree w ∈ H w := by
      intro w hwu hwH
      by_cases hwQ : w.1 ∈ Q.support
      · by_cases hwx : w = x
        · subst hwx
          rcases hx_bad with rfl | hx_nout
          · exact absurd rfl hwu
          · have hincQ : incidentEdgeCountIn G {e | e ∈ Q.edges} w = 1 :=
              incidentEdgeCountIn_isPath_endpoints G hQ hxv.symm w (Or.inr rfl)
            have hwP_rev : w.1 ∈ P.reverse.support := hQs_rev w.1 Q.end_mem_support
            have hwP : w.1 ∈ P.support := by
              rwa [Walk.support_reverse, List.mem_reverse] at hwP_rev
            have hwv_ne : w.1 ≠ v.1 := fun heq ↦ hxv (congrArg Subtype.val (Subtype.ext heq))
            have hwu_ne : w.1 ≠ u.1 := fun heq ↦ hwu (Subtype.ext heq)
            have hincP : incidentEdgeCountIn G {e | e ∈ P.edges} w = 2 :=
              incidentEdgeCountIn_isPath_internal G hP w hwu_ne hwv_ne hwP
            have hdiff := outdegree_flipEdges_midpoint G o hsub_PQ w hincQ hincP
            exact mem_of_notMem_of_abs_eq_one (hstep w hwu)
              (outdegree_le_degree o₁ w) (outdegree_le_degree o₂ w) hx_nout hdiff
        · have hwv_ne : w.1 ≠ v.1 := fun heq ↦ hv_bad ((Subtype.ext heq) ▸ hwH)
          have hnot_bad := hQ_good w hwQ hwv_ne hwx
          have hwu_bad : w ≠ u := hwu
          have hw_o₁ : o₁.outdegree w ∈ H w := by
            by_contra hnout
            exact hnot_bad (Or.inr hnout)
          have hincQ : incidentEdgeCountIn G {e | e ∈ Q.edges} w = 2 :=
            incidentEdgeCountIn_isPath_internal G hQ w hwv_ne
              (fun heq ↦ hwx (Subtype.ext heq)) hwQ
          have hwP_rev : w.1 ∈ P.reverse.support := hQs_rev w.1 hwQ
          have hwP : w.1 ∈ P.support := by
            rwa [Walk.support_reverse, List.mem_reverse] at hwP_rev
          have hwu_ne : w.1 ≠ u.1 := fun heq ↦ hwu_bad (Subtype.ext heq)
          have hincP : incidentEdgeCountIn G {e | e ∈ P.edges} w = 2 :=
            incidentEdgeCountIn_isPath_internal G hP w hwu_ne hwv_ne hwP
          have heq := outdegree_flipEdges_eq_of_subset_of_incident_eq G o hsub_PQ w
            (hincQ.trans hincP.symm)
          rwa [heq]
      · have hinc0 : incidentEdgeCountIn G {e | e ∈ Q.edges} w = 0 :=
          incidentEdgeCountIn_isPath_notMem G hQ w hwQ
        rwa [outdegree_flipEdges_eq_of_incident_zero G o {e | e ∈ Q.edges} w hinc0]
    have hsub_bad : badFinset o₂ ⊆ badFinset o := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, hw.2.1, fun hwH ↦ hw.2.2 (ho₂_good w hw.2.1 hwH)⟩
    have hv_in : v ∈ badFinset o := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, hv_bad⟩
    have hv_not : v ∉ badFinset o₂ := fun hmem ↦ (Finset.mem_filter.mp hmem).2.2 ho₂_v
    have hlt : (badFinset o₂).card < (badFinset o).card :=
      Finset.card_lt_card ⟨hsub_bad, fun hsup ↦ hv_not (hsup hv_in)⟩
    exact absurd (ho_min o₂) (not_le_of_gt hlt)

/-- **Lemma `\label{prop1}`**: If `(G, H)` is dense and `u ∈ V(G)`, there exists an orientation `o`
of `G` such that every `v ≠ u` is feasible. -/
theorem lemma_prop1 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (u : V(G)) :
    ∃ o : G.Orientation, ∀ v : V(G), v ≠ u → o.outdegree v ∈ H v :=
  lemma_prop1_of_step G hH.connected H u (fun v _ ↦ hH.step_mem v)

/-- **Observation `\label{Ob1}` (i)**: For a dense pair `(G, H)` and `u ∈ V(G)`, `D^+_{G,H}(u)` is
nonempty. -/
theorem observation_ob1_i (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (u : V(G)) :
    (feasibleOutDegrees G H u).Nonempty := by
  obtain ⟨o, ho⟩ := lemma_prop1 G hH u
  exact ⟨o.outdegree u, (mem_feasibleOutDegrees G).mpr ⟨o, rfl, ho⟩⟩

/-- **Observation `\label{Ob1}` (ii)**: There exists an `H`-orientation of `G` iff
`D^+_{G,H}(u) ∩ H u` is nonempty. -/
theorem observation_ob1_ii (G : Graph α β) [Fintype E(G)] (H : V(G) → Set ℕ) (u : V(G)) :
    HasHOrientation G H ↔ (feasibleOutDegrees G H u ∩ H u).Nonempty := by
  simp_rw [hasHOrientation_def, isHOrientation_def]
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨o.outdegree u, (mem_feasibleOutDegrees G).mpr ⟨o, rfl, fun v _ ↦ ho v⟩, ho u⟩
  · rintro ⟨k, hkD, hku⟩
    rw [mem_feasibleOutDegrees] at hkD
    obtain ⟨o, rfl, ho⟩ := hkD
    refine ⟨o, fun v ↦ ?_⟩
    by_cases hv : v = u
    · exact hv ▸ hku
    · exact ho v hv

/-- **Observation `\label{Ob1}` (iii)**: If `i, i + 1 ∈ D^+_{G,H}(u)` for a dense pair `(G, H)`,
then `G` admits an `H`-orientation. -/
theorem observation_ob1_iii (G : Graph α β) [Fintype E(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (u : V(G)) {i : ℕ}
    (hi : i ∈ feasibleOutDegrees G H u) (hi1 : i + 1 ∈ feasibleOutDegrees G H u) :
    HasHOrientation G H := by
  rw [observation_ob1_ii G H u]
  by_cases hiH : i ∈ H u
  · exact ⟨i, hi, hiH⟩
  · have hi1_le : i + 1 ≤ G.degree u.1 :=
      (feasibleOutDegrees_subset_Icc G H u hi1).2
    exact ⟨i + 1, hi1, hH.step_mem u i hi1_le hiH⟩

/-- Combined statement of **Observation `\label{Ob1}`** (parts (i), (ii), (iii)). -/
theorem observation_ob1 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (u : V(G)) :
    (feasibleOutDegrees G H u).Nonempty ∧
      (HasHOrientation G H ↔ (feasibleOutDegrees G H u ∩ H u).Nonempty) ∧
      (∀ i : ℕ, i ∈ feasibleOutDegrees G H u → i + 1 ∈ feasibleOutDegrees G H u →
        HasHOrientation G H) :=
  ⟨observation_ob1_i G hH u, observation_ob1_ii G H u,
    fun _ hi hi1 ↦ observation_ob1_iii G hH u hi hi1⟩

private lemma flip_subpath_of_cycle_feasible [G.Loopless] [Fintype E(G)]
    (H : V(G) → Set ℕ) (u : V(G))
    (hstep : ∀ v : V(G), v ≠ u → ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v)
    (o : G.Orientation) (ho : ∀ v : V(G), v ≠ u → o.outdegree v ∈ H v)
    {w₁ : α} {e₁ : E(G)} (h₁ : G.IsLink e₁.1 u.1 w₁) {p : G.Walk w₁ u.1}
    {c : G.Walk u.1 u.1} (hc_eq : c = Walk.cons e₁.1 h₁ p) (hc : c.IsCycle)
    {x : V(G)} (hx_ne : x ≠ u) (Q' : G.Walk w₁ x.1) (hQ' : Q'.IsPath)
    (hu_not_Q' : u.1 ∉ Q'.support) (he₁_not_Q' : e₁.1 ∉ Q'.edges)
    (hQ'e : ∀ f ∈ Q'.edges, f ∈ p.edges) (hQ's : ∀ z ∈ Q'.support, z ∈ p.support)
    (hx_bad : (o.flipEdges {f | f ∈ c.edges}).outdegree x ∉ H x)
    (hQ'_good : ∀ z : V(G), z.1 ∈ Q'.support → z ≠ x →
      (o.flipEdges {f | f ∈ c.edges}).outdegree z ∈ H z) :
    let Q := Walk.cons e₁.1 h₁ Q'
    let o' := o.flipEdges {f | f ∈ Q.edges}
    (∀ z : V(G), z ≠ u → o'.outdegree z ∈ H z) ∧
      (o.head e₁ = u → o'.outdegree u = o.outdegree u + 1) ∧
      (o.tail e₁ = u → o'.outdegree u = o.outdegree u - 1) := by
  let Q : G.Walk u.1 x.1 := Walk.cons e₁.1 h₁ Q'
  let o' := o.flipEdges {f | f ∈ Q.edges}
  have hQ : Q.IsPath := (Walk.isPath_cons e₁.1 h₁ Q').mpr ⟨hQ', hu_not_Q'⟩
  have hux_ne : u.1 ≠ x.1 := fun heq ↦ hx_ne (Subtype.ext heq.symm)
  have hsub_Qc : {f : β | f ∈ Q.edges} ⊆ {f : β | f ∈ c.edges} := by
    intro f hf
    rw [hc_eq]
    simp only [Set.mem_ofPred_eq, Q, Walk.edges_cons, List.mem_cons] at hf ⊢
    rcases hf with rfl | hf'
    · exact Or.inl rfl
    · exact Or.inr (hQ'e f hf')
  have hsub_Qs : ∀ z ∈ Q.support, z ∈ c.support := by
    intro z hz
    rw [hc_eq]
    simp only [Q, Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | hz'
    · exact Or.inl rfl
    · exact Or.inr (hQ's z hz')
  refine ⟨fun z hzu ↦ ?_, fun hh ↦ ?_, fun ht ↦ ?_⟩
  · by_cases hzQ : z.1 ∈ Q.support
    · by_cases hzx : z = x
      · subst hzx
        have hincQ : incidentEdgeCountIn G {f | f ∈ Q.edges} z = 1 :=
          incidentEdgeCountIn_isPath_endpoints G hQ hux_ne z (Or.inr rfl)
        have hincC : incidentEdgeCountIn G {f | f ∈ c.edges} z = 2 :=
          incidentEdgeCountIn_isCycle_of_mem G hc (hsub_Qs z.1 hzQ)
        have hdiff := outdegree_flipEdges_midpoint G o hsub_Qc z hincQ hincC
        exact mem_of_notMem_of_abs_eq_one (hstep z hzu)
          (outdegree_le_degree (o.flipEdges {f | f ∈ c.edges}) z)
          (outdegree_le_degree o' z) hx_bad hdiff
      · have hzu_ne : z.1 ≠ u.1 := fun heq ↦ hzu (Subtype.ext heq)
        have hzx_ne : z.1 ≠ x.1 := fun heq ↦ hzx (Subtype.ext heq)
        have hzQ' : z.1 ∈ Q'.support := by
          simp only [Q, Walk.support_cons, List.mem_cons] at hzQ
          exact hzQ.resolve_left hzu_ne
        have hz_good := hQ'_good z hzQ' hzx
        have hincQ : incidentEdgeCountIn G {f | f ∈ Q.edges} z = 2 :=
          incidentEdgeCountIn_isPath_internal G hQ z hzu_ne hzx_ne hzQ
        have hincC : incidentEdgeCountIn G {f | f ∈ c.edges} z = 2 :=
          incidentEdgeCountIn_isCycle_of_mem G hc (hsub_Qs z.1 hzQ)
        have heq := outdegree_flipEdges_eq_of_subset_of_incident_eq G o hsub_Qc z
          (hincQ.trans hincC.symm)
        rwa [heq]
    · have hinc0 : incidentEdgeCountIn G {f | f ∈ Q.edges} z = 0 :=
        incidentEdgeCountIn_isPath_notMem G hQ z hzQ
      rw [show o'.outdegree z = o.outdegree z from
        outdegree_flipEdges_eq_of_incident_zero G o {f | f ∈ Q.edges} z hinc0]
      exact ho z hzu
  · exact outdegree_flipEdges_cons_start_head G o h₁ Q' hu_not_Q' he₁_not_Q' hh
  · exact outdegree_flipEdges_cons_start_tail G o h₁ Q' hu_not_Q' he₁_not_Q' ht

private lemma prop_parity2_claim1 [G.Loopless] [Fintype E(G)]
    (H : V(G) → Set ℕ) (u : V(G))
    (hstep : ∀ v : V(G), v ≠ u → ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v)
    (hnotcut : ¬ G.IsCutVertex u.1) {i : ℕ}
    (hi : i ∈ feasibleOutDegrees G H u) (hi1 : i + 1 ∉ feasibleOutDegrees G H u)
    (hi2 : i + 2 ≤ G.degree u.1) :
    i + 2 ∈ feasibleOutDegrees G H u := by
  classical
  rw [mem_feasibleOutDegrees] at hi
  obtain ⟨o, ho_deg, ho_feas⟩ := hi
  have hin : 2 ≤ o.indegree u := by
    have hsum := o.indegree_add_outdegree_eq_degree u
    omega
  rw [o.indegree_def] at hin
  have hlt : 1 < (Finset.univ.filter fun e : E(G) ↦ o.head e = u).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hlt
  have hh₁ : o.head e₁ = u := (Finset.mem_filter.mp he₁).2
  have hh₂ : o.head e₂ = u := (Finset.mem_filter.mp he₂).2
  have hinc₁ : G.Inc e₁.1 u.1 := hh₁ ▸ o.head_inc e₁
  have hinc₂ : G.Inc e₂.1 u.1 := hh₂ ▸ o.head_inc e₂
  obtain ⟨w₁, h₁, p, hp, he₁_not, he₂_mem, hc⟩ :=
    exists_cycle_through_two_edges_of_not_isCutVertex hnotcut hne hinc₁ hinc₂
  let c : G.Walk u.1 u.1 := Walk.cons e₁.1 h₁ p
  let oC := o.flipEdges {f | f ∈ c.edges}
  by_cases hfeas : ∀ z : V(G), z ≠ u → oC.outdegree z ∈ H z
  · refine (mem_feasibleOutDegrees G).mpr ⟨oC, ?_, hfeas⟩
    have he₁_c : e₁.1 ∈ c.edges := by rw [Walk.edges_cons]; exact List.mem_cons_self
    have he₂_c : e₂.1 ∈ c.edges := by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he₂_mem
    have hbase := (outdegree_flipEdges_cycle_base G o hc hne he₁_c he₂_c hinc₁ hinc₂).1 hh₁ hh₂
    change oC.outdegree u = i + 2
    rw [hbase, ho_deg]
  · exfalso
    push Not at hfeas
    obtain ⟨v₀, hv₀_ne, hv₀_bad⟩ := hfeas
    have hv₀_c : v₀.1 ∈ c.support := by
      by_contra hv₀_not
      have hinc0 : incidentEdgeCountIn G {f | f ∈ c.edges} v₀ = 0 :=
        incidentEdgeCountIn_isCycle_of_notMem G hc hv₀_not
      have heq := outdegree_flipEdges_eq_of_incident_zero G o {f | f ∈ c.edges} v₀ hinc0
      exact hv₀_bad (heq ▸ ho_feas v₀ hv₀_ne)
    let w₁V : V(G) := ⟨w₁, h₁.right_mem⟩
    have hw₁u : w₁V ≠ u := fun heq ↦ h₁.ne (congrArg Subtype.val heq).symm
    by_cases hw₁_bad : oC.outdegree w₁V ∉ H w₁V
    · have hsub := flip_subpath_of_cycle_feasible H u hstep o ho_feas h₁ rfl hc hw₁u
        (Walk.nil : G.Walk w₁ w₁) (Walk.isPath_iff_nil.mpr .nil) (by simp [h₁.ne]) (by simp)
        (fun _ hf ↦ False.elim (by simp at hf))
        (fun z hz ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ p.start_mem_support)
        hw₁_bad (fun z hz hzw ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact absurd (Subtype.ext hz) hzw)
      refine hi1 ((mem_feasibleOutDegrees G).mpr
        ⟨o.flipEdges {f | f ∈ (Walk.cons e₁.1 h₁ Walk.nil).edges}, ?_, hsub.1⟩)
      rw [hsub.2.1 hh₁, ho_deg]
    · have hv₀_p : v₀.1 ∈ p.support := by
        simp only [c, Walk.support_cons, List.mem_cons] at hv₀_c
        exact hv₀_c.resolve_left (fun heq ↦ hv₀_ne (Subtype.ext heq))
      have hv₀_w₁ : v₀.1 ≠ w₁ := fun heq ↦ hw₁_bad ((Subtype.ext heq : v₀ = w₁V) ▸ hv₀_bad)
      let Bad : V(G) → Prop := fun z ↦ z ≠ u ∧ oC.outdegree z ∉ H z
      obtain ⟨x, Q', hQ', -, hx_bad, hQ'e, hQ's, hQ'b, hQ'int⟩ :=
        exists_prefix_first_bad hp Bad ⟨v₀, hv₀_p, hv₀_w₁, hv₀_ne, hv₀_bad⟩
      have hu_not_Q' : u.1 ∉ Q'.support := hQ'b (fun _ hbad ↦ hbad.1 rfl)
      have he₁_not_Q' : e₁.1 ∉ Q'.edges := fun hf ↦ he₁_not (hQ'e e₁.1 hf)
      have hQ'_good : ∀ z : V(G), z.1 ∈ Q'.support → z ≠ x → oC.outdegree z ∈ H z := by
        intro z hz hzx
        by_cases hzw₁ : z.1 = w₁
        · exact (Subtype.ext hzw₁ : z = w₁V) ▸ (not_not.mp hw₁_bad)
        · by_cases hzu : z = u
          · exact absurd (hzu ▸ hz) hu_not_Q'
          · have hnb := hQ'int z hz hzw₁ hzx
            by_contra hnout
            exact hnb ⟨hzu, hnout⟩
      have hsub := flip_subpath_of_cycle_feasible H u hstep o ho_feas h₁ rfl hc hx_bad.1
        Q' hQ' hu_not_Q' he₁_not_Q' hQ'e hQ's hx_bad.2 hQ'_good
      refine hi1 ((mem_feasibleOutDegrees G).mpr
        ⟨o.flipEdges {f | f ∈ (Walk.cons e₁.1 h₁ Q').edges}, ?_, hsub.1⟩)
      rw [hsub.2.1 hh₁, ho_deg]

private lemma prop_parity2_claim2 [G.Loopless] [Fintype E(G)]
    (H : V(G) → Set ℕ) (u : V(G))
    (hstep : ∀ v : V(G), v ≠ u → ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v)
    (hnotcut : ¬ G.IsCutVertex u.1) {i : ℕ}
    (hi : i ∈ feasibleOutDegrees G H u) (hi1 : i - 1 ∉ feasibleOutDegrees G H u)
    (hi2 : 2 ≤ i) :
    i - 2 ∈ feasibleOutDegrees G H u := by
  classical
  rw [mem_feasibleOutDegrees] at hi
  obtain ⟨o, ho_deg, ho_feas⟩ := hi
  have hout : 2 ≤ o.outdegree u := by omega
  rw [o.outdegree_def] at hout
  have hlt : 1 < (Finset.univ.filter fun e : E(G) ↦ o.tail e = u).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hlt
  have ht₁ : o.tail e₁ = u := (Finset.mem_filter.mp he₁).2
  have ht₂ : o.tail e₂ = u := (Finset.mem_filter.mp he₂).2
  have hinc₁ : G.Inc e₁.1 u.1 := ht₁ ▸ o.tail_inc e₁
  have hinc₂ : G.Inc e₂.1 u.1 := ht₂ ▸ o.tail_inc e₂
  obtain ⟨w₁, h₁, p, hp, he₁_not, he₂_mem, hc⟩ :=
    exists_cycle_through_two_edges_of_not_isCutVertex hnotcut hne hinc₁ hinc₂
  let c : G.Walk u.1 u.1 := Walk.cons e₁.1 h₁ p
  let oC := o.flipEdges {f | f ∈ c.edges}
  by_cases hfeas : ∀ z : V(G), z ≠ u → oC.outdegree z ∈ H z
  · refine (mem_feasibleOutDegrees G).mpr ⟨oC, ?_, hfeas⟩
    have he₁_c : e₁.1 ∈ c.edges := by rw [Walk.edges_cons]; exact List.mem_cons_self
    have he₂_c : e₂.1 ∈ c.edges := by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he₂_mem
    have hbase := (outdegree_flipEdges_cycle_base G o hc hne he₁_c he₂_c hinc₁ hinc₂).2 ht₁ ht₂
    change oC.outdegree u = i - 2
    rw [hbase, ho_deg]
  · exfalso
    push Not at hfeas
    obtain ⟨v₀, hv₀_ne, hv₀_bad⟩ := hfeas
    have hv₀_c : v₀.1 ∈ c.support := by
      by_contra hv₀_not
      have hinc0 : incidentEdgeCountIn G {f | f ∈ c.edges} v₀ = 0 :=
        incidentEdgeCountIn_isCycle_of_notMem G hc hv₀_not
      have heq := outdegree_flipEdges_eq_of_incident_zero G o {f | f ∈ c.edges} v₀ hinc0
      exact hv₀_bad (heq ▸ ho_feas v₀ hv₀_ne)
    let w₁V : V(G) := ⟨w₁, h₁.right_mem⟩
    have hw₁u : w₁V ≠ u := fun heq ↦ h₁.ne (congrArg Subtype.val heq).symm
    by_cases hw₁_bad : oC.outdegree w₁V ∉ H w₁V
    · have hsub := flip_subpath_of_cycle_feasible H u hstep o ho_feas h₁ rfl hc hw₁u
        (Walk.nil : G.Walk w₁ w₁) (Walk.isPath_iff_nil.mpr .nil) (by simp [h₁.ne]) (by simp)
        (fun _ hf ↦ False.elim (by simp at hf))
        (fun z hz ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ p.start_mem_support)
        hw₁_bad (fun z hz hzw ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact absurd (Subtype.ext hz) hzw)
      refine hi1 ((mem_feasibleOutDegrees G).mpr
        ⟨o.flipEdges {f | f ∈ (Walk.cons e₁.1 h₁ Walk.nil).edges}, ?_, hsub.1⟩)
      rw [hsub.2.2 ht₁, ho_deg]
    · have hv₀_p : v₀.1 ∈ p.support := by
        simp only [c, Walk.support_cons, List.mem_cons] at hv₀_c
        exact hv₀_c.resolve_left (fun heq ↦ hv₀_ne (Subtype.ext heq))
      have hv₀_w₁ : v₀.1 ≠ w₁ := fun heq ↦ hw₁_bad ((Subtype.ext heq : v₀ = w₁V) ▸ hv₀_bad)
      let Bad : V(G) → Prop := fun z ↦ z ≠ u ∧ oC.outdegree z ∉ H z
      obtain ⟨x, Q', hQ', -, hx_bad, hQ'e, hQ's, hQ'b, hQ'int⟩ :=
        exists_prefix_first_bad hp Bad ⟨v₀, hv₀_p, hv₀_w₁, hv₀_ne, hv₀_bad⟩
      have hu_not_Q' : u.1 ∉ Q'.support := hQ'b (fun _ hbad ↦ hbad.1 rfl)
      have he₁_not_Q' : e₁.1 ∉ Q'.edges := fun hf ↦ he₁_not (hQ'e e₁.1 hf)
      have hQ'_good : ∀ z : V(G), z.1 ∈ Q'.support → z ≠ x → oC.outdegree z ∈ H z := by
        intro z hz hzx
        by_cases hzw₁ : z.1 = w₁
        · exact (Subtype.ext hzw₁ : z = w₁V) ▸ (not_not.mp hw₁_bad)
        · by_cases hzu : z = u
          · exact absurd (hzu ▸ hz) hu_not_Q'
          · have hnb := hQ'int z hz hzw₁ hzx
            by_contra hnout
            exact hnb ⟨hzu, hnout⟩
      have hsub := flip_subpath_of_cycle_feasible H u hstep o ho_feas h₁ rfl hc hx_bad.1
        Q' hQ' hu_not_Q' he₁_not_Q' hQ'e hQ's hx_bad.2 hQ'_good
      refine hi1 ((mem_feasibleOutDegrees G).mpr
        ⟨o.flipEdges {f | f ∈ (Walk.cons e₁.1 h₁ Q').edges}, ?_, hsub.1⟩)
      rw [hsub.2.2 ht₁, ho_deg]

/-- Localization of Lemma `\label{prop_parity2}` requiring the dense step property only at vertices
`v ≠ u`. -/
theorem lemma_prop_parity2_of_step (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    (hconn : G.Connected) (H : V(G) → Set ℕ) (u : V(G))
    (hstep : ∀ v : V(G), v ≠ u → ∀ i : ℕ, i + 1 ≤ G.degree v.1 → i ∉ H v → i + 1 ∈ H v)
    (hnotcut : ¬ G.IsCutVertex u.1) :
    (∃ i, i ∈ feasibleOutDegrees G H u ∧ i + 1 ∈ feasibleOutDegrees G H u) ∨
      feasibleOutDegrees G H u = {k ∈ Set.Icc 0 (G.degree u.1) | Odd k} ∨
      feasibleOutDegrees G H u = {k ∈ Set.Icc 0 (G.degree u.1) | Even k} := by
  by_cases hconsec : ∃ i, i ∈ feasibleOutDegrees G H u ∧ i + 1 ∈ feasibleOutDegrees G H u
  · exact Or.inl hconsec
  · right
    let d := G.degree u.1
    obtain ⟨o₀, ho₀⟩ := lemma_prop1_of_step G hconn H u hstep
    let i₀ := o₀.outdegree u
    have hi₀ : i₀ ∈ feasibleOutDegrees G H u := (mem_feasibleOutDegrees G).mpr ⟨o₀, rfl, ho₀⟩
    have hi₀_le : i₀ ≤ d := (feasibleOutDegrees_subset_Icc G H u hi₀).2
    have hstep_up : ∀ a m : ℕ, a ∈ feasibleOutDegrees G H u → a + 2 * m ≤ d →
        a + 2 * m ∈ feasibleOutDegrees G H u := by
      intro a m ha hm
      induction m with
      | zero => simpa using ha
      | succ m ih =>
        have ha2m : a + 2 * m ∈ feasibleOutDegrees G H u := ih (by omega)
        have hnot1 : a + 2 * m + 1 ∉ feasibleOutDegrees G H u :=
          fun h ↦ hconsec ⟨a + 2 * m, ha2m, h⟩
        have hclaim := prop_parity2_claim1 H u hstep hnotcut ha2m hnot1 (by omega)
        simpa [Nat.mul_succ, Nat.add_assoc] using hclaim
    have hstep_down : ∀ a m : ℕ, a ∈ feasibleOutDegrees G H u → 2 * m ≤ a →
        a - 2 * m ∈ feasibleOutDegrees G H u := by
      intro a m ha hm
      induction m with
      | zero => simpa using ha
      | succ m ih =>
        have ha2m : a - 2 * m ∈ feasibleOutDegrees G H u := ih (by omega)
        have hnot1 : a - 2 * m - 1 ∉ feasibleOutDegrees G H u := by
          intro h
          have hadd : a - 2 * m - 1 + 1 = a - 2 * m := by omega
          exact hconsec ⟨a - 2 * m - 1, h, hadd ▸ ha2m⟩
        have hclaim := prop_parity2_claim2 H u hstep hnotcut ha2m hnot1 (by omega)
        simpa [show a - 2 * (m + 1) = a - 2 * m - 2 by omega] using hclaim
    have hmod_in : ∀ k ∈ feasibleOutDegrees G H u, k % 2 ∈ feasibleOutDegrees G H u := by
      intro k hk
      have h1 := hstep_down k (k / 2) hk (by omega)
      simpa [show k - 2 * (k / 2) = k % 2 by omega] using h1
    have hall_mod : ∀ k ∈ feasibleOutDegrees G H u, k % 2 = i₀ % 2 := by
      intro k hk
      by_contra hne
      have hk_mod : k % 2 ∈ feasibleOutDegrees G H u := hmod_in k hk
      have hi₀_mod : i₀ % 2 ∈ feasibleOutDegrees G H u := hmod_in i₀ hi₀
      have h01 : (k % 2 = 0 ∧ i₀ % 2 = 1) ∨ (k % 2 = 1 ∧ i₀ % 2 = 0) := by omega
      rcases h01 with ⟨hk0, hi1⟩ | ⟨hk1, hi0⟩
      · have h0 : 0 ∈ feasibleOutDegrees G H u := hk0 ▸ hk_mod
        have h1 : 1 ∈ feasibleOutDegrees G H u := hi1 ▸ hi₀_mod
        exact hconsec ⟨0, h0, by simpa using h1⟩
      · have h0 : 0 ∈ feasibleOutDegrees G H u := hi0 ▸ hi₀_mod
        have h1 : 1 ∈ feasibleOutDegrees G H u := hk1 ▸ hk_mod
        exact hconsec ⟨0, h0, by simpa using h1⟩
    have hback_mod : ∀ k ≤ d, k % 2 = i₀ % 2 → k ∈ feasibleOutDegrees G H u := by
      intro k hkd hkpar
      have hi₀_mod : i₀ % 2 ∈ feasibleOutDegrees G H u := hmod_in i₀ hi₀
      have h1 := hstep_up (i₀ % 2) (k / 2) hi₀_mod (by omega)
      simpa [show i₀ % 2 + 2 * (k / 2) = k by omega] using h1
    rcases Nat.mod_two_eq_zero_or_one i₀ with hpar | hpar
    · right
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.even_iff]
      refine ⟨fun hk ↦ ⟨(feasibleOutDegrees_subset_Icc G H u hk).2,
        (hall_mod k hk).trans hpar⟩, fun ⟨hkd, hk0⟩ ↦ hback_mod k hkd (hk0.trans hpar.symm)⟩
    · left
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.odd_iff]
      refine ⟨fun hk ↦ ⟨(feasibleOutDegrees_subset_Icc G H u hk).2,
        (hall_mod k hk).trans hpar⟩, fun ⟨hkd, hk1⟩ ↦ hback_mod k hkd (hk1.trans hpar.symm)⟩

/-- **Lemma `\label{prop_parity2}`**: For a dense pair `(G, H)` and a non-cut vertex `u`,
`D^+_{G,H}(u)` either contains two consecutive integers or consists of all odd or all even
integers in `[0, d_G(u)]`. -/
theorem lemma_prop_parity2 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) {u : V(G)} (hnotcut : ¬ G.IsCutVertex u.1) :
    (∃ i, i ∈ feasibleOutDegrees G H u ∧ i + 1 ∈ feasibleOutDegrees G H u) ∨
      feasibleOutDegrees G H u = {k ∈ Set.Icc 0 (G.degree u.1) | Odd k} ∨
      feasibleOutDegrees G H u = {k ∈ Set.Icc 0 (G.degree u.1) | Even k} :=
  lemma_prop_parity2_of_step G hH.connected H u (fun v _ ↦ hH.step_mem v) hnotcut

/-- **Lemma `\label{2-conn-parity}`**: If `(G, H)` is dense and `G` admits no `H`-orientation,
then every non-cut vertex `v ∈ V(G)` has fixed parity. -/
theorem lemma_2_conn_parity (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (hno : ¬ HasHOrientation G H) :
    ∀ v : V(G), ¬ G.IsCutVertex v.1 → HasFixedParity (H v) := by
  intro v hnotcut
  have hdisj : Disjoint (feasibleOutDegrees G H v) (H v) := by
    rw [Set.disjoint_left]
    intro k hkD hkH
    exact hno ((observation_ob1_ii G H v).mpr ⟨k, hkD, hkH⟩)
  rcases lemma_prop_parity2 G hH hnotcut with ⟨i, hi, hi1⟩ | hodd | heven
  · exact absurd (observation_ob1_iii G hH v hi hi1) hno
  · refine (hasFixedParity_def _).mpr
      (Or.inr ((isEvenSet_def _).mpr ⟨hH.nonempty v, fun k hk ↦ ?_⟩))
    have hkd : k ≤ G.degree v.1 := (hH.subset_Icc v hk).2
    have hnotD : k ∉ feasibleOutDegrees G H v := Set.disjoint_right.mp hdisj hk
    rw [hodd] at hnotD
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, not_and] at hnotD
    exact Nat.not_odd_iff_even.mp (hnotD hkd)
  · refine (hasFixedParity_def _).mpr
      (Or.inl ((isOddSet_def _).mpr ⟨hH.nonempty v, fun k hk ↦ ?_⟩))
    have hkd : k ≤ G.degree v.1 := (hH.subset_Icc v hk).2
    have hnotD : k ∉ feasibleOutDegrees G H v := Set.disjoint_right.mp hdisj hk
    rw [heven] at hnotD
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, not_and] at hnotD
    exact Nat.not_even_iff_odd.mp (hnotD hkd)

/-- If `(G, H)` is dense, has no `H`-orientation, and every vertex has fixed parity, then
`|V^1_0| ≢ e(G) [MOD 2]`. -/
theorem not_modEq_two_V1Init_of_forall_hasFixedParity (G : Graph α β)
    [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (hno : ¬ HasHOrientation G H)
    (hfix : ∀ x : V(G), HasFixedParity (H x)) :
    ¬ ((V1Init G H).ncard ≡ E(G).ncard [MOD 2]) := by
  obtain ⟨v_raw, hv_mem⟩ := hH.connected.nonempty
  let v : V(G) := ⟨v_raw, hv_mem⟩
  obtain ⟨o, ho_feas⟩ := lemma_prop1 G hH v
  have hpar : ∀ x : V(G), x ≠ v → (Odd (o.outdegree x) ↔ x ∈ V1Init G H) := by
    intro x hx
    have hmem := ho_feas x hx
    rw [mem_V1Init]
    rcases (hasFixedParity_def _).mp (hfix x) with hodd | heven
    · exact iff_of_true (((isOddSet_def _).mp hodd).2 _ hmem) hodd
    · exact iff_of_false (Nat.not_odd_iff_even.mpr (((isEvenSet_def _).mp heven).2 _ hmem))
        (fun h1 ↦ h1.not_isEvenSet heven)
  have hmis : ¬ (Odd (o.outdegree v) ↔ v ∈ V1Init G H) := by
    intro heq
    rw [mem_V1Init] at heq
    have hsub := dense_eq_all_odd_or_even_of_hasFixedParity
      (hH.nonempty v) (hH.subset_Icc v) (hH.step_mem v) (hfix v)
    have hle : o.outdegree v ≤ G.degree v.1 := outdegree_le_degree o v
    have hv_feas : o.outdegree v ∈ H v := by
      rcases (hasFixedParity_def _).mp (hfix v) with hodd | heven
      · have hodd_deg : Odd (o.outdegree v) := heq.mpr hodd
        rcases hsub with h_all_odd | h_all_even
        · rw [h_all_odd]
          exact ⟨⟨Nat.zero_le _, hle⟩, hodd_deg⟩
        · exfalso
          obtain ⟨m, hm⟩ := ((isOddSet_def _).mp hodd).1
          have hm' : m ∈ {k ∈ Set.Icc 0 (G.degree v.1) | Even k} := h_all_even ▸ hm
          exact (Nat.not_even_iff_odd.mpr (((isOddSet_def _).mp hodd).2 m hm)) hm'.2
      · have hnot_odd : ¬ Odd (o.outdegree v) :=
          fun hodd_deg ↦ (heq.mp hodd_deg).not_isEvenSet heven
        have heven_deg := Nat.not_odd_iff_even.mp hnot_odd
        rcases hsub with h_all_odd | h_all_even
        · exfalso
          obtain ⟨m, hm⟩ := ((isEvenSet_def _).mp heven).1
          have hm' : m ∈ {k ∈ Set.Icc 0 (G.degree v.1) | Odd k} := h_all_odd ▸ hm
          exact (Nat.not_odd_iff_even.mpr (((isEvenSet_def _).mp heven).2 m hm)) hm'.2
        · rw [h_all_even]
          exact ⟨⟨Nat.zero_le _, hle⟩, heven_deg⟩
    refine hno ((hasHOrientation_def G H).mpr ⟨o, (isHOrientation_def G o H).mpr fun x ↦ ?_⟩)
    by_cases hx : x = v
    · exact hx ▸ hv_feas
    · exact ho_feas x hx
  exact not_modEq_two_ncard_of_mismatch_at G o (V1Init G H) v hpar hmis

/-- Generalization of **Theorem `\label{3}`** for any connected dense graph with no cut
vertices. -/
theorem theorem_3_of_forall_not_isCutVertex (G : Graph α β)
    [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (hcut : ∀ v : V(G), ¬ G.IsCutVertex v.1) :
    ¬ HasHOrientation G H ↔
      (∀ x : V(G), HasFixedParity (H x)) ∧ ¬ ((V1Init G H).ncard ≡ E(G).ncard [MOD 2]) := by
  constructor
  · intro hno
    have hfix : ∀ x : V(G), HasFixedParity (H x) :=
      fun x ↦ lemma_2_conn_parity G hH hno x (hcut x)
    exact ⟨hfix, not_modEq_two_V1Init_of_forall_hasFixedParity G hH hno hfix⟩
  · rintro ⟨hfix, hne⟩ ho_ex
    simp_rw [hasHOrientation_def, isHOrientation_def] at ho_ex
    obtain ⟨o, ho⟩ := ho_ex
    have hpar : ∀ x : V(G), Odd (o.outdegree x) ↔ x ∈ V1Init G H := by
      intro x
      rw [mem_V1Init]
      rcases (hasFixedParity_def _).mp (hfix x) with hodd | heven
      · exact iff_of_true (((isOddSet_def _).mp hodd).2 _ (ho x)) hodd
      · exact iff_of_false (Nat.not_odd_iff_even.mpr (((isEvenSet_def _).mp heven).2 _ (ho x)))
          (fun h1 ↦ h1.not_isEvenSet heven)
    exact hne (modEq_two_ncard_of_forall_outdegree_parity G o (V1Init G H) hpar)

/-- **Theorem `\label{3}`**: If `G` is 2-connected and `(G, H)` is dense, then `G` admits no
`H`-orientation iff every vertex `x ∈ V(G)` has fixed parity and `|V^1_0| ≢ e(G) [MOD 2]`. -/
theorem theorem_3 (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hconn2 : G.IsVertexConnected 2) (hH : IsDense G H) :
    ¬ HasHOrientation G H ↔
      (∀ x : V(G), HasFixedParity (H x)) ∧ ¬ ((V1Init G H).ncard ≡ E(G).ncard [MOD 2]) := by
  have hS := SimpleGraph.isVertexConnected_two_iff.mp hconn2
  refine theorem_3_of_forall_not_isCutVertex G hH (fun v ↦ ?_)
  rw [G.isCutVertex_iff_toSimpleGraph_isCutVertex v.2]
  exact hS.2.2 ⟨v.1, v.2⟩

end Section2Lemmas

end Papers.arxiv_2310_15650
