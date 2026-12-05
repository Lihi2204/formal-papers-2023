module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.NonDegenerateDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut-Vertex Composition for Non-Degenerate Networks

Formalization of the cut-vertex decomposition lemma (`thm:1-con-nondeg`) from Section 3
(`sec:classes_of_nondeg_graphs`) of Brandenberg and Stursberg, *Extremal solutions for Network Flow
with Differential Constraints -- A Generalization of Spanning Trees* (`arXiv:2308.07396v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_07396.isWeightedGraphNonDegenerate_cutVertex`: cut-vertex composition for
  alpha-tree non-degenerate weighted graphs.
- `Papers.arxiv_2308_07396.isTopologyNonDegenerate_cutVertex`: topology-level cut-vertex
  composition for non-degenerate directed graph topologies.

## Source correspondence & formalization notes

Covers `thm:1-con-nondeg` from `Paper-Flows.tex`. None.
-/

public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 4. Cut-Vertex Composition Lemma (`thm:1-con-nondeg`) -/

section CutVertexComposition

private def cutVertexSubnetwork {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (vStar : V)
    (V_s : Finset V) (E_s : Finset E)
    (hE_s : ∀ e ∈ E_s, G.src e ∈ insert vStar V_s ∧ G.dst e ∈ insert vStar V_s)
    (hconn_s : (underlyingSimpleGraph
      (fun e : E_s ↦ (⟨G.src e.1, (hE_s e.1 e.2).1⟩ : ↥(insert vStar V_s)))
      (fun e : E_s ↦ (⟨G.dst e.1, (hE_s e.1 e.2).2⟩ : ↥(insert vStar V_s)))).Connected)
    (pL_star : WithBot ℝ) (pU_star : WithTop ℝ)
    (hp_star : (pL_star : EReal) ≤ (pU_star : EReal)) : Network ↥(insert vStar V_s) ↥E_s :=
  { src := fun e ↦ ⟨G.src e.1, (hE_s e.1 e.2).1⟩,
    dst := fun e ↦ ⟨G.dst e.1, (hE_s e.1 e.2).2⟩,
    noLoop := fun e h ↦ G.noLoop e.1 (congrArg Subtype.val h),
    antiSymm := fun e₁ e₂ h ↦ Subtype.ext (G.antiSymm e₁.1 e₂.1 (by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
        exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)),
    weaklyConnected := hconn_s, b := fun e ↦ G.b e.1, hb := fun e ↦ G.hb e.1,
    pLower := fun v ↦ if v.1 = vStar then pL_star else G.pLower v.1,
    pUpper := fun v ↦ if v.1 = vStar then pU_star else G.pUpper v.1,
    hp := fun v ↦ by by_cases hv : v.1 = vStar <;> simp [hv, hp_star, G.hp v.1],
    fLower := fun e ↦ G.fLower e.1, fUpper := fun e ↦ G.fUpper e.1, hf := fun e ↦ G.hf e.1 }

private lemma walk_crosses_cutVertex_left {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (S : Finset E)
    (vStar : V) (V₁ V₂ : Finset V) (E₁ E₂ : Finset E)
    (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, G.src e ∈ insert vStar V₁ ∧ G.dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    {a b : V} (p : (edgeInducedGraph G S).Walk a b)
    (ha : a ∈ insert vStar V₁) (hb : b ∈ V₂) : vStar ∈ p.support := by
  induction p with
  | nil =>
    exact (Finset.mem_insert.mp ha).elim (fun h ↦ absurd (h ▸ hb) hv₂)
      (fun ha₁ ↦ absurd hb (Finset.disjoint_left.mp hV_disj ha₁))
  | @cons a b c hadj p ih =>
    rcases Finset.mem_insert.mp ha with rfl | ha₁
    · exact SimpleGraph.Walk.start_mem_support _
    · have hb_mem : b ∈ insert vStar V₁ := by
        rcases (edgeInducedGraph_adj G S a b).mp hadj with ⟨_, e, _, hend⟩
        rcases Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ e) with he₁ | he₂
        · rcases hend with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact (hE₁ e he₁).2; exact (hE₁ e he₁).1]
        · exfalso
          have ha₂ : a ∈ insert vStar V₂ := by
            rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact (hE₂ e he₂).1; exact (hE₂ e he₂).2]
          exact (Finset.mem_insert.mp ha₂).elim (fun h ↦ hv₁ (h ▸ ha₁))
            (Finset.disjoint_left.mp hV_disj ha₁)
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (ih hb_mem hb)

private lemma isTree_subnetwork_of_cutVertex {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (S : Finset E)
    (hT : (edgeInducedGraph G S).IsTree) (vStar : V) (V₁ V₂ : Finset V) (E₁ E₂ : Finset E)
    (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, G.src e ∈ insert vStar V₁ ∧ G.dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (G₁ : Network ↥(insert vStar V₁) ↥E₁) (hG₁_src : ∀ e : ↥E₁, (G₁.src e).1 = G.src e.1)
    (hG₁_dst : ∀ e : ↥E₁, (G₁.dst e).1 = G.dst e.1)
    (S₁ : Finset ↥E₁) (hS₁ : S₁.image Subtype.val = S ∩ E₁) :
    (edgeInducedGraph G₁ S₁).IsTree := by
  have hacyc₁ : (edgeInducedGraph G₁ S₁).IsAcyclic := by
    let hom : edgeInducedGraph G₁ S₁ →g edgeInducedGraph G S :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy ↦ by
          rcases (edgeInducedGraph_adj G₁ S₁ x y).mp hxy with ⟨hne, e, heS₁, hend⟩
          have heS : e.1 ∈ S := by
            have hm : e.1 ∈ S₁.image Subtype.val := Finset.mem_image_of_mem _ heS₁
            rw [hS₁] at hm; exact (Finset.mem_inter.mp hm).1
          refine ⟨fun heq ↦ hne (Subtype.ext heq), e.1, heS, ?_⟩
          rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> [left; right] <;>
            exact ⟨(hG₁_src e).symm.trans (congrArg Subtype.val hs),
              (hG₁_dst e).symm.trans (congrArg Subtype.val hd)⟩ }
    exact hT.isAcyclic.comap hom Subtype.coe_injective
  have hconn₁ : (edgeInducedGraph G₁ S₁).Connected := by
    have : Nonempty ↥(insert vStar V₁) := ⟨⟨vStar, Finset.mem_insert_self vStar V₁⟩⟩
    refine SimpleGraph.Connected.mk fun u w ↦ ?_
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath u.1 w.1
    have hsupp : ∀ z ∈ p.support, z ∈ insert vStar V₁ := fun z hz ↦ by
      by_contra hznot
      have hz_univ : z ∈ insert vStar (V₁ ∪ V₂) := hV_univ ▸ Finset.mem_univ z
      have hzV₂ : z ∈ V₂ := by
        simp only [Finset.mem_insert, Finset.mem_union] at hz_univ hznot
        exact hz_univ.elim (fun h ↦ absurd (Or.inl h) hznot)
          (fun h12 ↦ h12.resolve_left fun hzV₁ ↦ hznot (Or.inr hzV₁))
      obtain ⟨q₁, q₂, hp_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hz
      have hq₁ := walk_crosses_cutVertex_left G S vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hv₂ hE_univ
        hE₁ hE₂ q₁ u.2 hzV₂
      have hq₂ : vStar ∈ q₂.support := by
        have hr := walk_crosses_cutVertex_left G S vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hv₂ hE_univ
          hE₁ hE₂ q₂.reverse w.2 hzV₂
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr
      have hq₂_tail : vStar ∈ q₂.support.tail := by
        cases q₂ with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq₂
          exact absurd (hq₂ ▸ hzV₂) hv₂
        | cons _ q₂' =>
          rw [SimpleGraph.Walk.support_cons] at hq₂
          exact (List.mem_cons.mp hq₂).resolve_left (fun h ↦ hv₂ (h ▸ hzV₂))
      have hcnt : 2 ≤ List.count vStar p.support := by
        rw [hp_eq, SimpleGraph.Walk.support_append, List.count_append]
        have h1 := List.one_le_count_iff.mpr hq₁
        have h2 := List.one_le_count_iff.mpr hq₂_tail; omega
      have hnodup := List.nodup_iff_count_le_one.mp hp.support_nodup vStar; omega
    have hlift : ∀ {a b : V} (q : (edgeInducedGraph G S).Walk a b),
        (∀ z ∈ q.support, z ∈ insert vStar V₁) →
        ∀ (ha : a ∈ insert vStar V₁) (hb : b ∈ insert vStar V₁),
        (edgeInducedGraph G₁ S₁).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q; induction q with
      | nil => intro _ ha hb; exact SimpleGraph.Reachable.rfl
      | @cons a x b hadj q ih =>
        intro hq ha hb
        have hx : x ∈ insert vStar V₁ := hq x (by
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (q.start_mem_support))
        have hstep : (edgeInducedGraph G₁ S₁).Adj ⟨a, ha⟩ ⟨x, hx⟩ := by
          rcases (edgeInducedGraph_adj G S a x).mp hadj with ⟨hne, e, heS, hend⟩
          have he_not₂ : e ∉ E₂ := fun he₂ ↦ by
            have hx₂ : x ∈ insert vStar V₂ := by
              rcases hend with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact (hE₂ e he₂).2; exact (hE₂ e he₂).1]
            have ha₂ : a ∈ insert vStar V₂ := by
              rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact (hE₂ e he₂).1; exact (hE₂ e he₂).2]
            have h_eq : ∀ {y}, y ∈ insert vStar V₁ → y ∈ insert vStar V₂ → y = vStar :=
              fun {y} hy₁ hy₂ ↦ (Finset.mem_insert.mp hy₁).elim id fun hyV₁ ↦
                (Finset.mem_insert.mp hy₂).elim id fun hyV₂ ↦
                  absurd hyV₂ (Finset.disjoint_left.mp hV_disj hyV₁)
            exact hne ((h_eq ha ha₂).trans (h_eq hx hx₂).symm)
          have he₁ : e ∈ E₁ :=
            (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ e)).resolve_right he_not₂
          have he_im : e ∈ S₁.image Subtype.val := by
            rw [hS₁]; exact Finset.mem_inter.mpr ⟨heS, he₁⟩
          rcases Finset.mem_image.mp he_im with ⟨e', he'S₁, he'_val⟩
          refine ⟨fun heq ↦ hne (congrArg Subtype.val heq), e', he'S₁, ?_⟩
          rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> [left; right] <;>
            exact ⟨Subtype.ext ((hG₁_src e').trans (he'_val ▸ hs)),
              Subtype.ext ((hG₁_dst e').trans (he'_val ▸ hd))⟩
        exact hstep.reachable.trans (ih (fun z hz ↦
          hq z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)) hx hb)
    exact hlift p hsupp u.2 w.2
  exact ⟨hconn₁, hacyc₁⟩

private lemma cutVertex_incidence_mulVec_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (vStar : V) (V₁ V₂ : Finset V)
    (E₁ E₂ : Finset E) (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁)
    (hE_disj : Disjoint E₁ E₂) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (G₁ : Network ↥(insert vStar V₁) ↥E₁)
    (hG₁_src : ∀ e : ↥E₁, (G₁.src e).1 = G.src e.1)
    (hG₁_dst : ∀ e : ↥E₁, (G₁.dst e).1 = G.dst e.1)
    (h : E → ℝ) (v : ↥(insert vStar V₁)) (hv_in : v.1 ∈ V₁) :
    -(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ h e.1)) v = -(G.incidenceMatrix *ᵥ h) v.1 := by
  have hv_ne : v.1 ≠ vStar := fun heq ↦ hv₁ (heq ▸ hv_in)
  have hsum_split : (G.incidenceMatrix *ᵥ h) v.1 =
      (∑ e ∈ E₁, G.incidenceMatrix v.1 e * h e) + ∑ e ∈ E₂, G.incidenceMatrix v.1 e * h e := by
    simp only [mulVec, dotProduct]; rw [← Finset.sum_union hE_disj, hE_univ]
  have hzero₂ : ∑ e ∈ E₂, G.incidenceMatrix v.1 e * h e = 0 :=
    Finset.sum_eq_zero fun e he₂ ↦ by
      have hne_end : ∀ {u}, u ∈ insert vStar V₂ → v.1 ≠ u := fun {u} hu heq ↦
        (Finset.mem_insert.mp (heq ▸ hu)).elim hv_ne (Finset.disjoint_left.mp hV_disj hv_in)
      rw [G.incidenceMatrix_apply_of_ne (hne_end (hE₂ e he₂).2) (hne_end (hE₂ e he₂).1), zero_mul]
  have hsum₁ : ∑ e ∈ E₁, G.incidenceMatrix v.1 e * h e =
      (G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ h e.1)) v := by
    simp only [mulVec, dotProduct]; rw [← Finset.sum_coe_sort E₁]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Network.incidenceMatrix_apply]
    have h1 : (v = G₁.dst e) ↔ (v.1 = G.dst e.1) := by rw [Subtype.ext_iff, hG₁_dst]
    have h2 : (v = G₁.src e) ↔ (v.1 = G.src e.1) := by rw [Subtype.ext_iff, hG₁_src]
    simp [h1, h2]
  linarith

private lemma isAlphaTree_subnetwork_of_cutVertex {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (vStar : V) (V₁ V₂ : Finset V)
    (E₁ E₂ : Finset E) (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, G.src e ∈ insert vStar V₁ ∧ G.dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (G₁ : Network ↥(insert vStar V₁) ↥E₁)
    (hG₁_src : ∀ e : ↥E₁, (G₁.src e).1 = G.src e.1)
    (hG₁_dst : ∀ e : ↥E₁, (G₁.dst e).1 = G.dst e.1)
    {F : AlphaForest V E} {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic)
    (hsz : F.size = Fintype.card V - 1) (V₁_sub : Finset ↥(insert vStar V₁))
    (hV₁_mem : ∀ v ∈ V₁_sub, v.1 ∈ F.vertexSet)
    (hV₁_α : ∀ (v : ↥(insert vStar V₁)) (hv : v ∈ V₁_sub), α ⟨v.1, hV₁_mem v hv⟩ ∈ E₁)
    (hα_back : ∀ w : F.vertexSet, α w ∈ E₁ →
      ∃ hw : w.1 ∈ insert vStar V₁, (⟨w.1, hw⟩ : ↥(insert vStar V₁)) ∈ V₁_sub) :
    IsAlphaTree G₁ ⟨Finset.univ.filter fun e : ↥E₁ ↦ e.1 ∈ F.edgeSet, V₁_sub⟩ := by
  let F₁ : AlphaForest ↥(insert vStar V₁) ↥E₁ :=
    ⟨Finset.univ.filter fun e : ↥E₁ ↦ e.1 ∈ F.edgeSet, V₁_sub⟩
  let α₁ : F₁.vertexSet → ↥E₁ := fun v ↦ ⟨α ⟨v.1.1, hV₁_mem v.1 v.2⟩, hV₁_α v.1 v.2⟩
  have hS_tree : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsTree := by
    have : Nonempty V := G.nonempty_vertex
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨hacyc, ?_⟩
    rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card,
      card_union_image_eq_size hinj (fun v ↦ (hinc v).1), hsz]
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos; omega
  have hS₁_im : (F₁.edgeSet ∪ Finset.univ.image α₁).image Subtype.val =
      (F.edgeSet ∪ Finset.univ.image α) ∩ E₁ := by
    ext e
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and, Finset.mem_inter,
      F₁, α₁, Finset.mem_filter]
    constructor
    · rintro ⟨⟨e', he₁'⟩, heF | ⟨v, hv⟩, rfl⟩
      · exact ⟨Or.inl heF, he₁'⟩
      · exact ⟨Or.inr ⟨⟨v.1.1, hV₁_mem v.1 v.2⟩, congrArg Subtype.val hv⟩, he₁'⟩
    · rintro ⟨heF | ⟨w, rfl⟩, he₁⟩
      · exact ⟨⟨e, he₁⟩, Or.inl heF, rfl⟩
      · obtain ⟨hw₁, hwV⟩ := hα_back w he₁
        exact ⟨⟨α w, he₁⟩, Or.inr ⟨⟨⟨w.1, hw₁⟩, hwV⟩, rfl⟩, rfl⟩
  have hT₁ := isTree_subnetwork_of_cutVertex G (F.edgeSet ∪ Finset.univ.image α) hS_tree
    vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hv₂ hV_univ hE_univ hE₁ hE₂ G₁ hG₁_src hG₁_dst
    (F₁.edgeSet ∪ Finset.univ.image α₁) hS₁_im
  have hα₁_inj : Function.Injective α₁ := fun v₁ v₂ h ↦ by
    have hval := hinj (congrArg Subtype.val h)
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : F.vertexSet → V) hval))
  have hα₁_inc : ∀ v : F₁.vertexSet, α₁ v ∉ F₁.edgeSet ∧
      (G₁.src (α₁ v) = v.1 ∨ G₁.dst (α₁ v) = v.1) := fun v ↦ by
    refine ⟨fun hm ↦ (hinc ⟨v.1.1, hV₁_mem v.1 v.2⟩).1 (Finset.mem_filter.mp hm).2, ?_⟩
    rcases (hinc ⟨v.1.1, hV₁_mem v.1 v.2⟩).2 with h | h
    · left; exact Subtype.ext ((hG₁_src _).trans h)
    · right; exact Subtype.ext ((hG₁_dst _).trans h)
  have hF₁_sz : F₁.size = Fintype.card ↥(insert vStar V₁) - 1 := by
    have hcard := hT₁.ncard_edgeSet_add_one
    rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card,
      card_union_image_eq_size hα₁_inj (fun v ↦ (hα₁_inc v).1)] at hcard; omega
  exact (isAlphaTree_iff_size_eq G₁ F₁).mpr ⟨⟨α₁, hα₁_inj, hα₁_inc, hT₁.isAcyclic⟩, hF₁_sz⟩

private lemma cutVertex_restrict_mem_diffFlowPolytope {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (vStar : V) (V₁ V₂ : Finset V)
    (E₁ E₂ : Finset E) (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁)
    (hE_disj : Disjoint E₁ E₂) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (G₁ : Network ↥(insert vStar V₁) ↥E₁)
    (hG₁_src : ∀ e : ↥E₁, (G₁.src e).1 = G.src e.1)
    (hG₁_dst : ∀ e : ↥E₁, (G₁.dst e).1 = G.dst e.1) (hG₁_b : ∀ e : ↥E₁, G₁.b e = G.b e.1)
    (hG₁_pL : ∀ v : ↥(insert vStar V₁), v.1 ≠ vStar → G₁.pLower v = G.pLower v.1)
    (hG₁_pU : ∀ v : ↥(insert vStar V₁), v.1 ≠ vStar → G₁.pUpper v = G.pUpper v.1)
    (hG₁_fL : ∀ e : ↥E₁, G₁.fLower e = G.fLower e.1)
    (hG₁_fU : ∀ e : ↥E₁, G₁.fUpper e = G.fUpper e.1) {h : E → ℝ} (hh : h ∈ G.diffFlowPolytope)
    (hstar : ∀ v : ↥(insert vStar V₁), v.1 = vStar →
      (G₁.pLower v : EReal) ≤
        ((-(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ h e.1)) v : ℝ) : EReal) ∧
      ((-(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ h e.1)) v : ℝ) : EReal) ≤
        (G₁.pUpper v : EReal)) :
    (fun e : ↥E₁ ↦ h e.1) ∈ G₁.diffFlowPolytope := by
  rcases (Network.mem_diffFlowPolytope_iff G h).mp hh with ⟨⟨φ, hφ⟩, hp, hfe⟩
  refine ⟨⟨fun v ↦ φ v.1, ?_⟩, fun v ↦ ?_, fun e ↦ ?_⟩
  · ext e; rw [G₁.elasticityMatrix_transpose_mulVec_apply, hG₁_b, hG₁_dst, hG₁_src,
      ← G.elasticityMatrix_transpose_mulVec_apply, hφ]
  · by_cases hv : v.1 = vStar
    · exact hstar v hv
    · have hv₁' : v.1 ∈ V₁ := (Finset.mem_insert.mp v.2).resolve_left hv
      have heq := cutVertex_incidence_mulVec_eq G vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hE_disj
        hE_univ hE₂ G₁ hG₁_src hG₁_dst h v hv₁'
      change (G₁.pLower v : EReal) ≤
          ((-(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ h e.1)) v : ℝ) : EReal) ∧
        ((-(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ h e.1)) v : ℝ) : EReal) ≤
          (G₁.pUpper v : EReal)
      rw [heq, hG₁_pL v hv, hG₁_pU v hv]; exact hp v.1
  · rw [hG₁_fL, hG₁_fU]; exact hfe e.1

private lemma cutVertex_eqOn_of_subnetwork {V E : Type*} [DecidableEq V] [DecidableEq E]
    {V₁ : Finset V} {E₁ : Finset E} {vStar : V}
    (G₁ : Network ↥(insert vStar V₁) ↥E₁)
    (hnd₁ : IsWeightedGraphNonDegenerate G₁.src G₁.dst G₁.b)
    (F₁ : AlphaForest ↥(insert vStar V₁) ↥E₁) (hF₁_tree : IsAlphaTree G₁ F₁)
    {f f₁ f₂ : E → ℝ} (hF₁_conf : ConformsWith G₁ F₁ (fun e : ↥E₁ ↦ f e.1))
    (hf_sub : (fun e : ↥E₁ ↦ f e.1) ∈ G₁.diffFlowPolytope)
    (hf₁_sub : (fun e : ↥E₁ ↦ f₁ e.1) ∈ G₁.diffFlowPolytope)
    (hf₂_sub : (fun e : ↥E₁ ↦ f₂ e.1) ∈ G₁.diffFlowPolytope)
    (hopen : f ∈ openSegment ℝ f₁ f₂) :
    ∀ e ∈ E₁, f₁ e = f e ∧ f₂ e = f e := by
  have hfR_ext := (hnd₁ G₁ rfl rfl rfl _ hf_sub).mpr ⟨F₁, hF₁_tree, hF₁_conf⟩
  have hopenR : (fun e : ↥E₁ ↦ f e.1) ∈
      openSegment ℝ (fun e : ↥E₁ ↦ f₁ e.1) (fun e : ↥E₁ ↦ f₂ e.1) := by
    rcases hopen with ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨a, b, ha, hb, hab, funext fun e ↦ by simpa using congrFun hcomb e.1⟩
  have heqR := (mem_extremePoints.mp hfR_ext).2 _ hf₁_sub _ hf₂_sub hopenR
  exact fun e he ↦ ⟨congrFun heqR.1 ⟨e, he⟩, congrFun heqR.2 ⟨e, he⟩⟩

private lemma eq_of_convex_combo_le {a b x₀ x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a * x₁ + b * x₂ = x₀) (h1 : x₀ ≤ x₁) (h2 : x₀ ≤ x₂) : x₁ = x₀ ∧ x₂ = x₀ := by
  have hlin : a * (x₁ - x₀) + b * (x₂ - x₀) = 0 := by
    calc a * (x₁ - x₀) + b * (x₂ - x₀) = (a * x₁ + b * x₂) - (a + b) * x₀ := by ring
      _ = x₀ - 1 * x₀ := by rw [hcomb, hab]
      _ = 0 := by ring
  have ha0 : a * (x₁ - x₀) = 0 := by
    have hpa := mul_nonneg ha.le (sub_nonneg.mpr h1)
    have hpb := mul_nonneg hb.le (sub_nonneg.mpr h2); linarith
  have hb0 : b * (x₂ - x₀) = 0 := by linarith
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left ha.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hb.ne')⟩

private lemma cutVertex_eqOn_left_of_alpha_notMem {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (vStar : V) (V₁ V₂ : Finset V)
    (E₁ E₂ : Finset E) (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ) (hE_disj : Disjoint E₁ E₂)
    (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, G.src e ∈ insert vStar V₁ ∧ G.dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (hconn₁ : (underlyingSimpleGraph
      (fun e : E₁ ↦ (⟨G.src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨G.dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))).Connected)
    (hnd₁ : IsWeightedGraphNonDegenerate
      (fun e : E₁ ↦ (⟨G.src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨G.dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ G.b e.1))
    {F : AlphaForest V E} {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic)
    (hsz : F.size = Fintype.card V - 1)
    (hα_not₁ : ∀ hv : vStar ∈ F.vertexSet, α ⟨vStar, hv⟩ ∉ E₁)
    {f f₁ f₂ : E → ℝ} (hf : f ∈ G.diffFlowPolytope) (hf₁ : f₁ ∈ G.diffFlowPolytope)
    (hf₂ : f₂ ∈ G.diffFlowPolytope) (hconf : ConformsWith G F f)
    (hopen : f ∈ openSegment ℝ f₁ f₂) : ∀ e ∈ E₁, f₁ e = f e ∧ f₂ e = f e := by
  classical
  let G₁ := cutVertexSubnetwork G vStar V₁ E₁ hE₁ hconn₁ ⊥ ⊤ (by simp)
  have hrestrict : ∀ {h : E → ℝ}, h ∈ G.diffFlowPolytope →
      (fun e : ↥E₁ ↦ h e.1) ∈ G₁.diffFlowPolytope := fun {h} hh ↦
    cutVertex_restrict_mem_diffFlowPolytope G vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hE_disj hE_univ hE₂
      G₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ hv ↦ by simp [G₁, cutVertexSubnetwork, hv])
      (fun _ hv ↦ by simp [G₁, cutVertexSubnetwork, hv])
      (fun _ ↦ rfl) (fun _ ↦ rfl) hh (fun v hv ↦ by simp [G₁, cutVertexSubnetwork, hv])
  let V₁_sub : Finset ↥(insert vStar V₁) :=
    Finset.univ.filter fun v ↦ v.1 ∈ F.vertexSet ∧ v.1 ∈ V₁
  have hV₁_mem : ∀ v ∈ V₁_sub, v.1 ∈ F.vertexSet := fun v hv ↦ (Finset.mem_filter.mp hv).2.1
  have hV₁_α : ∀ (v : ↥(insert vStar V₁)) (hv : v ∈ V₁_sub),
      α ⟨v.1, hV₁_mem v hv⟩ ∈ E₁ := fun v hv ↦ by
    have hv₁' : v.1 ∈ V₁ := (Finset.mem_filter.mp hv).2.2
    by_contra hnot₁
    have he₂ : α ⟨v.1, hV₁_mem v hv⟩ ∈ E₂ :=
      (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ _)).resolve_left hnot₁
    have hend₂ := hE₂ _ he₂
    have hv₂' : v.1 ∈ insert vStar V₂ := by
      rcases (hinc ⟨v.1, hV₁_mem v hv⟩).2 with h | h <;> rw [← h] <;>
        [exact hend₂.1; exact hend₂.2]
    exact (Finset.mem_insert.mp hv₂').elim (fun hvs ↦ hv₁ (hvs ▸ hv₁'))
      (Finset.disjoint_left.mp hV_disj hv₁')
  have hα_back : ∀ w : F.vertexSet, α w ∈ E₁ →
      ∃ hw : w.1 ∈ insert vStar V₁, (⟨w.1, hw⟩ : ↥(insert vStar V₁)) ∈ V₁_sub := fun w hw₁ ↦ by
    have hw_mem : w.1 ∈ insert vStar V₁ := by
      rcases (hinc w).2 with h | h <;> rw [← h] <;> [exact (hE₁ _ hw₁).1; exact (hE₁ _ hw₁).2]
    have hw_ne : w.1 ≠ vStar := fun heq ↦
      hα_not₁ (heq ▸ w.2) ((Subtype.ext heq : w = ⟨vStar, heq ▸ w.2⟩) ▸ hw₁)
    exact ⟨hw_mem, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, w.2, (Finset.mem_insert.mp hw_mem).resolve_left hw_ne⟩⟩
  let F₁ : AlphaForest ↥(insert vStar V₁) ↥E₁ :=
    ⟨Finset.univ.filter fun e : ↥E₁ ↦ e.1 ∈ F.edgeSet, V₁_sub⟩
  have hF₁_tree : IsAlphaTree G₁ F₁ :=
    isAlphaTree_subnetwork_of_cutVertex G vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hv₂ hV_univ hE_univ
      hE₁ hE₂ G₁ (fun _ ↦ rfl) (fun _ ↦ rfl) hinj hinc hacyc hsz V₁_sub hV₁_mem hV₁_α hα_back
  have hF₁_conf : ConformsWith G₁ F₁ (fun e : ↥E₁ ↦ f e.1) := by
    refine ⟨fun e he ↦ hconf.1 e.1 (Finset.mem_filter.mp he).2, fun v hv ↦ ?_⟩
    have hv_data := (Finset.mem_filter.mp hv).2
    have hv_ne : v.1 ≠ vStar := fun heq ↦ hv₁ (heq ▸ hv_data.2)
    have heq := cutVertex_incidence_mulVec_eq G vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hE_disj
      hE_univ hE₂ G₁ (fun _ ↦ rfl) (fun _ ↦ rfl) f v hv_data.2
    change ((-(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ f e.1)) v : ℝ) : EReal) =
        (G₁.pLower v : EReal) ∨
      ((-(G₁.incidenceMatrix *ᵥ (fun e : ↥E₁ ↦ f e.1)) v : ℝ) : EReal) = (G₁.pUpper v : EReal)
    rw [heq]; simpa [G₁, cutVertexSubnetwork, hv_ne] using hconf.2 v.1 hv_data.1
  exact cutVertex_eqOn_of_subnetwork G₁ hnd₁ F₁ hF₁_tree hF₁_conf
    (hrestrict hf) (hrestrict hf₁) (hrestrict hf₂) hopen

private lemma cutVertex_eqOn_right_of_alpha_mem {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) (vStar : V) (V₁ V₂ : Finset V)
    (E₁ E₂ : Finset E) (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ) (hE_disj : Disjoint E₁ E₂)
    (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, G.src e ∈ insert vStar V₁ ∧ G.dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (hconn₂ : (underlyingSimpleGraph
      (fun e : E₂ ↦ (⟨G.src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨G.dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))).Connected)
    (hnd₂ : IsWeightedGraphNonDegenerate
      (fun e : E₂ ↦ (⟨G.src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨G.dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ G.b e.1))
    {F : AlphaForest V E} {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic)
    (hsz : F.size = Fintype.card V - 1)
    (hvStar : vStar ∈ F.vertexSet) (hα_in₂ : α ⟨vStar, hvStar⟩ ∈ E₂)
    {f f₁ f₂ : E → ℝ} (hf : f ∈ G.diffFlowPolytope) (hf₁ : f₁ ∈ G.diffFlowPolytope)
    (hf₂ : f₂ ∈ G.diffFlowPolytope) (hconf : ConformsWith G F f)
    (hopen : f ∈ openSegment ℝ f₁ f₂) (heq₁ : ∀ e ∈ E₁, f₁ e = f e ∧ f₂ e = f e) :
    ∀ e ∈ E₂, f₁ e = f e ∧ f₂ e = f e := by
  classical
  let netOut₂ : (E → ℝ) → ℝ := fun h ↦ ∑ e ∈ E₂, -(G.incidenceMatrix vStar e) * h e
  let G₂ := cutVertexSubnetwork G vStar V₂ E₂ hE₂ hconn₂
    ((netOut₂ f : ℝ) : WithBot ℝ) ((netOut₂ f : ℝ) : WithTop ℝ) (by simp)
  have hnet_split : ∀ h : E → ℝ, -(G.incidenceMatrix *ᵥ h) vStar =
      (∑ e ∈ E₁, -(G.incidenceMatrix vStar e) * h e) + netOut₂ h := fun h ↦ by
    simp only [mulVec, dotProduct, netOut₂]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_union hE_disj, hE_univ]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hnet₁_eq :
      (∑ e ∈ E₁, -(G.incidenceMatrix vStar e) * f₁ e) =
        (∑ e ∈ E₁, -(G.incidenceMatrix vStar e) * f e) ∧
      (∑ e ∈ E₁, -(G.incidenceMatrix vStar e) * f₂ e) =
        (∑ e ∈ E₁, -(G.incidenceMatrix vStar e) * f e) :=
    ⟨Finset.sum_congr rfl fun e he ↦ by rw [(heq₁ e he).1],
     Finset.sum_congr rfl fun e he ↦ by rw [(heq₁ e he).2]⟩
  have hnet₂_eq : netOut₂ f₁ = netOut₂ f ∧ netOut₂ f₂ = netOut₂ f := by
    rcases hopen with ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb_net : a * netOut₂ f₁ + b * netOut₂ f₂ = netOut₂ f := by
      simp only [netOut₂]
      have hpt : ∀ e : E, f e = a * f₁ e + b * f₂ e := fun e ↦ by
        simpa using (congrFun hcomb e).symm
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [hpt e]; ring
    have hp₁ := ((Network.mem_diffFlowPolytope_iff G f₁).mp hf₁).2.1 vStar
    have hp₂ := ((Network.mem_diffFlowPolytope_iff G f₂).mp hf₂).2.1 vStar
    rcases hconf.2 vStar hvStar with hlo | hhi
    · cases hL : G.pLower vStar with
      | bot => rw [hL] at hlo; simp at hlo
      | coe l₀ =>
        rw [hL, withBotToEReal_coe, EReal.coe_eq_coe_iff] at hlo
        have h1 : l₀ ≤ -(G.incidenceMatrix *ᵥ f₁) vStar := by
          have := hp₁.1; rwa [hL, withBotToEReal_coe, EReal.coe_le_coe_iff] at this
        have h2 : l₀ ≤ -(G.incidenceMatrix *ᵥ f₂) vStar := by
          have := hp₂.1; rwa [hL, withBotToEReal_coe, EReal.coe_le_coe_iff] at this
        rw [hnet_split f] at hlo; rw [hnet_split f₁, hnet₁_eq.1] at h1
        rw [hnet_split f₂, hnet₁_eq.2] at h2
        exact eq_of_convex_combo_le ha hb hab hcomb_net (by linarith) (by linarith)
    · cases hU : G.pUpper vStar with
      | top => rw [hU] at hhi; simp at hhi
      | coe u₀ =>
        rw [hU, withTopToEReal_coe, EReal.coe_eq_coe_iff] at hhi
        have h1 : -(G.incidenceMatrix *ᵥ f₁) vStar ≤ u₀ := by
          have := hp₁.2; rwa [hU, withTopToEReal_coe, EReal.coe_le_coe_iff] at this
        have h2 : -(G.incidenceMatrix *ᵥ f₂) vStar ≤ u₀ := by
          have := hp₂.2; rwa [hU, withTopToEReal_coe, EReal.coe_le_coe_iff] at this
        rw [hnet_split f] at hhi; rw [hnet_split f₁, hnet₁_eq.1] at h1
        rw [hnet_split f₂, hnet₁_eq.2] at h2
        have hneg := eq_of_convex_combo_le ha hb hab
          (by linarith : a * (-netOut₂ f₁) + b * (-netOut₂ f₂) = -netOut₂ f)
          (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
  have hnet_vStar_G₂ : ∀ h : E → ℝ, ∀ v : ↥(insert vStar V₂), v.1 = vStar →
      -(G₂.incidenceMatrix *ᵥ (fun e : ↥E₂ ↦ h e.1)) v = netOut₂ h := fun h v hv ↦ by
    simp only [mulVec, dotProduct, netOut₂]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort E₂]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Network.incidenceMatrix_apply]
    have h1 : (v = G₂.dst e) ↔ (vStar = G.dst e.1) := by
      dsimp only [G₂, cutVertexSubnetwork]; rw [Subtype.ext_iff, hv]
    have h2 : (v = G₂.src e) ↔ (vStar = G.src e.1) := by
      dsimp only [G₂, cutVertexSubnetwork]; rw [Subtype.ext_iff, hv]
    simp [h1, h2]; ring
  have hrestrict₂ : ∀ {h : E → ℝ}, h ∈ G.diffFlowPolytope → netOut₂ h = netOut₂ f →
      (fun e : ↥E₂ ↦ h e.1) ∈ G₂.diffFlowPolytope := fun {h} hh hnet ↦
    cutVertex_restrict_mem_diffFlowPolytope G vStar V₂ V₁ E₂ E₁ hV_disj.symm hv₂
      hE_disj.symm (Finset.union_comm E₁ E₂ ▸ hE_univ) hE₁ G₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ hv ↦ by simp [G₂, cutVertexSubnetwork, hv])
      (fun _ hv ↦ by simp [G₂, cutVertexSubnetwork, hv])
      (fun _ ↦ rfl) (fun _ ↦ rfl) hh fun v hv ↦ by
        rw [hnet_vStar_G₂ h v hv, hnet]; simp [G₂, cutVertexSubnetwork, hv]
  let V₂_sub : Finset ↥(insert vStar V₂) := Finset.univ.filter fun v ↦ v.1 ∈ F.vertexSet
  have hV₂_mem : ∀ v ∈ V₂_sub, v.1 ∈ F.vertexSet := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hV₂_α : ∀ (v : ↥(insert vStar V₂)) (hv : v ∈ V₂_sub),
      α ⟨v.1, hV₂_mem v hv⟩ ∈ E₂ := fun v hv ↦ by
    by_cases hvs : v.1 = vStar
    · convert hα_in₂ using 2; exact Subtype.ext hvs
    · have hv₂' : v.1 ∈ V₂ := (Finset.mem_insert.mp v.2).resolve_left hvs
      by_contra hnot₂
      have he₁ : α ⟨v.1, hV₂_mem v hv⟩ ∈ E₁ :=
        (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ _)).resolve_right hnot₂
      have hend₁ := hE₁ _ he₁
      have hv₁' : v.1 ∈ insert vStar V₁ := by
        rcases (hinc ⟨v.1, hV₂_mem v hv⟩).2 with h | h <;> rw [← h] <;>
          [exact hend₁.1; exact hend₁.2]
      exact (Finset.mem_insert.mp hv₁').elim hvs
        (fun hV₁ ↦ Finset.disjoint_left.mp hV_disj hV₁ hv₂')
  have hα_back : ∀ w : F.vertexSet, α w ∈ E₂ →
      ∃ hw : w.1 ∈ insert vStar V₂, (⟨w.1, hw⟩ : ↥(insert vStar V₂)) ∈ V₂_sub := fun w hw₂ ↦ by
    have hw_mem : w.1 ∈ insert vStar V₂ := by
      rcases (hinc w).2 with h | h <;> rw [← h] <;> [exact (hE₂ _ hw₂).1; exact (hE₂ _ hw₂).2]
    exact ⟨hw_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
  let F₂ : AlphaForest ↥(insert vStar V₂) ↥E₂ :=
    ⟨Finset.univ.filter fun e : ↥E₂ ↦ e.1 ∈ F.edgeSet, V₂_sub⟩
  have hF₂_tree : IsAlphaTree G₂ F₂ :=
    isAlphaTree_subnetwork_of_cutVertex G vStar V₂ V₁ E₂ E₁ hV_disj.symm hv₂ hv₁
      (by simpa [Finset.union_comm] using hV_univ) (Finset.union_comm E₁ E₂ ▸ hE_univ)
      hE₂ hE₁ G₂ (fun _ ↦ rfl) (fun _ ↦ rfl) hinj hinc hacyc hsz V₂_sub hV₂_mem hV₂_α hα_back
  have hF₂_conf : ConformsWith G₂ F₂ (fun e : ↥E₂ ↦ f e.1) := by
    refine ⟨fun e he ↦ hconf.1 e.1 (Finset.mem_filter.mp he).2, fun v hv ↦ ?_⟩
    by_cases hvs : v.1 = vStar
    · left; rw [hnet_vStar_G₂ f v hvs]; simp [G₂, cutVertexSubnetwork, hvs]
    · have hv₂' : v.1 ∈ V₂ := (Finset.mem_insert.mp v.2).resolve_left hvs
      have heq := cutVertex_incidence_mulVec_eq G vStar V₂ V₁ E₂ E₁ hV_disj.symm hv₂
        hE_disj.symm (Finset.union_comm E₁ E₂ ▸ hE_univ) hE₁ G₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
        f v hv₂'
      change ((-(G₂.incidenceMatrix *ᵥ (fun e : ↥E₂ ↦ f e.1)) v : ℝ) : EReal) =
          (G₂.pLower v : EReal) ∨
        ((-(G₂.incidenceMatrix *ᵥ (fun e : ↥E₂ ↦ f e.1)) v : ℝ) : EReal) = (G₂.pUpper v : EReal)
      rw [heq]; simpa [G₂, cutVertexSubnetwork, hvs] using hconf.2 v.1 (Finset.mem_filter.mp hv).2
  exact cutVertex_eqOn_of_subnetwork G₂ hnd₂ F₂ hF₂_tree hF₂_conf
    (hrestrict₂ hf rfl) (hrestrict₂ hf₁ hnet₂_eq.1) (hrestrict₂ hf₂ hnet₂_eq.2) hopen

private lemma cutVertex_aux {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E)
    (vStar : V) (V₁ V₂ : Finset V) (E₁ E₂ : Finset E)
    (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ)
    (hE_disj : Disjoint E₁ E₂) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, G.src e ∈ insert vStar V₁ ∧ G.dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, G.src e ∈ insert vStar V₂ ∧ G.dst e ∈ insert vStar V₂)
    (hconn₁ : (underlyingSimpleGraph
      (fun e : E₁ ↦ (⟨G.src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨G.dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))).Connected)
    (hconn₂ : (underlyingSimpleGraph
      (fun e : E₂ ↦ (⟨G.src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨G.dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))).Connected)
    (hnd₁ : IsWeightedGraphNonDegenerate
      (fun e : E₁ ↦ (⟨G.src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨G.dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ G.b e.1))
    (hnd₂ : IsWeightedGraphNonDegenerate
      (fun e : E₂ ↦ (⟨G.src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨G.dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ G.b e.1)) :
    G.IsFixedBoundsNonDegenerate := by
  rw [isFixedBoundsNonDegenerate_iff_conformsWith_imp_extreme]
  intro f hf F hF hconf
  rcases (isAlphaTree_iff_size_eq G F).mp hF with ⟨⟨α, hinj, hinc, hacyc⟩, hsz⟩
  rw [mem_extremePoints]; refine ⟨hf, fun f₁ hf₁ f₂ hf₂ hopen ↦ ?_⟩
  have hpair : ∀ e : E, f₁ e = f e ∧ f₂ e = f e := by
    by_cases hv : vStar ∈ F.vertexSet
    · by_cases hα : α ⟨vStar, hv⟩ ∈ E₁
      · have heq₂ := cutVertex_eqOn_left_of_alpha_notMem G vStar V₂ V₁ E₂ E₁
          hV_disj.symm hv₂ hv₁ (by simpa [Finset.union_comm] using hV_univ) hE_disj.symm
          (Finset.union_comm E₁ E₂ ▸ hE_univ) hE₂ hE₁ hconn₂ hnd₂ hinj hinc hacyc hsz
          (fun _ hm ↦ Finset.disjoint_left.mp hE_disj hα hm) hf hf₁ hf₂ hconf hopen
        have heq₁ := cutVertex_eqOn_right_of_alpha_mem G vStar V₂ V₁ E₂ E₁
          hV_disj.symm hv₂ hv₁ (by simpa [Finset.union_comm] using hV_univ) hE_disj.symm
          (Finset.union_comm E₁ E₂ ▸ hE_univ) hE₂ hE₁ hconn₁ hnd₁ hinj hinc hacyc hsz
          hv hα hf hf₁ hf₂ hconf hopen heq₂
        exact fun e ↦ (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ e)).elim (heq₁ e) (heq₂ e)
      · have hα_in₂ : α ⟨vStar, hv⟩ ∈ E₂ :=
          (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ _)).resolve_left hα
        have heq₁ := cutVertex_eqOn_left_of_alpha_notMem G vStar V₁ V₂ E₁ E₂
          hV_disj hv₁ hv₂ hV_univ hE_disj hE_univ hE₁ hE₂ hconn₁ hnd₁ hinj hinc hacyc hsz
          (fun _ hm ↦ hα hm) hf hf₁ hf₂ hconf hopen
        have heq₂ := cutVertex_eqOn_right_of_alpha_mem G vStar V₁ V₂ E₁ E₂
          hV_disj hv₁ hv₂ hV_univ hE_disj hE_univ hE₁ hE₂ hconn₂ hnd₂ hinj hinc hacyc hsz
          hv hα_in₂ hf hf₁ hf₂ hconf hopen heq₁
        exact fun e ↦ (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ e)).elim (heq₁ e) (heq₂ e)
    · have heq₁ := cutVertex_eqOn_left_of_alpha_notMem G vStar V₁ V₂ E₁ E₂
        hV_disj hv₁ hv₂ hV_univ hE_disj hE_univ hE₁ hE₂ hconn₁ hnd₁ hinj hinc hacyc hsz
        (fun hv' ↦ absurd hv' hv) hf hf₁ hf₂ hconf hopen
      have heq₂ := cutVertex_eqOn_left_of_alpha_notMem G vStar V₂ V₁ E₂ E₁
        hV_disj.symm hv₂ hv₁ (by simpa [Finset.union_comm] using hV_univ) hE_disj.symm
        (Finset.union_comm E₁ E₂ ▸ hE_univ) hE₂ hE₁ hconn₂ hnd₂ hinj hinc hacyc hsz
        (fun hv' ↦ absurd hv' hv) hf hf₁ hf₂ hconf hopen
      exact fun e ↦ (Finset.mem_union.mp (hE_univ ▸ Finset.mem_univ e)).elim (heq₁ e) (heq₂ e)
  exact ⟨funext fun e ↦ (hpair e).1, funext fun e ↦ (hpair e).2⟩

/-- Cut-vertex composition for weighted graphs (`thm:1-con-nondeg`): if `(V, E)` decomposes across
a single cut-vertex `vStar` into two weakly connected non-degenerate subgraphs on `(insert vStar V₁,
E₁)` and `(insert vStar V₂, E₂)`, then `(V, E, b)` is alpha-tree non-degenerate. -/
theorem isWeightedGraphNonDegenerate_cutVertex {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V) (b : E → ℝ)
    (vStar : V) (V₁ V₂ : Finset V) (E₁ E₂ : Finset E)
    (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ)
    (hE_disj : Disjoint E₁ E₂) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, src e ∈ insert vStar V₁ ∧ dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, src e ∈ insert vStar V₂ ∧ dst e ∈ insert vStar V₂)
    (hconn₁ : (underlyingSimpleGraph
      (fun e : E₁ ↦ (⟨src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))).Connected)
    (hconn₂ : (underlyingSimpleGraph
      (fun e : E₂ ↦ (⟨src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))).Connected)
    (hnd₁ : IsWeightedGraphNonDegenerate
      (fun e : E₁ ↦ (⟨src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ b e.1))
    (hnd₂ : IsWeightedGraphNonDegenerate
      (fun e : E₂ ↦ (⟨src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ b e.1)) :
    IsWeightedGraphNonDegenerate src dst b := by
  intro G hsrc hdst hb_eq
  cases G; dsimp only at hsrc hdst hb_eq; subst hsrc hdst hb_eq
  exact cutVertex_aux _ vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hv₂ hV_univ hE_disj hE_univ
    hE₁ hE₂ hconn₁ hconn₂ hnd₁ hnd₂

/-- Topology-level cut-vertex composition (`thm:1-con-nondeg`): if both cut-vertex halves are
weakly connected and topology non-degenerate, then `(src, dst)` is topology non-degenerate. -/
theorem isTopologyNonDegenerate_cutVertex {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V)
    (vStar : V) (V₁ V₂ : Finset V) (E₁ E₂ : Finset E)
    (hV_disj : Disjoint V₁ V₂) (hv₁ : vStar ∉ V₁) (hv₂ : vStar ∉ V₂)
    (hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ)
    (hE_disj : Disjoint E₁ E₂) (hE_univ : E₁ ∪ E₂ = Finset.univ)
    (hE₁ : ∀ e ∈ E₁, src e ∈ insert vStar V₁ ∧ dst e ∈ insert vStar V₁)
    (hE₂ : ∀ e ∈ E₂, src e ∈ insert vStar V₂ ∧ dst e ∈ insert vStar V₂)
    (hconn₁ : (underlyingSimpleGraph
      (fun e : E₁ ↦ (⟨src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁)))).Connected)
    (hconn₂ : (underlyingSimpleGraph
      (fun e : E₂ ↦ (⟨src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))).Connected)
    (hnd₁ : IsTopologyNonDegenerate
      (fun e : E₁ ↦ (⟨src e.1, (hE₁ e.1 e.2).1⟩ : ↥(insert vStar V₁)))
      (fun e : E₁ ↦ (⟨dst e.1, (hE₁ e.1 e.2).2⟩ : ↥(insert vStar V₁))))
    (hnd₂ : IsTopologyNonDegenerate
      (fun e : E₂ ↦ (⟨src e.1, (hE₂ e.1 e.2).1⟩ : ↥(insert vStar V₂)))
      (fun e : E₂ ↦ (⟨dst e.1, (hE₂ e.1 e.2).2⟩ : ↥(insert vStar V₂)))) :
    IsTopologyNonDegenerate src dst :=
  (isTopologyNonDegenerate_iff_forall_weightedGraph src dst).mpr fun b ↦
    isWeightedGraphNonDegenerate_cutVertex src dst b vStar V₁ V₂ E₁ E₂ hV_disj hv₁ hv₂ hV_univ
      hE_disj hE_univ hE₁ hE₂ hconn₁ hconn₂
      ((isTopologyNonDegenerate_iff_forall_weightedGraph _ _).mp hnd₁ _)
      ((isTopologyNonDegenerate_iff_forall_weightedGraph _ _).mp hnd₂ _)

end CutVertexComposition

end Papers.arxiv_2308_07396

end
