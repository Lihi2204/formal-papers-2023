module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Preechaya Sanyatit,
   "Union vertex-distinguishing edge colorings", arXiv:2303.02757 (v1),
   https://arxiv.org/abs/2303.02757v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2303_02757.OneStar

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# 1-Star Forests and Spanning 1-Star Forest Decomposition

This module develops forests of `1`-stars (`Papers.arxiv_2303_02757.IsOneStarForest`) and proves
that every finite graph without connected components of order at most two contains a spanning
forest of `1`-stars (`Papers.arxiv_2303_02757.exists_spanning_isOneStarForest`).

## Main declarations

* `Papers.arxiv_2303_02757.IsOneStarForest`: predicate that every connected component of a graph
  is a `1`-star.
* `Papers.arxiv_2303_02757.IsOneStarForest.isAcyclic`: every `1`-star forest is acyclic.
* `Papers.arxiv_2303_02757.iso_isOneStarForest_iff`: graph isomorphisms preserve `1`-star
  forests across arbitrary universes.
* `Papers.arxiv_2303_02757.IsOneStar.isOneStarForest`: every single `1`-star is a `1`-star
  forest.
* `Papers.arxiv_2303_02757.IsOneStarForest.sum`: the disjoint sum of two `1`-star forests is a
  `1`-star forest.
* `Papers.arxiv_2303_02757.exists_spanning_isOneStarForest`: every finite graph whose connected
  components all have at least three vertices contains a spanning forest of `1`-stars.

## Source correspondence

* Forests of `1`-stars (`main.tex`, lines 125–127): `IsOneStarForest`.
* Spanning `1`-star forest reduction inside the proof of `\label{thm:main}` (`main.tex`,
  lines 144–150): `exists_spanning_isOneStarForest`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2303_02757

open SimpleGraph

/-! ### Forests of 1-stars -/

/-- A simple graph `F` is a forest of `1`-stars if every connected component of `F` is a
`1`-star. -/
def IsOneStarForest {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ C : F.ConnectedComponent, IsOneStar C.toSimpleGraph

/-- Explicit characterization of `IsOneStarForest`. -/
theorem isOneStarForest_def {V : Type*} (F : SimpleGraph V) :
    IsOneStarForest F ↔ ∀ C : F.ConnectedComponent, IsOneStar C.toSimpleGraph := Iff.rfl

@[simp, grind =]
theorem isOneStarForest_iff {V : Type*} {F : SimpleGraph V} :
    IsOneStarForest F ↔ ∀ C : F.ConnectedComponent, IsOneStar C.toSimpleGraph := Iff.rfl

/-- Every forest of `1`-stars is acyclic. -/
theorem IsOneStarForest.isAcyclic {V : Type*} {F : SimpleGraph V} (hF : IsOneStarForest F) :
    F.IsAcyclic := by
  refine isAcyclic_iff_subsingleton_path.mpr fun u v ↦ ⟨fun p q ↦ ?_⟩
  let C : F.ConnectedComponent := F.connectedComponentMk u
  have hpC : ∀ x ∈ p.1.support, x ∈ C.supp := fun x hx ↦
    ConnectedComponent.eq.mpr (p.1.reachable_of_mem_support p.1.start_mem_support hx).symm
  have hqC : ∀ x ∈ q.1.support, x ∈ C.supp := fun x hx ↦
    ConnectedComponent.eq.mpr (q.1.reachable_of_mem_support q.1.start_mem_support hx).symm
  let p' : C.toSimpleGraph.Walk ⟨u, rfl⟩ ⟨v, hpC v p.1.end_mem_support⟩ := p.1.induce C.supp hpC
  let q' : C.toSimpleGraph.Walk ⟨u, rfl⟩ ⟨v, hpC v p.1.end_mem_support⟩ := q.1.induce C.supp hqC
  have hp' : p'.IsPath := by have h := p.2; rw [← Walk.map_induce p.1 hpC] at h; exact h.of_map
  have hq' : q'.IsPath := by have h := q.2; rw [← Walk.map_induce q.1 hqC] at h; exact h.of_map
  have heq := ((hF C).isTree.isAcyclic.subsingleton_path _ _).elim ⟨p', hp'⟩ ⟨q', hq'⟩
  apply Subtype.ext
  rw [← Walk.map_induce p.1 hpC, ← Walk.map_induce q.1 hqC]
  exact congrArg (fun r : C.toSimpleGraph.Path _ _ ↦ r.1.map (Embedding.induce C.supp).toHom) heq

/-- A graph is a forest of `1`-stars if and only if it is acyclic and every connected component is
a `1`-star. -/
theorem isOneStarForest_iff_isAcyclic_and_forall {V : Type*} {F : SimpleGraph V} :
    IsOneStarForest F ↔ F.IsAcyclic ∧ ∀ C : F.ConnectedComponent, IsOneStar C.toSimpleGraph :=
  ⟨fun hF ↦ ⟨hF.isAcyclic, hF⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Every connected component of a `1`-star forest has `ENat.card` at least `3`. -/
theorem IsOneStarForest.three_le_enatCard_connectedComponent {V : Type*} {F : SimpleGraph V}
    (hF : IsOneStarForest F) (C : F.ConnectedComponent) : 3 ≤ ENat.card C :=
  (hF C).three_le_enatCard

/-- Every connected component of a finite `1`-star forest has at least `3` vertices. -/
theorem IsOneStarForest.three_le_card_connectedComponent {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : IsOneStarForest F) (C : F.ConnectedComponent) : 3 ≤ Nat.card C :=
  (hF C).three_le_card

/-- Graph isomorphisms preserve `IsOneStarForest` across arbitrary universes. -/
theorem iso_isOneStarForest_iff {V : Type u} {V' : Type v} {F : SimpleGraph V}
    {F' : SimpleGraph V'} (f : F ≃g F') : IsOneStarForest F ↔ IsOneStarForest F' := by
  have compIso : ∀ (C : F.ConnectedComponent),
      C.toSimpleGraph ≃g (f.connectedComponentEquiv C).toSimpleGraph := fun C ↦
    { toEquiv := C.isoEquivSupp f
      map_rel_iff' := fun {x y} ↦ by
        simp [ConnectedComponent.toSimpleGraph, ConnectedComponent.isoEquivSupp, f.map_adj_iff] }
  refine ⟨fun hF C' ↦ ?_, fun hF' C ↦ (iso_isOneStar_iff (compIso C)).mpr (hF' _)⟩
  let C := f.connectedComponentEquiv.symm C'
  have hCC' : f.connectedComponentEquiv C = C' := f.connectedComponentEquiv.apply_symm_apply C'
  exact hCC' ▸ (iso_isOneStar_iff (compIso C)).mp (hF C)

/-- Every single `1`-star is also a forest of `1`-stars. -/
theorem IsOneStar.isOneStarForest {V : Type*} {G : SimpleGraph V} (hG : IsOneStar G) :
    IsOneStarForest G := fun C ↦ by
  obtain ⟨u, hu⟩ := C.nonempty_supp
  have hall (v : V) : v ∈ C.supp :=
    C.mem_supp_iff v |>.mpr ((ConnectedComponent.eq.mpr (hG.isTree.connected v u)).trans hu)
  exact (iso_isOneStar_iff ⟨⟨Subtype.val, fun v ↦ ⟨v, hall v⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, Iff.rfl⟩).mpr hG

private lemma sum_reachable_inl_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (u v : V) : (G ⊕g H).Reachable (.inl u) (.inl v) ↔ G.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map Embedding.sumInl.toHom⟩
  have aux : ∀ {x y : V ⊕ W}, (G ⊕g H).Walk x y →
      ∀ u' v', x = .inl u' → y = .inl v' → G.Reachable u' v' := by
    intro x y q
    induction q with
    | nil =>
      rintro u' v' rfl h
      cases Sum.inl.inj h
      exact Reachable.rfl
    | @cons a b c hab q' ih =>
      rintro u' v' rfl rfl
      cases b with
      | inl w => exact (sum_adj_inl.mp hab).reachable.trans (ih w v' rfl rfl)
      | inr w => exact (not_adj_sum_inl_inr u' w hab).elim
  exact aux p u v rfl rfl

private lemma isOneStar_connectedComponentMk_sum_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsOneStarForest G) (v : V) :
    IsOneStar ((G ⊕g H).connectedComponentMk (.inl v)).toSimpleGraph := by
  let C_G : G.ConnectedComponent := G.connectedComponentMk v
  let C : (G ⊕g H).ConnectedComponent := (G ⊕g H).connectedComponentMk (.inl v)
  let eqv : C_G ≃ C :=
    { toFun u := ⟨.inl u.1, ConnectedComponent.eq.mpr
        ((sum_reachable_inl_iff u.1 v).mpr (ConnectedComponent.eq.mp u.2))⟩
      invFun z := match hz : z.1 with
        | .inl u => ⟨u, ConnectedComponent.eq.mpr
            ((sum_reachable_inl_iff u v).mp (ConnectedComponent.eq.mp (hz ▸ z.2)))⟩
        | .inr w => False.elim
            (not_reachable_sum_inl_inr v w (ConnectedComponent.eq.mp (hz ▸ z.2)).symm)
      left_inv u := by ext; rfl
      right_inv z := by
        rcases z with ⟨u | w, hz⟩
        · rfl
        · exact False.elim (not_reachable_sum_inl_inr v w (ConnectedComponent.eq.mp hz).symm) }
  let φ : C_G.toSimpleGraph ≃g C.toSimpleGraph :=
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ sum_adj_inl (G := G) (H := H) (v := x.1) (v' := y.1) }
  exact (iso_isOneStar_iff φ).mp (isOneStarForest_iff.mp hG C_G)

/-- The disjoint sum of two `1`-star forests is again a `1`-star forest. -/
theorem IsOneStarForest.sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsOneStarForest G) (hH : IsOneStarForest H) :
    IsOneStarForest (G ⊕g H) := by
  refine isOneStarForest_iff.mpr fun C ↦ ?_
  induction C using ConnectedComponent.ind with
  | _ z =>
    rcases z with v | w
    · exact isOneStar_connectedComponentMk_sum_inl hG v
    · let ψ : G ⊕g H ≃g H ⊕g G := Iso.sumComm
      let C₁ := (G ⊕g H).connectedComponentMk (.inr w)
      let C₂ := (H ⊕g G).connectedComponentMk (.inl w)
      let compIso : C₁.toSimpleGraph ≃g C₂.toSimpleGraph :=
        { toEquiv := C₁.isoEquivSupp ψ
          map_rel_iff' := fun {x y} ↦ ψ.map_adj_iff }
      exact (iso_isOneStar_iff compIso).mpr (isOneStar_connectedComponentMk_sum_inl hH w)

/-! ### Spanning 1-star forest decomposition -/

private lemma subdivideEdges_adj_rec {V₁ V₂ : Type*} {G : SimpleGraph V₁} {M : Set (Sym2 V₁)}
    {H : SimpleGraph V₂} (f : V₁ ⊕ M → V₂)
    (h1 : ∀ u v : V₁, (G.subdivideEdges M).Adj (.inl u) (.inl v) → H.Adj (f (.inl u)) (f (.inl v)))
    (h2 : ∀ (u : V₁) (s : M), (G.subdivideEdges M).Adj (.inl u) (.inr s) →
      H.Adj (f (.inl u)) (f (.inr s)))
    {a b : V₁ ⊕ M} (hab : (G.subdivideEdges M).Adj a b) : H.Adj (f a) (f b) := by
  rcases a with u | s <;> rcases b with v | s'
  · exact h1 u v hab
  · exact h2 u s' hab
  · exact (h2 v s hab.symm).symm
  · exact (not_subdivideEdges_adj_inr_inr G M s s' hab).elim

private noncomputable def isoOfEquivOfHom {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (hconn : H₁.Preconnected) (hacyc : H₂.IsAcyclic) (e : V₁ ≃ V₂)
    (hom : ∀ ⦃x y : V₁⦄, H₁.Adj x y → H₂.Adj (e x) (e y)) : H₁ ≃g H₂ where
  toEquiv := e
  map_rel_iff' := by
    intro x y
    refine ⟨fun hadj ↦ ?_, fun h ↦ hom h⟩
    let f : H₁ →g H₂ := ⟨e, fun h ↦ hom h⟩
    obtain ⟨p, hp⟩ := hconn.exists_isPath x y
    have hp' : (p.map f).IsPath := hp.map (f := f) e.injective
    have heq := (hacyc.subsingleton_path (e x) (e y)).elim ⟨p.map f, hp'⟩ (.singleton hadj)
    have hedges : (p.map f).edges = [s(e x, e y)] := by
      simpa using congrArg (fun q : H₂.Path (e x) (e y) ↦ q.1.edges) heq
    rw [Walk.edges_map] at hedges
    cases hp_edges : p.edges with
    | nil => rw [hp_edges] at hedges; simp at hedges
    | cons e₀ tl =>
      rw [hp_edges, List.map_cons, List.cons.injEq] at hedges
      have he₀ : e₀ = s(x, y) := Sym2.map.injective e.injective hedges.1
      exact p.adj_of_mem_edges (hp_edges ▸ he₀ ▸ List.mem_cons_self)

private lemma isOneStar_of_tree_of_three_le_degree {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {r : W} [DecidableRel T.Adj] (hr : 3 ≤ T.degree r)
    (harm : ∀ u : W, T.Adj r u → (T.edgeSide u r).card ≤ 2) :
    IsOneStar T := by
  classical
  have hbr : ∀ ⦃x y : W⦄, T.Adj x y → T.IsBridge s(x, y) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
  have hdisj : ∀ {u₁ u₂ : W}, T.Adj r u₁ → T.Adj r u₂ → ∀ {z : W},
      z ∈ T.edgeSide u₁ r → z ∈ T.edgeSide u₂ r → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ z hz₁ hz₂
    by_contra hne
    obtain ⟨q⟩ := mem_edgeSide.mp hz₂
    have hr_notMem : r ∉ q.support := fun hrq ↦
      (hbr hu₂.symm).notMem_edgeSide (mem_edgeSide.mpr (q.takeUntil r hrq).reachable)
    have he_notMem : s(u₁, r) ∉ q.edges := fun he ↦ hr_notMem (q.snd_mem_support_of_mem_edges he)
    have hq₁ : (T.deleteEdges {s(u₁, r)}).Reachable u₂ z :=
      ⟨(q.mapLe (T.deleteEdges_le _)).toDeleteEdge s(u₁, r) (by simpa using he_notMem)⟩
    have hru₂ : (T.deleteEdges {s(u₁, r)}).Adj r u₂ := by
      refine deleteEdges_adj.mpr ⟨hu₂, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      exacts [T.loopless.irrefl _ hu₂, hne rfl]
    exact (hbr hu₁.symm).notMem_edgeSide
      (mem_edgeSide.mpr ((mem_edgeSide.mp hz₁).trans (hq₁.symm.trans hru₂.symm.reachable)))
  let U : Set W := {u : W | T.Adj r u ∧ (T.edgeSide u r).card = 2}
  let r₀ : ↥Uᶜ := ⟨r, fun h ↦ T.loopless.irrefl r h.1⟩
  have hleaf_ex (u : ↥U) : ∃ y : W, y ∈ (T.edgeSide u.1 r).erase u.1 := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (self_mem_edgeSide T u.1 r), u.2.2]; omega
  let leaf : ↥U → W := fun u ↦ (hleaf_ex u).choose
  have hleaf_spec (u : ↥U) : leaf u ∈ T.edgeSide u.1 r ∧ leaf u ≠ u.1 := by
    have h := Finset.mem_erase.mp (hleaf_ex u).choose_spec
    exact ⟨h.2, h.1⟩
  have hleaf_eq (u : ↥U) {z : W} (hz : z ∈ T.edgeSide u.1 r) (hzu : z ≠ u.1) : z = leaf u := by
    have h1 : ((T.edgeSide u.1 r).erase u.1).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (self_mem_edgeSide T u.1 r), u.2.2]
    exact Finset.card_le_one.mp h1 z (Finset.mem_erase.mpr ⟨hzu, hz⟩)
      (leaf u) (hleaf_ex u).choose_spec
  have hleaf_adj (u : ↥U) : T.Adj u.1 (leaf u) := by
    have hmem := (hleaf_spec u).1; have hne := (hleaf_spec u).2
    generalize leaf u = y at hmem hne ⊢
    obtain ⟨p⟩ := mem_edgeSide.mp hmem
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ hadj _ =>
      rw [hleaf_eq u hmem hne,
        ← hleaf_eq u (mem_edgeSide.mpr hadj.reachable) (T.deleteEdges_le _ hadj).ne.symm]
      exact T.deleteEdges_le _ hadj
  have hleaf_not_adj_r (u : ↥U) : ¬T.Adj r (leaf u) := fun hradj ↦
    (hbr u.2.1.symm).notMem_edgeSide_of_adj hradj (hleaf_spec u).2 (hleaf_spec u).1
  let leafW₀ (u : ↥U) : ↥Uᶜ := ⟨leaf u, fun h ↦ hleaf_not_adj_r u h.1⟩
  have hleafW₀_ne (u : ↥U) : r₀ ≠ leafW₀ u := fun h ↦ by
    have hv : r = leaf u := congrArg Subtype.val h
    exact (hbr u.2.1.symm).notMem_edgeSide (hv ▸ (hleaf_spec u).1)
  let edgeU (u : ↥U) : Sym2 ↥Uᶜ := s(r₀, leafW₀ u)
  have hedgeU_mem (u : ↥U) : edgeU u ∈ (starGraph r₀).edgeSet :=
    starGraph_center_adj (hleafW₀_ne u)
  have hedgeU_inj : Function.Injective edgeU := fun u₁ u₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨h0, _⟩
    · have hv : leaf u₁ = leaf u₂ := congrArg Subtype.val h12
      exact Subtype.ext (hdisj u₁.2.1 u₂.2.1 (hleaf_spec u₁).1 (hv ▸ (hleaf_spec u₂).1))
    · exact (hleafW₀_ne u₂ h0).elim
  let M : Set (Sym2 ↥Uᶜ) := Set.range edgeU
  have hM : M ⊆ (starGraph r₀).edgeSet := by rintro _ ⟨u, rfl⟩; exact hedgeU_mem u
  let β : ↥U ≃ M := Equiv.ofInjective edgeU hedgeU_inj
  let eqv : ↥Uᶜ ⊕ M ≃ W :=
    (Equiv.sumCongr (.refl _) β.symm).trans ((Equiv.sumComm ↥Uᶜ ↥U).trans (Equiv.Set.sumCompl U))
  have hIso : (starGraph r₀).subdivideEdges M ≃g T := by
    refine isoOfEquivOfHom (isTree_subdivideEdges_starGraph r₀ hM).connected.preconnected
      hT.isAcyclic eqv fun a b hab ↦ subdivideEdges_adj_rec eqv ?_ ?_ hab
    · intro x y hxy
      wlog hx : x = r₀ generalizing x y
      · obtain ⟨hxy_adj, _⟩ := (subdivideEdges_adj_inl_inl (starGraph r₀) M x y).mp hxy
        exact (this y x hxy.symm ((starGraph_adj.mp hxy_adj).2.resolve_left hx)).symm
      subst hx
      obtain ⟨hxy_adj, hnotM⟩ := (subdivideEdges_adj_inl_inl (starGraph r₀) M r₀ y).mp hxy
      have hyr : y.1 ≠ r := fun h ↦ (starGraph_adj.mp hxy_adj).1 (Subtype.ext h.symm)
      change T.Adj r y.1
      by_contra hnot_adj
      obtain ⟨u, hru, hyu⟩ := (hT.connected r y.1).exists_adj_mem_edgeSide hyr
      have hyu_ne : y.1 ≠ u := fun h ↦ hnot_adj (h ▸ hru)
      have hu2 : (T.edgeSide u r).card = 2 := by
        have hle2 := harm u hru
        have hgt1 : 1 < (T.edgeSide u r).card := Finset.one_lt_card.mpr
          ⟨y.1, hyu, u, self_mem_edgeSide T u r, hyu_ne⟩
        omega
      let uU : ↥U := ⟨u, hru, hu2⟩
      have hy_leaf : y = leafW₀ uU := Subtype.ext (hleaf_eq uU hyu hyu_ne)
      exact hnotM ⟨uU, by simp [edgeU, hy_leaf]⟩
    · intro x s hxs
      rw [subdivideEdges_adj_inl_inr_of_subset hM] at hxs
      let u : ↥U := β.symm s
      have hs : s = β u := (β.apply_symm_apply s).symm
      rw [hs] at hxs ⊢
      change x ∈ edgeU u at hxs
      simp only [eqv, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
        Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inl,
        Sum.swap_inr, Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
      rcases Sym2.mem_iff.mp hxs with rfl | rfl
      · exact u.2.1
      · exact (hleaf_adj u).symm
  rw [isOneStar_iff]
  refine ⟨↥Uᶜ, r₀, M, hM, ?_, ⟨hIso.symm⟩⟩
  let emb : T.neighborFinset r → ↥Uᶜ := fun z ↦
    if hzU : z.1 ∈ U then leafW₀ ⟨z.1, hzU⟩ else ⟨z.1, hzU⟩
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦ by
    have hr₁ : T.Adj r z₁.1 := (T.mem_neighborFinset r z₁.1).mp z₁.2
    have hr₂ : T.Adj r z₂.1 := (T.mem_neighborFinset r z₂.1).mp z₂.2
    simp only [emb] at h
    split_ifs at h with h₁ h₂ h₂
    · have heq := hedgeU_inj (congrArg (fun z ↦ s(r₀, z)) h)
      exact Subtype.ext (congrArg Subtype.val heq : (⟨z₁.1, h₁⟩ : ↥U).1 = (⟨z₂.1, h₂⟩ : ↥U).1)
    · have hv : leaf ⟨z₁.1, h₁⟩ = z₂.1 := congrArg Subtype.val h
      exact (hleaf_not_adj_r ⟨z₁.1, h₁⟩ (hv.symm ▸ hr₂)).elim
    · have hv : z₁.1 = leaf ⟨z₂.1, h₂⟩ := congrArg Subtype.val h
      exact (hleaf_not_adj_r ⟨z₂.1, h₂⟩ (hv ▸ hr₁)).elim
    · exact Subtype.ext (congrArg Subtype.val h : (⟨z₁.1, h₁⟩ : ↥Uᶜ).1 = (⟨z₂.1, h₂⟩ : ↥Uᶜ).1)
  have hcard_le : Fintype.card (T.neighborFinset r) ≤ Fintype.card ↥Uᶜ :=
    Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_coe, T.card_neighborFinset_eq_degree] at hcard_le
  rw [ENat.card_eq_coe_fintype_card]
  exact show ((3 : ℕ) : ℕ∞) ≤ ((Fintype.card ↥Uᶜ : ℕ) : ℕ∞) from Nat.cast_le.mpr (by omega)

private lemma isOneStar_of_tree_of_degree_le_two {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hW3 : 3 ≤ Fintype.card W)
    (hdeg2 : ∀ x : W, T.degree x ≤ 2)
    (hmin : ∀ ⦃x y : W⦄, T.Adj x y → (T.edgeSide x y).card ≤ 2 ∨ (T.edgeSide y x).card ≤ 2) :
    IsOneStar T := by
  obtain ⟨φ⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
  have hm5 : Fintype.card W ≤ 5 := by
    by_contra! hm6
    let v : Fin 6 → W := fun i ↦ φ.symm ⟨i.1, by omega⟩
    have hvinj : Function.Injective v := fun i j hij ↦ by
      have h := congrArg Fin.val (φ.symm.injective hij)
      exact Fin.ext (by simpa using h)
    have hadj_consec (i j : Fin 6) (hij : i.1 + 1 = j.1) : T.Adj (v i) (v j) := by
      rw [φ.adj_iff_of_pathGraph]; simp [v, hij]
    have h23 : T.Adj (v 2) (v 3) := hadj_consec 2 3 rfl
    have hnotMem (i j : Fin 6) (hset : ({i, j} : Finset (Fin 6)) ≠ {2, 3}) :
        s(v i, v j) ∉ ({s(v 2, v 3)} : Set (Sym2 W)) := fun heq ↦ hset (by
      ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hvinj h1, hvinj h2]
      · rw [hvinj h1, hvinj h2, or_comm])
    have hv1 : v 1 ∈ T.edgeSide (v 2) (v 3) :=
      mem_edgeSide.mpr (deleteEdges_adj.mpr
        ⟨(hadj_consec 1 2 rfl).symm, hnotMem 2 1 (by decide)⟩).reachable
    have hv0 : v 0 ∈ T.edgeSide (v 2) (v 3) :=
      mem_edgeSide.mpr ((mem_edgeSide.mp hv1).trans (deleteEdges_adj.mpr
        ⟨(hadj_consec 0 1 rfl).symm, hnotMem 1 0 (by decide)⟩).reachable)
    have hv4 : v 4 ∈ T.edgeSide (v 3) (v 2) := by
      refine mem_edgeSide.mpr ?_; rw [Sym2.eq_swap]
      exact (deleteEdges_adj.mpr ⟨hadj_consec 3 4 rfl, hnotMem 3 4 (by decide)⟩).reachable
    have hv5 : v 5 ∈ T.edgeSide (v 3) (v 2) := by
      refine mem_edgeSide.mpr ((mem_edgeSide.mp hv4).trans ?_); rw [Sym2.eq_swap]
      exact (deleteEdges_adj.mpr ⟨hadj_consec 4 5 rfl, hnotMem 4 5 (by decide)⟩).reachable
    have three_le_side (i j k : Fin 6) (s : Finset W) (hd : ({i, j, k} : Finset (Fin 6)).card = 3)
        (hi : v i ∈ s) (hj : v j ∈ s) (hk : v k ∈ s) : 3 ≤ s.card := by
      have hsub : Finset.map ⟨v, hvinj⟩ {i, j, k} ⊆ s := by
        intro z hz; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
          Function.Embedding.coeFn_mk] at hz
        rcases hz with ⟨_, rfl | rfl | rfl, rfl⟩; exacts [hi, hj, hk]
      simpa [hd] using Finset.card_le_card hsub
    have hleft3 := three_le_side 0 1 2 _ rfl hv0 hv1 (self_mem_edgeSide T (v 2) (v 3))
    have hright3 := three_le_side 3 4 5 _ rfl (self_mem_edgeSide T (v 3) (v 2)) hv4 hv5
    rcases hmin h23 with h | h <;> omega
  have hm_cases : Fintype.card W = 3 ∨ Fintype.card W = 4 ∨ Fintype.card W = 5 := by omega
  rcases hm_cases with hm | hm | hm
  · rw [hm] at φ; exact (iso_isOneStar_iff φ).mpr isOneStar_pathGraph_three
  · rw [hm] at φ; exact (iso_isOneStar_iff φ).mpr isOneStar_pathGraph_four
  · rw [hm] at φ; exact (iso_isOneStar_iff φ).mpr isOneStar_pathGraph_five

/-- Every finite graph `G` without connected components of order at most two contains a spanning
forest `F ≤ G` of `1`-stars. -/
theorem exists_spanning_isOneStarForest {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : ∀ C : G.ConnectedComponent, 3 ≤ Nat.card C) :
    ∃ F ≤ G, IsOneStarForest F := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨F₀, hF₀G, hF₀acyc, hF₀reach⟩ := G.exists_isAcyclic_reachable_eq_le
  let good : Set (SimpleGraph V) :=
    {H | H ≤ G ∧ H.IsAcyclic ∧ ∀ C : H.ConnectedComponent, 3 ≤ Nat.card C}
  have hF₀good : F₀ ∈ good := by
    refine ⟨hF₀G, hF₀acyc, fun C ↦ ?_⟩
    induction C using ConnectedComponent.ind with
    | _ v =>
      have hsupp : (F₀.connectedComponentMk v).supp = (G.connectedComponentMk v).supp := by
        ext x; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hF₀reach]
      rw [← ConnectedComponent.ncard_supp, hsupp, ConnectedComponent.ncard_supp]
      exact hG (G.connectedComponentMk v)
  have hwf : WellFounded (fun H₁ H₂ : SimpleGraph V ↦ Nat.card H₁.edgeSet < Nat.card H₂.edgeSet) :=
    InvImage.wf (fun H : SimpleGraph V ↦ Nat.card H.edgeSet) wellFounded_lt
  obtain ⟨F, ⟨hFG, hFacyc, hFcard⟩, hFmin⟩ := hwf.has_min good ⟨F₀, hF₀good⟩
  refine ⟨F, hFG, fun C ↦ ?_⟩
  let T : SimpleGraph C := C.toSimpleGraph
  have : Fintype C := Fintype.ofFinite C
  have hT : T.IsTree := hFacyc.isTree_connectedComponent C
  have hC3 : 3 ≤ Fintype.card C := by rw [Fintype.card_eq_nat_card]; exact hFcard C
  have hmin : ∀ ⦃x y : C⦄, T.Adj x y → (T.edgeSide x y).card ≤ 2 ∨ (T.edgeSide y x).card ≤ 2 := by
    intro x y hxy
    by_contra! hboth
    obtain ⟨hx3, hy3⟩ := hboth
    let F' : SimpleGraph V := F.deleteEdges {s(x.1, y.1)}
    have hF'G : F' ≤ G := (F.deleteEdges_le _).trans hFG
    have hF'acyc : F'.IsAcyclic := hFacyc.anti (F.deleteEdges_le _)
    have hF'lt : Nat.card F'.edgeSet < Nat.card F.edgeSet := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      refine Set.ncard_lt_ncard ?_ F.edgeSet.toFinite
      rw [edgeSet_deleteEdges]
      exact sdiff_lt (Set.singleton_subset_iff.mpr hxy) (Set.singleton_ne_empty _)
    have hF'card (D : F'.ConnectedComponent) : 3 ≤ Nat.card D := by
      induction D using ConnectedComponent.ind with | _ z =>
      let Cz : F.ConnectedComponent := F.connectedComponentMk z
      by_cases hCz : Cz = C
      · let z' : C := ⟨z, C.mem_supp_iff z |>.mpr hCz⟩
        let hom_side : (T.deleteEdges {s(x, y)}) →g F' := ⟨Subtype.val, fun hab ↦ by
          obtain ⟨habT, hne⟩ := deleteEdges_adj.mp hab
          exact deleteEdges_adj.mpr ⟨habT, fun heq ↦ hne (Set.mem_singleton_iff.mpr
            (Sym2.map.injective Subtype.val_injective (Set.mem_singleton_iff.mp heq)))⟩⟩
        have side_le (a b : C) (heq_del : T.deleteEdges {s(a, b)} = T.deleteEdges {s(x, y)})
            (hz_side : z' ∈ T.edgeSide a b) :
            (T.edgeSide a b).card ≤ Nat.card (F'.connectedComponentMk z) := by
          rw [← ConnectedComponent.ncard_supp, ← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard_of_injOn Subtype.val (fun u hu ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (F'.connectedComponentMk z).supp.toFinite
          have hreach_zu : (T.deleteEdges {s(x, y)}).Reachable u z' :=
            heq_del ▸ (mem_edgeSide.mp hu).symm.trans (mem_edgeSide.mp hz_side)
          exact (F'.connectedComponentMk z).mem_supp_iff u.1 |>.mpr
            (ConnectedComponent.eq.mpr (hreach_zu.map hom_side))
        rcases (hT.connected x z').mem_edgeSide_or_mem_edgeSide (v := y) with hzx | hzy
        · exact le_trans (by omega) (side_le x y rfl hzx)
        · exact le_trans (by omega) (side_le y x (by rw [Sym2.eq_swap]) hzy)
      · have hsupp_sub : Cz.supp ⊆ (F'.connectedComponentMk z).supp := fun w hw ↦ by
          obtain ⟨p⟩ := ConnectedComponent.eq.mp hw.symm
          have hnotMem : s(x.1, y.1) ∉ p.edges := fun he ↦ hCz ((ConnectedComponent.eq.mpr
            (p.reachable_of_mem_support p.start_mem_support
              (p.fst_mem_support_of_mem_edges he))).trans (C.mem_supp_iff x.1 |>.mp x.2))
          have hzw' : F'.Reachable z w := ⟨p.toDeleteEdge s(x.1, y.1) hnotMem⟩
          exact (F'.connectedComponentMk z).mem_supp_iff w |>.mpr
            (ConnectedComponent.eq.mpr hzw'.symm)
        rw [← ConnectedComponent.ncard_supp]
        exact le_trans (by simpa using hFcard Cz)
          (Set.ncard_le_ncard hsupp_sub (F'.connectedComponentMk z).supp.toFinite)
    exact hFmin F' ⟨hF'G, hF'acyc, hF'card⟩ hF'lt
  by_cases hbranch : ∃ r : C, 3 ≤ T.degree r
  · obtain ⟨r, hr⟩ := hbranch
    refine isOneStar_of_tree_of_three_le_degree hT hr fun u hru ↦ (hmin hru).resolve_left ?_
    have hsub : insert r ((T.neighborFinset r).erase u) ⊆ T.edgeSide r u := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with hzr | hz'
      · exact hzr ▸ self_mem_edgeSide T r u
      · obtain ⟨hzu, hrz⟩ := Finset.mem_erase.mp hz'
        refine mem_edgeSide.mpr (deleteEdges_adj.mpr ⟨(T.mem_neighborFinset r z).mp hrz,
          fun heq ↦ ?_⟩).reachable
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, rfl⟩ | ⟨hru_eq, _⟩
        exacts [hzu rfl, T.loopless.irrefl r (hru_eq ▸ hru)]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_erase_of_mem ((T.mem_neighborFinset r u).mpr hru),
      T.card_neighborFinset_eq_degree] at hle
    omega
  · push Not at hbranch
    exact isOneStar_of_tree_of_degree_le_two hT hC3 (fun x ↦ Nat.le_of_lt_succ (hbranch x)) hmin

end Papers.arxiv_2303_02757
