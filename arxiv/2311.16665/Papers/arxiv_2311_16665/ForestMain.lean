module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.ForestRecognition
public import Papers.arxiv_2311_16665.TreeRecognition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adversary Recognition for Forests (`arXiv:2311.16665`, Theorem `\label{main forest}`)

This module completes the formalization of Section 4 of Gabriëlle Zwaneveld, *"Recognizing Trees
From Incomplete Decks"*, `arXiv:2311.16665` (*Journal of Graph Theory*, 2025), under standard Lean
axioms: for all `n ≥ 5000`, whether an `n`-vertex graph is a forest (`IsAcyclic`) is recognizable
from any `⌊n / 2⌋ + 2` of its cards.

It also exposes the conditional Remark reduction (`\label{main forest}` Remark, `main.tex:463-464`)
showing that any tree-vs-non-tree card-overlap bound immediately yields the corresponding forest
recognition bound.

## Main declarations

* `Papers.arxiv_2311_16665.not_hasCommonCards_isAcyclic_not_isAcyclic_of_tree_bound`: reduction
  from forest recognition at threshold `k ≥ ⌊n / 2⌋ + 2` to the tree-vs-non-tree bound on the
  largest component (`Cases 1–4`, including `2a`, `2b`, `3a`, `3b`).
* `Papers.arxiv_2311_16665.isAcyclic_isRecognizableFromCards_of_tree_bound`:
  `IsRecognizableFromCards` formulation of the Remark reduction (`main.tex:463-464`).
* `Papers.arxiv_2311_16665.not_hasCommonCards_isAcyclic_not_isAcyclic_half`: for `n ≥ 5000` and
  `k ≥ n / 2 + 2`, an `n`-vertex forest and an `n`-vertex non-forest cannot share `k` common cards.
* `Papers.arxiv_2311_16665.isAcyclic_isRecognizableFromCards`: Theorem `\label{main forest}`: for
  all `n ≥ 5000`, `SimpleGraph.IsAcyclic` is recognizable from any `⌊n / 2⌋ + 2` cards.

## Source correspondence (`main.tex`)

* Lines 139–141 & 422–459:
  `not_hasCommonCards_isAcyclic_not_isAcyclic_of_tree_bound`,
  `not_hasCommonCards_isAcyclic_not_isAcyclic_half`, `isAcyclic_isRecognizableFromCards`.
* Lines 463–464 (Remark): `isAcyclic_isRecognizableFromCards_of_tree_bound`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Component-Deletion Structural Helpers -/

private lemma maxCompSize_deleteVertex_le_sub_two_of_isAcyclic_deg_two {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) (c₀ : F.ConnectedComponent)
    (hn3 : Fintype.card V + 3 ≤ 2 * c₀.supp.ncard) {v₀ : V} (hv₀ : v₀ ∈ c₀.supp)
    (hdeg : F.degree v₀ = 2) :
    maxCompSize (F.deleteVertex v₀) ≤ c₀.supp.ncard - 2 := by
  classical
  have hle_n : c₀.supp.ncard ≤ Fintype.card V := by
    have hle := Finset.card_le_univ c₀.supp.toFinset
    rwa [← Set.ncard_coe_finset c₀.supp.toFinset, Set.coe_toFinset] at hle
  have h2M : Fintype.card V < 2 * c₀.supp.ncard := by omega
  have hne_del : Nonempty {x : V // x ≠ v₀} := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_subtype_compl]; simp; omega)
  obtain ⟨d, hd⟩ := exists_comp_ncard_eq_maxCompSize (F.deleteVertex v₀)
  rw [← hd]
  let cd := d.map (deleteVertexHom F v₀)
  by_cases hcd : cd = c₀
  · rw [← F.card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg
    obtain ⟨a, b, hab, hnb⟩ := hdeg
    have hadj_a : F.Adj v₀ a :=
      (F.mem_neighborFinset v₀ a).mp (hnb ▸ Finset.mem_insert_self a {b})
    have hadj_b : F.Adj v₀ b :=
      (F.mem_neighborFinset v₀ b).mp (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have ha : a ≠ v₀ := (F.ne_of_adj hadj_a).symm
    have hb : b ≠ v₀ := (F.ne_of_adj hadj_b).symm
    have ha_supp : a ∈ c₀.supp := c₀.mem_supp_of_adj_mem_supp hv₀ hadj_a
    have hb_supp : b ∈ c₀.supp := c₀.mem_supp_of_adj_mem_supp hv₀ hadj_b
    have hnot_both : ¬ (⟨a, ha⟩ ∈ d.supp ∧ ⟨b, hb⟩ ∈ d.supp) := by
      rintro ⟨ha_d, hb_d⟩
      obtain ⟨q⟩ := d.reachable_of_mem_supp ha_d hb_d
      let q' : F.Walk a b := q.bypass.map (deleteVertexHom F v₀)
      have hq' : q'.IsPath := (Walk.bypass_isPath q).map Subtype.val_injective
      let P₂ : F.Walk a b := Walk.cons hadj_a.symm hadj_b.toWalk
      have hP₂ : P₂.IsPath := hadj_b.isPath_toWalk.cons (by
        simp [Adj.toWalk, hab, (F.ne_of_adj hadj_a).symm])
      have heq := (isAcyclic_iff_subsingleton_path.mp hF a b).elim ⟨q', hq'⟩ ⟨P₂, hP₂⟩
      have hv₀_P₂ : v₀ ∈ P₂.support := by simp [P₂, Adj.toWalk]
      have hv₀_q' : v₀ ∈ q'.support := (congrArg Walk.support (Subtype.mk.inj heq)) ▸ hv₀_P₂
      have hsup : q'.support = q.bypass.support.map (deleteVertexHom F v₀) :=
        Walk.support_map _ _
      rw [hsup, List.mem_map] at hv₀_q'
      obtain ⟨z, _, hz⟩ := hv₀_q'
      exact z.2 hz
    obtain ⟨x, hx_supp, hx_ne, hx_not⟩ :
        ∃ x ∈ c₀.supp, ∃ hx : x ≠ v₀, ⟨x, hx⟩ ∉ d.supp := by
      by_cases had : ⟨a, ha⟩ ∈ d.supp
      · exact ⟨b, hb_supp, hb, fun hbd ↦ hnot_both ⟨had, hbd⟩⟩
      · exact ⟨a, ha_supp, ha, had⟩
    have hsub : Subtype.val '' d.supp ⊆ (c₀.supp \ {v₀}) \ {x} := by
      rintro z ⟨y, hy, rfl⟩
      refine ⟨⟨?_, y.2⟩, fun hzx ↦ ?_⟩
      · rw [ConnectedComponent.mem_supp_iff] at hy ⊢
        exact (congrArg (ConnectedComponent.map (deleteVertexHom F v₀)) hy).trans hcd
      · have hyx : y = ⟨x, hx_ne⟩ := Subtype.ext (Set.mem_singleton_iff.mp hzx)
        exact hx_not (hyx ▸ hy)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_sdiff_singleton.mpr ⟨hx_supp, hx_ne⟩),
      Set.ncard_sdiff_singleton_of_mem hv₀] at hle
  · have hle_d : d.supp.ncard ≤ cd.supp.ncard := by
      have hs := Set.ncard_le_ncard (fun _ ⟨x, hx, he⟩ ↦ by
        subst he; rw [ConnectedComponent.mem_supp_iff] at hx ⊢
        exact congrArg (ConnectedComponent.map (deleteVertexHom F v₀)) hx :
        Subtype.val '' d.supp ⊆ cd.supp) (Set.toFinite _)
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at hs
    have hother := (maxCompSize_eq_of_two_mul_gt c₀ h2M).2 cd hcd
    omega

private lemma card_deleteVertex_component_card_eq_le_of_two_mul_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {h₀ : ℕ} (hh₀_lt : h₀ < Fintype.card V) (hh₀_ge : Fintype.card V ≤ 2 * h₀) :
    {v : V | ∃ d : (G.deleteVertex v).ConnectedComponent, d.supp.ncard = h₀}.ncard *
      (Fintype.card V - h₀) ≤ Fintype.card V := by
  classical
  let S : Finset V := Finset.univ.filter fun v : V ↦
    ∃ d : (G.deleteVertex v).ConnectedComponent, d.supp.ncard = h₀
  have hS_nc : S.card =
      {v : V | ∃ d : (G.deleteVertex v).ConnectedComponent, d.supp.ncard = h₀}.ncard := by
    rw [← Set.ncard_coe_finset S]; congr 1; ext x; simp [S]
  rw [← hS_nc]
  by_cases hS : S.Nonempty
  · have hh₀_pos : 1 ≤ h₀ := by
      obtain ⟨v₀⟩ := hG.nonempty
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    let compOf (v : V) (hv : v ∈ S) : (G.deleteVertex v).ConnectedComponent :=
      (Finset.mem_filter.mp hv).2.choose
    have hcomp_card (v : V) (hv : v ∈ S) : (compOf v hv).supp.ncard = h₀ :=
      (Finset.mem_filter.mp hv).2.choose_spec
    let Hset (v : V) (hv : v ∈ S) : Finset V :=
      (compOf v hv).supp.toFinset.image Subtype.val
    let Rset (v : V) (hv : v ∈ S) : Finset V := Finset.univ \ Hset v hv
    have hmem_H (v : V) (hv : v ∈ S) (x : V) :
        x ∈ Hset v hv ↔ ∃ hx : x ≠ v, ⟨x, hx⟩ ∈ (compOf v hv).supp := by
      simp [Hset]
    have hv_not_H (v : V) (hv : v ∈ S) : v ∉ Hset v hv := fun h ↦ ((hmem_H v hv v).mp h).1 rfl
    have hH_card (v : V) (hv : v ∈ S) : (Hset v hv).card = h₀ := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card',
        hcomp_card v hv]
    have hR_card (v : V) (hv : v ∈ S) : (Rset v hv).card = Fintype.card V - h₀ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH_card v hv]
    have hadj_H_closed (v : V) (hv : v ∈ S) {a b : V} (ha : a ∈ Hset v hv)
        (hb : b ≠ v) (hab : G.Adj a b) : b ∈ Hset v hv := by
      obtain ⟨ha_ne, ha_s⟩ := (hmem_H v hv a).mp ha
      exact (hmem_H v hv b).mpr ⟨hb, (compOf v hv).mem_supp_of_adj_mem_supp ha_s
        (show (G.deleteVertex v).Adj ⟨a, ha_ne⟩ ⟨b, hb⟩ from hab)⟩
    have hex_adj_v (v : V) (hv : v ∈ S) : ∃ w ∈ Hset v hv, G.Adj w v := by
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [hH_card v hv]; omega : 0 < (Hset v hv).card)
      obtain ⟨p⟩ := hG.preconnected z₀ v
      suffices h : ∀ {x y : V} (q : G.Walk x y),
          y = v → x ∈ Hset v hv → ∃ w ∈ Hset v hv, G.Adj w v from h p rfl hz₀
      intro x y q
      induction q with
      | @nil x' => intro hy hx; exact (hv_not_H v hv (hy ▸ hx)).elim
      | @cons x' y' z' hadj _ ih =>
        intro hy hx
        by_cases hmem : y' ∈ Hset v hv
        · exact ih hy hmem
        · have hyv : y' = v := by
            by_contra hy_ne
            exact hmem (hadj_H_closed v hv hx hy_ne hadj)
          exact ⟨x', hx, hyv ▸ hadj⟩
    have hwalk_R (v : V) (hv : v ∈ S) {u : V} (hu : u ∈ Hset v hv) :
        ∀ {x y : V} (q : G.Walk x y) (hy : y = v) (hx : x ∉ Hset v hv)
          (hxu : x ≠ u) (hyu : y ≠ u), (G.deleteVertex u).Reachable ⟨x, hxu⟩ ⟨y, hyu⟩ := by
      intro x y q
      induction q with
      | @nil x' => intro _ _ _ _; exact Reachable.refl _
      | @cons x' y' z' hadj _ ih =>
        intro hy hx hxu hvu
        by_cases hxv : x' = v
        · have hxz : (⟨x', hxu⟩ : {w // w ≠ u}) = ⟨z', hvu⟩ := Subtype.ext (hxv.trans hy.symm)
          exact hxz ▸ Reachable.refl _
        · have hy_not : y' ∉ Hset v hv := fun hmem ↦
            hx (hadj_H_closed v hv hmem hxv hadj.symm)
          have hyu : y' ≠ u := fun h ↦ hy_not (h ▸ hu)
          have hadj_del : (G.deleteVertex u).Adj ⟨x', hxu⟩ ⟨y', hyu⟩ := hadj
          exact hadj_del.reachable.trans (ih hy hy_not hyu hvu)
    have hwalk_H (v : V) (hv : v ∈ S) {v₂ : V} (hv₂ : v₂ ∉ Hset v hv) :
        ∀ {a b : {z : V // z ≠ v}} (q : (G.deleteVertex v).Walk a b), a ∈ (compOf v hv).supp →
          ∃ (ha : a.1 ≠ v₂) (hb : b.1 ≠ v₂), (G.deleteVertex v₂).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b q
      induction q with
      | @nil a' =>
        intro ha
        have ha' : a'.1 ≠ v₂ := fun h ↦ hv₂ (h ▸ (hmem_H v hv a'.1).mpr ⟨a'.2, ha⟩)
        exact ⟨ha', ha', Reachable.refl _⟩
      | @cons x y _ hadj _ ih =>
        intro ha
        have hy : y ∈ (compOf v hv).supp := (compOf v hv).mem_supp_of_adj_mem_supp ha hadj
        obtain ⟨hy', hb', hr⟩ := ih hy
        have hx' : x.1 ≠ v₂ := fun h ↦ hv₂ (h ▸ (hmem_H v hv x.1).mpr ⟨x.2, ha⟩)
        have hadj_del : (G.deleteVertex v₂).Adj ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := hadj
        exact ⟨hx', hb', hadj_del.reachable.trans hr⟩
    have hnot_in_R : ∀ {v₁ v₂ : V} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S),
        v₁ ≠ v₂ → v₂ ∉ Rset v₁ hv₁ := by
      intro v₁ v₂ hv₁ hv₂ hne hv₂_R
      have hv₂_not_H : v₂ ∉ Hset v₁ hv₁ := (Finset.mem_sdiff.mp hv₂_R).2
      obtain ⟨w₁, hw₁_H, hadj_w₁⟩ := hex_adj_v v₁ hv₁
      obtain ⟨hw₁_ne, hw₁_s⟩ := (hmem_H v₁ hv₁ w₁).mp hw₁_H
      have hw₁_ne₂ : w₁ ≠ v₂ := fun h ↦ hv₂_not_H (h ▸ hw₁_H)
      let c_v1 := (G.deleteVertex v₂).connectedComponentMk ⟨v₁, hne⟩
      have hadj_del : (G.deleteVertex v₂).Adj ⟨w₁, hw₁_ne₂⟩ ⟨v₁, hne⟩ := hadj_w₁
      have hsub_ins : insert v₁ (Hset v₁ hv₁) ⊆ c_v1.supp.toFinset.map ⟨Subtype.val,
          Subtype.val_injective⟩ := by
        intro z hz
        rw [Finset.mem_map, Function.Embedding.coeFn_mk]
        rcases Finset.mem_insert.mp hz with hzv | hz_H
        · rw [hzv]
          exact ⟨⟨v₁, hne⟩,
            Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr rfl), rfl⟩
        · obtain ⟨hz_ne, hz_s⟩ := (hmem_H v₁ hv₁ z).mp hz_H
          obtain ⟨q⟩ := (compOf v₁ hv₁).reachable_of_mem_supp hz_s hw₁_s
          obtain ⟨hz_ne₂, hw₁_ne₂', hr⟩ := hwalk_H v₁ hv₁ hv₂_not_H q hz_s
          exact ⟨⟨z, hz_ne₂⟩, Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr
            (ConnectedComponent.eq.mpr (hr.trans hadj_del.reachable))), rfl⟩
      have hc_v1_ge : h₀ + 1 ≤ c_v1.supp.ncard := by
        have hle := Finset.card_le_card hsub_ins
        rw [Finset.card_insert_of_notMem (hv_not_H v₁ hv₁), hH_card v₁ hv₁,
          Finset.card_map, ← Set.ncard_eq_toFinset_card'] at hle
        exact hle
      have hne_comp : compOf v₂ hv₂ ≠ c_v1 := fun h ↦ by
        have h1 := hcomp_card v₂ hv₂; rw [h] at h1; omega
      have hsub_R : Hset v₂ hv₂ ⊆ (Rset v₁ hv₁).erase v₂ := by
        intro z hz
        obtain ⟨hz_ne₂, hz_s⟩ := (hmem_H v₂ hv₂ z).mp hz
        refine Finset.mem_erase.mpr ⟨hz_ne₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzH ↦ ?_⟩⟩
        have hz_cv1 : ⟨z, hz_ne₂⟩ ∈ c_v1.supp := by
          have hz_ins : z ∈ insert v₁ (Hset v₁ hv₁) := Finset.mem_insert_of_mem hzH
          obtain ⟨y, hy, hyz⟩ := Finset.mem_map.mp (hsub_ins hz_ins)
          dsimp only [Function.Embedding.coeFn_mk] at hyz
          rw [Set.mem_toFinset] at hy
          exact (Subtype.ext hyz : y = ⟨z, hz_ne₂⟩) ▸ hy
        rw [ConnectedComponent.mem_supp_iff] at hz_s hz_cv1
        exact hne_comp (hz_s.symm.trans hz_cv1)
      have hle := Finset.card_le_card hsub_R
      rw [hH_card v₂ hv₂, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, hv₂_not_H⟩), hR_card v₁ hv₁] at hle
      omega
    have hdisj : (S : Set V).PairwiseDisjoint fun v ↦
        if hv : v ∈ S then Rset v hv else ∅ := by
      intro v₁ hv₁ v₂ hv₂ hne
      have hv₁' : v₁ ∈ S := hv₁
      have hv₂' : v₂ ∈ S := hv₂
      simp only [Function.onFun, hv₁', hv₂', ↓reduceDIte, Finset.disjoint_left]
      intro x hx₁ hx₂
      have hv₂_H₁ : v₂ ∈ Hset v₁ hv₁ := by
        by_contra h
        exact hnot_in_R hv₁ hv₂ hne (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      have hv₁_H₂ : v₁ ∈ Hset v₂ hv₂ := by
        by_contra h
        exact hnot_in_R hv₂ hv₁ hne.symm (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      have hx_not_H₁ : x ∉ Hset v₁ hv₁ := (Finset.mem_sdiff.mp hx₁).2
      have hx_ne₂ : x ≠ v₂ := fun h ↦ hx_not_H₁ (h ▸ hv₂_H₁)
      obtain ⟨p⟩ := hG.preconnected x v₁
      have hr := hwalk_R v₁ hv₁ hv₂_H₁ p rfl hx_not_H₁ hx_ne₂ hne
      obtain ⟨hv₁_ne₂, hv₁_s₂⟩ := (hmem_H v₂ hv₂ v₁).mp hv₁_H₂
      have hx_s₂ : ⟨x, hx_ne₂⟩ ∈ (compOf v₂ hv₂).supp := by
        rw [ConnectedComponent.mem_supp_iff] at hv₁_s₂ ⊢
        exact (ConnectedComponent.eq.mpr hr).trans hv₁_s₂
      exact (Finset.mem_sdiff.mp hx₂).2 ((hmem_H v₂ hv₂ x).mpr ⟨hx_ne₂, hx_s₂⟩)
    let f : V → Finset V := fun v ↦ if hv : v ∈ S then Rset v hv else ∅
    have hbi : (S.biUnion f).card = ∑ v ∈ S, (f v).card := Finset.card_biUnion hdisj
    have hsum : ∑ v ∈ S, (f v).card = S.card * (Fintype.card V - h₀) := by
      calc ∑ v ∈ S, (f v).card = ∑ _ ∈ S, (Fintype.card V - h₀) :=
            Finset.sum_congr rfl fun v hv ↦ by simp [f, hv, hR_card v hv]
        _ = S.card * (Fintype.card V - h₀) := by simp
    have hle := Finset.card_le_univ (S.biUnion f)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-! ### 2. Main Forest Recognition Theorem (`\label{main forest}` and Remark) -/

/-- **Reduction of Theorem `\label{main forest}`** (`main.tex:422-464`): assuming no tree and
non-tree on `c₀` vertices share `k' ≥ max (c₀ / 2 + 2) k` common cards, no `n`-vertex forest and
`n`-vertex non-forest share `k ≥ ⌊n / 2⌋ + 2` common cards. -/
theorem not_hasCommonCards_isAcyclic_not_isAcyclic_of_tree_bound.{u, v}
    {V : Type u} {W : Type v} [Fintype V] [Fintype W] {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    {F : SimpleGraph V} {G : SimpleGraph W}
    (hF : F.IsAcyclic) (hG : ¬ G.IsAcyclic) (hk : n / 2 + 2 ≤ k)
    (htree : ∀ {V' : Type u} {W' : Type v} [Fintype V'] [Fintype W']
      {T' : SimpleGraph V'} {G' : SimpleGraph W'} {c₀ k' : ℕ},
      Fintype.card V' = c₀ → Fintype.card W' = c₀ → T'.IsTree → ¬ G'.IsTree →
      c₀ / 2 + 2 ≤ k' → k ≤ k' → ¬ T'.HasCommonCards G' k')
    (hcomm : F.HasCommonCards G k) : False := by
  classical
  have h3n : 3 ≤ n := hW ▸ three_le_card_of_not_isAcyclic hG
  by_cases hn4 : n ≤ 4
  · exact not_hasCommonCards_of_isAcyclic_not_isAcyclic hV hW hF hG (by omega) hcomm
  have hn5 : 5 ≤ n := by omega
  obtain ⟨h1, ⟨v₀, w₀, hw₀_deg, hw₀_cyc, ⟨e₀⟩⟩, hKF_le⟩ :=
    exists_commonCard_deg_two_and_comp_le hV hW hF hG (by omega) hcomm
  have hG_cyc := hG; rw [isAcyclic_iff_forall_not_isCycle] at hG_cyc; push Not at hG_cyc
  obtain ⟨u₀, c, hc⟩ := hG_cyc
  have hw₀_supp_c : w₀ ∈ c.support := hw₀_cyc u₀ c hc
  set C : Finset W := c.support.toFinset
  set L : ℕ := c.length
  have hC_card : C.card = L := support_toFinset_card_of_isCycle hc
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  have hUcard : U.card = k := by
    have := Fintype.card_congr φ
    simp only [Fintype.card_coe] at this; omega
  have hU_sub_C : U ⊆ C := fun w hwU ↦ List.mem_toFinset.mpr
    (mem_cycle_support_of_isAcyclic_deleteVertex hc (by
      have hvw : (φ (φ.symm ⟨w, hwU⟩)).1 = w :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨w, hwU⟩)
      obtain ⟨e_w⟩ := hiso (φ.symm ⟨w, hwU⟩)
      rw [hvw] at e_w
      exact e_w.isAcyclic_iff.mp
        (hF.comap (deleteVertexHom F (φ.symm ⟨w, hwU⟩).1) Subtype.val_injective)))
  have hk_le_L : k ≤ L := hUcard ▸ hC_card ▸ Finset.card_le_card hU_sub_C
  let cG_max : G.ConnectedComponent := G.connectedComponentMk u₀
  set M_G : ℕ := cG_max.supp.ncard
  have hC_sub_cG : ∀ w ∈ C, w ∈ cG_max.supp := fun w hw ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (c.takeUntil w (List.mem_toFinset.mp hw)).reachable.symm
  have hw₀_cG : w₀ ∈ cG_max.supp := hC_sub_cG w₀ (List.mem_toFinset.mpr hw₀_supp_c)
  have hL_le_MG : L ≤ M_G := by
    have hle := Set.ncard_le_ncard (s := (C : Set W)) (t := cG_max.supp)
      (fun w hw ↦ hC_sub_cG w (Finset.mem_coe.mp hw)) (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hC_card] at hle
  have hMG_le_n : M_G ≤ n := by
    have hle := Finset.card_le_univ cG_max.supp.toFinset
    rw [← Set.ncard_coe_finset cG_max.supp.toFinset, Set.coe_toFinset, hW] at hle
    exact hle
  have h2MG : n + 3 ≤ 2 * M_G := by omega
  have hcomp_v₀ := exists_comp_ncard_eq_and_forall_le_of_mem_cycle_degree_two hc hw₀_supp_c
    hw₀_deg (hW.symm ▸ (by omega : n < 2 * (M_G - 1))) e₀.symm
  obtain ⟨⟨A₀, hA₀⟩, hA_all⟩ := hcomp_v₀
  have hmax_del_v₀ : maxCompSize (F.deleteVertex v₀) = M_G - 1 := by
    have hne : Nonempty {x : V // x ≠ v₀} := Fintype.card_pos_iff.mp (by
      rw [Fintype.card_subtype_compl]; simp; omega)
    obtain ⟨d, hd⟩ := exists_comp_ncard_eq_maxCompSize (F.deleteVertex v₀)
    exact le_antisymm (hd ▸ hA_all d) (hA₀ ▸ ncard_le_maxCompSize A₀)
  let cF_max : F.ConnectedComponent := A₀.map (deleteVertexHom F v₀)
  set M_F : ℕ := cF_max.supp.ncard
  have hMF_ge : M_G - 1 ≤ M_F := by
    have hsub : Subtype.val '' A₀.supp ⊆ cF_max.supp := fun _ ⟨x, hx, he⟩ ↦ by
      subst he; rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact congrArg (ConnectedComponent.map (deleteVertexHom F v₀)) hx
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hA₀] at hle
  have hMF_le_n : M_F ≤ n := by
    have hle := Finset.card_le_univ cF_max.supp.toFinset
    rw [← Set.ncard_coe_finset cF_max.supp.toFinset, Set.coe_toFinset, hV] at hle
    exact hle
  have h2MF : n + 1 ≤ 2 * M_F := by omega
  have hmaxF_eq := maxCompSize_eq_of_two_mul_gt cF_max (hV.symm ▸ (by omega : n < 2 * M_F))
  have hmaxG_eq := maxCompSize_eq_of_two_mul_gt cG_max (hW.symm ▸ (by omega : n < 2 * M_G))
  have hF_edges : F.edgeFinset.card + Nat.card F.ConnectedComponent = n := by
    have h := hF.ncard_edgeSet_add_card_connectedComponent
    rwa [← F.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V), hV] at h
  have hG_edges : G.edgeFinset.card + Nat.card G.ConnectedComponent = n + 1 :=
    hW ▸ card_edgeFinset_add_card_connectedComponent_of_single_cycle h1 hc
  have hdeg_bal : ∀ {v : V} {w : W}, Nonempty (F.deleteVertex v ≃g G.deleteVertex w) →
      F.degree v + 1 + Nat.card F.ConnectedComponent =
        G.degree w + Nat.card G.ConnectedComponent := fun {v} {w} hiso_vw ↦ by
    have hbal := degree_add_card_edgeFinset_eq_of_deleteVertex hiso_vw
    omega
  let U₂ := U.filter fun w ↦ G.degree w = 2
  let U₃ := U.filter fun w ↦ 3 ≤ G.degree w
  have hU_part : U = U₂ ∪ U₃ := Finset.ext fun w ↦ by
    simp only [U₂, U₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hwU ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h2 := two_le_degree_of_mem_cycle_support hc (List.mem_toFinset.mp (hU_sub_C hwU))
    exact if hd : G.degree w = 2 then Or.inl ⟨hwU, hd⟩ else Or.inr ⟨hwU, by omega⟩
  have hU_disj : Disjoint U₂ U₃ := Finset.disjoint_left.mpr fun _ h₂ h₃ ↦ by
    simp only [U₂, U₃, Finset.mem_filter] at h₂ h₃; omega
  have hU_sum : U₂.card + U₃.card = k := by
    rw [← Finset.card_union_of_disjoint hU_disj, ← hU_part, hUcard]
  let B₃ := U₃.biUnion (cycleBranch G C)
  have hB₃_card : U₃.card ≤ B₃.card :=
    calc U₃.card = ∑ _ ∈ U₃, 1 := by simp
      _ ≤ ∑ w ∈ U₃, (cycleBranch G C w).card := Finset.sum_le_sum fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          exact Finset.card_pos.mpr
            (cycleBranch_nonempty_of_three_le_degree h1 hc (hU_sub_C hw.1) hw.2)
      _ = B₃.card := (Finset.card_biUnion fun _ hw₁ _ hw₂ hne ↦ disjoint_cycleBranch h1 hc
          (hU_sub_C (Finset.mem_filter.mp hw₁).1)
          (hU_sub_C (Finset.mem_filter.mp hw₂).1) hne).symm
  have hCB₃_disj : Disjoint C B₃ := Finset.disjoint_left.mpr fun _ hxC hxB ↦ by
    obtain ⟨_, _, hxw⟩ := Finset.mem_biUnion.mp hxB
    exact (mem_cycleBranch_iff.mp hxw).1 hxC
  have hB₃_cG : ∀ x ∈ B₃, x ∈ cG_max.supp := fun x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, p, _, _⟩ := mem_cycleBranch_iff.mp hxw
    have hw_cG := hC_sub_cG w (hU_sub_C (Finset.mem_filter.mp hw).1)
    rw [ConnectedComponent.mem_supp_iff] at hw_cG ⊢
    exact (ConnectedComponent.eq.mpr ⟨p.reverse⟩).trans hw_cG
  have hk_U₃_le_MG : k + U₃.card ≤ M_G := by
    have hle := Set.ncard_le_ncard (s := ((C ∪ B₃ : Finset W) : Set W)) (t := cG_max.supp)
      (fun x hx ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hx)).elim
        (hC_sub_cG x) (hB₃_cG x)) (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hCB₃_disj, hC_card] at hle
    omega
  let preU₂ : Finset V := U₂.attach.image fun w ↦
    (φ.symm ⟨w.1, (Finset.mem_filter.mp w.2).1⟩).1
  have hpreU₂_card : preU₂.card = U₂.card := by
    rw [Finset.card_image_of_injOn (fun a _ b _ hab ↦ Subtype.ext (Subtype.mk.inj
      (φ.symm.injective (Subtype.ext hab)))), Finset.card_attach]
  have hpreU₂_out : ∀ (hm : M_F = M_G - 1), ∀ v ∈ preU₂, v ∉ cF_max.supp := by
    intro hm v hv
    obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
    have hwU := (Finset.mem_filter.mp hw₂).1
    have hvw_eq : (φ (φ.symm ⟨w, hwU⟩)).1 = w :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨w, hwU⟩)
    obtain ⟨e_del⟩ := hiso (φ.symm ⟨w, hwU⟩)
    rw [hvw_eq] at e_del
    have hcard_w := exists_comp_ncard_eq_and_forall_le_of_mem_cycle_degree_two hc
      (List.mem_toFinset.mp (hU_sub_C hwU)) (Finset.mem_filter.mp hw₂).2
      (hW.symm ▸ (by omega : n < 2 * (M_G - 1))) e_del.symm
    have hmax_v : maxCompSize (F.deleteVertex (φ.symm ⟨w, hwU⟩).1) = M_F := by
      have hne_del : Nonempty {x : V // x ≠ (φ.symm ⟨w, hwU⟩).1} := Fintype.card_pos_iff.mp (by
        rw [Fintype.card_subtype_compl]; simp; omega)
      obtain ⟨d, hd⟩ := exists_comp_ncard_eq_maxCompSize (F.deleteVertex (φ.symm ⟨w, hwU⟩).1)
      obtain ⟨A, hA⟩ := hcard_w.1
      have h1_le : maxCompSize (F.deleteVertex (φ.symm ⟨w, hwU⟩).1) = M_G - 1 :=
        le_antisymm (hd ▸ hcard_w.2 d) (hA ▸ ncard_le_maxCompSize A)
      exact h1_le.trans hm.symm
    have hlt := (maxCompSize_deleteVertex_lt_iff (hV.symm ▸ (by omega : 2 ≤ n)) cF_max
      (hV.symm ▸ (by omega : n < 2 * M_F)) (φ.symm ⟨w, hwU⟩).1).2.2
    intro hmem
    have hlt_v : maxCompSize (F.deleteVertex (φ.symm ⟨w, hwU⟩).1) < M_F := hlt.mp hmem
    omega
  by_cases hKF1 : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent + 1
  · -- Case 1: κ_F = κ_G + 1
    let Z₀_G := Finset.univ.filter fun x : W ↦ G.degree x ≤ 0
    have hnbhd_0 : ((G.neighborFinset w₀).filter fun z ↦ G.degree z = 0 + 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z hz
      rw [neighborFinset_eq_of_mem_cycle_degree_two hc hw₀_supp_c hw₀_deg] at hz
      have hz_supp : z ∈ c.support := (Finset.mem_insert.mp hz).elim
        (fun h ↦ h ▸ (c.mem_support_rotate_iff w₀ hw₀_supp_c).mp
          ((c.rotate w₀ hw₀_supp_c).getVert_mem_support 1))
        fun h ↦ Finset.mem_singleton.mp h ▸ (c.mem_support_rotate_iff w₀ hw₀_supp_c).mp
          ((c.rotate w₀ hw₀_supp_c).getVert_mem_support
            ((c.rotate w₀ hw₀_supp_c).length - 1))
      have h2 := two_le_degree_of_mem_cycle_support hc hz_supp; omega
    have hU₂_Z₀ : U₂.card ≤ Z₀_G.card + 1 := by
      have hsub : preU₂ ⊆ Finset.univ.filter fun v : V ↦ F.degree v ≤ 0 := fun v hv ↦ by
        obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
        dsimp only
        have hbal := hdeg_bal (hiso (φ.symm ⟨w, (Finset.mem_filter.mp hw₂).1⟩))
        have hvw_eq : (φ (φ.symm ⟨w, (Finset.mem_filter.mp hw₂).1⟩)).1 = w :=
          congrArg Subtype.val (φ.apply_symm_apply ⟨w, _⟩)
        have hdw : G.degree w = 2 := (Finset.mem_filter.mp hw₂).2
        rw [hvw_eq] at hbal
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h1 := (hpreU₂_card ▸ Finset.card_le_card hsub).trans
        (card_degLe_le_of_deleteVertex_iso e₀.symm 0)
      rw [hnbhd_0, add_zero] at h1; exact h1
    have hd_CZ : Disjoint C Z₀_G := Finset.disjoint_left.mpr fun x hxC hxZ ↦ by
      have h2 := two_le_degree_of_mem_cycle_support hc (List.mem_toFinset.mp hxC)
      have h0 := (Finset.mem_filter.mp hxZ).2; omega
    have hd_BZ : Disjoint B₃ Z₀_G := Finset.disjoint_left.mpr fun x hxB hxZ ↦ by
      obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hxB
      have h1_d := pos_degree_of_mem_cycleBranch (hU_sub_C (Finset.mem_filter.mp hw).1) hxw
      have h0 := (Finset.mem_filter.mp hxZ).2; omega
    have htot := Finset.card_le_univ ((C ∪ B₃) ∪ Z₀_G)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_CZ, hd_BZ⟩),
      Finset.card_union_of_disjoint hCB₃_disj, hC_card, hW] at htot
    omega
  · by_cases hKF0 : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent
    · -- Case 2: κ_F = κ_G
      have hdeg_v₀ : F.degree v₀ = 1 := by
        have hbal := hdeg_bal ⟨e₀⟩
        omega
      by_cases hMF_eq : M_F = M_G - 1
      · -- Case 2a: κ_F = κ_G and M_F = M_G - 1
        have hd_disj : Disjoint cF_max.supp.toFinset preU₂ :=
          Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
            hpreU₂_out hMF_eq v hv₂ (Set.mem_toFinset.mp hv₁)
        have htot := Finset.card_le_univ (cF_max.supp.toFinset ∪ preU₂)
        rw [Finset.card_union_of_disjoint hd_disj, ← Set.ncard_coe_finset cF_max.supp.toFinset,
          Set.coe_toFinset, hpreU₂_card, hV] at htot
        omega
      · -- Case 2b: κ_F = κ_G and M_F = M_G
        have hv₀_supp : v₀ ∈ cF_max.supp := by
          by_contra hv₀_not
          have h_out := (maxCompSize_deleteVertex_lt_iff (hV.symm ▸ (by omega : 2 ≤ n)) cF_max
            (hV.symm ▸ (by omega : n < 2 * M_F)) v₀).2.1 hv₀_not
          exact hMF_eq (h_out.symm.trans hmax_del_v₀)
        have hMF_eq_MG : M_F = M_G := by
          have : Fintype ↥cF_max := Fintype.ofFinite ↥cF_max
          have hcard_cF : Fintype.card ↥cF_max = M_F := by
            rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp]
          have htree_cF : cF_max.toSimpleGraph.IsTree :=
            ⟨cF_max.connected_toSimpleGraph,
              hF.comap (Embedding.induce cF_max.supp).toHom Subtype.val_injective⟩
          have hdeg_v₀' : cF_max.toSimpleGraph.degree ⟨v₀, hv₀_supp⟩ = 1 :=
            (degree_toSimpleGraph_eq cF_max ⟨v₀, hv₀_supp⟩).trans hdeg_v₀
          have hconn_del := connected_deleteVertex_of_deg_one htree_cF hdeg_v₀' (by omega)
          have hne_del : Nonempty {x : ↥cF_max // x ≠ ⟨v₀, hv₀_supp⟩} := hconn_del.nonempty
          obtain ⟨d₀, hd₀⟩ := hconn_del.nonempty
          have hd₀_card : Fintype.card {x : ↥cF_max // x ≠ ⟨v₀, hv₀_supp⟩} = M_F - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_cF]
          let emb : cF_max.toSimpleGraph.deleteVertex ⟨v₀, hv₀_supp⟩ →g F.deleteVertex v₀ :=
            ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun h ↦ h⟩
          have hle_sub : M_F - 1 ≤ maxCompSize (F.deleteVertex v₀) := by
            let d' := (F.deleteVertex v₀).connectedComponentMk (emb ⟨d₀, hd₀⟩)
            have hinj : Function.Injective ⇑emb := fun x y h ↦
              Subtype.ext (Subtype.ext (congrArg (fun z : {w : V // w ≠ v₀} ↦ z.1) h))
            have hsub : ⇑emb '' Set.univ ⊆ d'.supp := by
              rintro _ ⟨x, _, rfl⟩
              rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
              exact (hconn_del.preconnected x ⟨d₀, hd₀⟩).map emb
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ,
              Nat.card_eq_fintype_card, hd₀_card] at hle
            exact hle.trans (ncard_le_maxCompSize d')
          omega
        have hS_sub_cF : ∀ v ∈ S, v ∈ cF_max.supp := fun v hvS ↦ by
          obtain ⟨e_del⟩ := hiso ⟨v, hvS⟩
          have hw_cG := hC_sub_cG _ (hU_sub_C (φ ⟨v, hvS⟩).2)
          have hlt_G := (maxCompSize_deleteVertex_lt_iff (hW.symm ▸ (by omega : 2 ≤ n)) cG_max
            (hW.symm ▸ (by omega : n < 2 * M_G)) (φ ⟨v, hvS⟩).1).1 hw_cG
          have hmax_v : maxCompSize (F.deleteVertex v) < M_F := by
            rw [maxCompSize_eq_of_iso e_del, hMF_eq_MG]; exact lt_of_le_of_lt hlt_G (by omega)
          exact (maxCompSize_deleteVertex_lt_iff (hV.symm ▸ (by omega : 2 ≤ n)) cF_max
            (hV.symm ▸ (by omega : n < 2 * M_F)) v).2.2.mpr hmax_v
        have : Fintype ↥cF_max := Fintype.ofFinite ↥cF_max
        have : Fintype ↥cG_max := Fintype.ofFinite ↥cG_max
        have hother_eq : otherComps cF_max = otherComps cG_max := by
          have hspec₀ := compSpectrum_eq_of_iso e₀
          rw [compSpectrum_deleteVertex_of_mem cF_max hv₀_supp,
            compSpectrum_deleteVertex_of_mem cG_max hw₀_cG] at hspec₀
          have hT'_tree : cF_max.toSimpleGraph.IsTree :=
            ⟨cF_max.connected_toSimpleGraph,
              hF.comap (Embedding.induce cF_max.supp).toHom Subtype.val_injective⟩
          have hcard_cF : Fintype.card ↥cF_max = M_F := by
            rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp]
          have hcard_cG : Fintype.card ↥cG_max = M_G := by
            rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp]
          have hT'_del_conn :
              (cF_max.toSimpleGraph.deleteVertex ⟨v₀, hv₀_supp⟩).Connected :=
            connected_deleteVertex_of_deg_one hT'_tree
              ((degree_toSimpleGraph_eq cF_max ⟨v₀, hv₀_supp⟩).trans hdeg_v₀) (by omega)
          let c'_walk : cG_max.toSimpleGraph.Walk ⟨u₀, hC_sub_cG u₀ (List.mem_toFinset.mpr
              c.start_mem_support)⟩
              ⟨u₀, hC_sub_cG u₀ (List.mem_toFinset.mpr c.start_mem_support)⟩ :=
            c.induce cG_max.supp fun z hz ↦ hC_sub_cG z (List.mem_toFinset.mpr hz)
          have hc'_cyc : c'_walk.IsCycle := by
            have hmap : c'_walk.map (Embedding.induce cG_max.supp).toHom = c := by
              refine Walk.ext_support ?_
              rw [Walk.support_map, Walk.support_induce, List.map_attachWith]; simp
            rw [← hmap] at hc; exact hc.of_map
          have hw₀_c' : (⟨w₀, hw₀_cG⟩ : ↥cG_max) ∈ c'_walk.support := by
            change (⟨w₀, hw₀_cG⟩ : ↥cG_max) ∈
              (c.induce cG_max.supp fun z hz ↦ hC_sub_cG z (List.mem_toFinset.mpr hz)).support
            rw [Walk.support_induce]
            simp [hw₀_supp_c]
          have hG'_del_conn :
              (cG_max.toSimpleGraph.deleteVertex ⟨w₀, hw₀_cG⟩).Connected := by
            have hcard1 := card_connectedComponent_deleteVertex_eq_of_mem_cycle_degree_two
              hc'_cyc hw₀_c' ((degree_toSimpleGraph_eq cG_max ⟨w₀, hw₀_cG⟩).trans hw₀_deg)
            rw [card_connectedComponent_eq_one_iff.mpr cG_max.connected_toSimpleGraph] at hcard1
            exact card_connectedComponent_eq_one_iff.mp hcard1
          obtain ⟨dT⟩ := hT'_del_conn.nonempty
          obtain ⟨dG⟩ := hG'_del_conn.nonempty
          let cT := (cF_max.toSimpleGraph.deleteVertex ⟨v₀, hv₀_supp⟩).connectedComponentMk dT
          let cG := (cG_max.toSimpleGraph.deleteVertex ⟨w₀, hw₀_cG⟩).connectedComponentMk dG
          change otherComps cF_max +
              compSpectrum (cF_max.toSimpleGraph.deleteVertex ⟨v₀, hv₀_supp⟩) =
            otherComps cG_max +
              compSpectrum (cG_max.toSimpleGraph.deleteVertex ⟨w₀, hw₀_cG⟩) at hspec₀
          rw [compSpectrum_eq_singleton_of_connected hT'_del_conn cT,
            compSpectrum_eq_singleton_of_connected hG'_del_conn cG] at hspec₀
          have hcT_fst : (compIsoClass cT).1 = M_F - 1 := by
            rw [compIsoClass_fst, ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card,
              show Fintype.card ↥cT = Fintype.card {x : ↥cF_max // x ≠ ⟨v₀, hv₀_supp⟩} from
                Fintype.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by
                  dsimp only [cT]
                  exact ConnectedComponent.eq.mpr (hT'_del_conn.preconnected x dT)),
              Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_cF]
          have hcG_fst : (compIsoClass cG).1 = M_F - 1 := by
            rw [compIsoClass_fst, ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card,
              show Fintype.card ↥cG = Fintype.card {x : ↥cG_max // x ≠ ⟨w₀, hw₀_cG⟩} from
                Fintype.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by
                  dsimp only [cG]
                  exact ConnectedComponent.eq.mpr (hG'_del_conn.preconnected x dG)),
              Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_cG, hMF_eq_MG]
          have hfilt_F :
              Multiset.filter (fun x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m ↦ x.1 < M_F - 1)
                (otherComps cF_max) = otherComps cF_max :=
            Multiset.filter_eq_self.mpr fun x hx ↦ by
              obtain ⟨c', hc', rfl⟩ := mem_otherComps_imp hx
              rw [compIsoClass_fst]
              have := hmaxF_eq.2 c' hc'; omega
          have hfilt_G :
              Multiset.filter (fun x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m ↦ x.1 < M_F - 1)
                (otherComps cG_max) = otherComps cG_max :=
            Multiset.filter_eq_self.mpr fun x hx ↦ by
              obtain ⟨c', hc', rfl⟩ := mem_otherComps_imp hx
              rw [compIsoClass_fst]
              have := hmaxG_eq.2 c' hc'; omega
          have hfilt := congrArg
            (Multiset.filter fun x : Σ m : ℕ, SimpleGraph.UnlabeledGraph m ↦ x.1 < M_F - 1) hspec₀
          have hlt_T : ¬ (compIsoClass cT).1 < M_F - 1 := by omega
          have hlt_G : ¬ (compIsoClass cG).1 < M_F - 1 := by omega
          simp only [Multiset.filter_add, hfilt_F, hfilt_G, Multiset.filter_singleton,
            hlt_T, hlt_G, ite_false, Multiset.empty_eq_zero, add_zero] at hfilt
          exact hfilt
        have hT'_tree : cF_max.toSimpleGraph.IsTree :=
          ⟨cF_max.connected_toSimpleGraph,
            hF.comap (Embedding.induce cF_max.supp).toHom Subtype.val_injective⟩
        have hG'_not_tree : ¬ cG_max.toSimpleGraph.IsTree := fun htr ↦ by
          let c'_walk : cG_max.toSimpleGraph.Walk ⟨u₀, hC_sub_cG u₀ (List.mem_toFinset.mpr
              c.start_mem_support)⟩
              ⟨u₀, hC_sub_cG u₀ (List.mem_toFinset.mpr c.start_mem_support)⟩ :=
            c.induce cG_max.supp fun z hz ↦ hC_sub_cG z (List.mem_toFinset.mpr hz)
          have hc'_cyc : c'_walk.IsCycle := by
            have hmap : c'_walk.map (Embedding.induce cG_max.supp).toHom = c := by
              refine Walk.ext_support ?_
              rw [Walk.support_map, Walk.support_induce, List.map_attachWith]; simp
            rw [← hmap] at hc; exact hc.of_map
          exact htr.isAcyclic c'_walk hc'_cyc
        let S' : Finset ↥cF_max := S.attach.map
          ⟨fun v ↦ ⟨v.1, hS_sub_cF v.1 v.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        let U' : Finset ↥cG_max := U.attach.map
          ⟨fun w ↦ ⟨w.1, hC_sub_cG w.1 (hU_sub_C w.2)⟩,
           fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        have hS'_mem : ∀ x : ↥cF_max, x ∈ S' ↔ x.1 ∈ S := fun x ↦ by
          simp only [S', Finset.mem_map, Finset.mem_attach, true_and]
          exact ⟨fun ⟨v, hv⟩ ↦ by subst hv; exact v.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
        have hU'_mem : ∀ y : ↥cG_max, y ∈ U' ↔ y.1 ∈ U := fun y ↦ by
          simp only [U', Finset.mem_map, Finset.mem_attach, true_and]
          exact ⟨fun ⟨w, hw⟩ ↦ by subst hw; exact w.2, fun hy ↦ ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩⟩
        let φ' : S' ≃ U' :=
          { toFun := fun v ↦
              ⟨⟨(φ ⟨v.1.1, (hS'_mem v.1).mp v.2⟩).1,
                hC_sub_cG _ (hU_sub_C (φ ⟨v.1.1, (hS'_mem v.1).mp v.2⟩).2)⟩,
                (hU'_mem _).mpr (φ ⟨v.1.1, (hS'_mem v.1).mp v.2⟩).2⟩
            invFun := fun w ↦
              ⟨⟨(φ.symm ⟨w.1.1, (hU'_mem w.1).mp w.2⟩).1,
                hS_sub_cF _ (φ.symm ⟨w.1.1, (hU'_mem w.1).mp w.2⟩).2⟩,
                (hS'_mem _).mpr (φ.symm ⟨w.1.1, (hU'_mem w.1).mp w.2⟩).2⟩
            left_inv := fun v ↦ Subtype.ext (Subtype.ext
              (congrArg (fun x : ↥S ↦ x.1) (φ.left_inv ⟨v.1.1, (hS'_mem v.1).mp v.2⟩)))
            right_inv := fun w ↦ Subtype.ext (Subtype.ext
              (congrArg (fun x : ↥U ↦ x.1) (φ.right_inv ⟨w.1.1, (hU'_mem w.1).mp w.2⟩))) }
        have hS'_card : S'.card = k := by
          rw [Finset.card_map, Finset.card_attach, hScard]
        have hiso' : ∀ v : S',
            Nonempty (cF_max.toSimpleGraph.deleteVertex v.1 ≃g
              cG_max.toSimpleGraph.deleteVertex (φ' v).1) := fun v ↦ by
          obtain ⟨e_v⟩ := hiso ⟨v.1.1, (hS'_mem v.1).mp v.2⟩
          have hspec := compSpectrum_eq_of_iso e_v
          have hφ_eq : (φ ⟨v.1.1, (hS'_mem v.1).mp v.2⟩).1 = (φ' v).1.1 := rfl
          rw [hφ_eq, compSpectrum_deleteVertex_of_mem cF_max v.1.2,
            compSpectrum_deleteVertex_of_mem cG_max (φ' v).1.2, hother_eq] at hspec
          have hv1 : (⟨v.1.1, v.1.2⟩ : ↥cF_max) = v.1 := rfl
          have hphi1 : (⟨(φ' v).1.1, (φ' v).1.2⟩ : ↥cG_max) = (φ' v).1 := rfl
          rw [hv1, hphi1] at hspec
          have hadd :
              otherComps cG_max + compSpectrum (cF_max.toSimpleGraph.deleteVertex v.1) =
                otherComps cG_max +
                  compSpectrum (cG_max.toSimpleGraph.deleteVertex (φ' v).1) := hspec
          exact iso_of_compSpectrum_eq (add_left_cancel hadd)
        have hcomm' : cF_max.toSimpleGraph.HasCommonCards cG_max.toSimpleGraph k :=
          ⟨S', U', φ', hS'_card, hiso'⟩
        have hcard_cF : Fintype.card ↥cF_max = M_F := by
          rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp]
        have hcard_cG : Fintype.card ↥cG_max = M_F := by
          rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp, hMF_eq_MG]
        exact htree hcard_cF hcard_cG hT'_tree hG'_not_tree (by omega) le_rfl hcomm'
    · by_cases hKF_sub1 : Nat.card F.ConnectedComponent + 1 = Nat.card G.ConnectedComponent
      · -- Case 3: κ_F + 1 = κ_G
        have hdeg_v₀ : F.degree v₀ = 2 := by
          have hbal := hdeg_bal ⟨e₀⟩
          omega
        by_cases hMF_eq : M_F = M_G - 1
        · -- Case 3a: κ_F + 1 = κ_G and M_F = M_G - 1
          by_cases hU₂ : U₂.Nonempty
          · obtain ⟨w₁, hw₁⟩ := hU₂
            have hw₁U := (Finset.mem_filter.mp hw₁).1
            let v₁ : V := (φ.symm ⟨w₁, hw₁U⟩).1
            have hv₁_pre : v₁ ∈ preU₂ :=
              Finset.mem_image.mpr ⟨⟨w₁, hw₁⟩, Finset.mem_attach _ _, rfl⟩
            have hv₁_not_cF : v₁ ∉ cF_max.supp := hpreU₂_out hMF_eq v₁ hv₁_pre
            have hv₁_deg : F.degree v₁ = 2 := by
              have hbal := hdeg_bal (hiso (φ.symm ⟨w₁, hw₁U⟩))
              have hvw : (φ (φ.symm ⟨w₁, hw₁U⟩)).1 = w₁ :=
                congrArg Subtype.val (φ.apply_symm_apply ⟨w₁, hw₁U⟩)
              have hdw₁ : G.degree w₁ = 2 := (Finset.mem_filter.mp hw₁).2
              rw [hvw, hdw₁] at hbal
              change F.degree v₁ + 1 + Nat.card F.ConnectedComponent =
                2 + Nat.card G.ConnectedComponent at hbal
              omega
            let c₁ : F.ConnectedComponent := F.connectedComponentMk v₁
            have hc₁_ne : c₁ ≠ cF_max := fun h ↦
              hv₁_not_cF (h ▸ (ConnectedComponent.mem_supp_iff c₁ v₁).mpr rfl)
            have h3_c₁ : 3 ≤ c₁.supp.ncard := by
              have hsub : insert v₁ (F.neighborFinset v₁) ⊆ c₁.supp.toFinset := fun x hx ↦ by
                rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
                rcases Finset.mem_insert.mp hx with rfl | hx_nb
                · exact Reachable.refl _
                · exact ((F.mem_neighborFinset v₁ x).mp hx_nb).reachable.symm
              have hle := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (F.notMem_neighborFinset_self v₁),
                F.card_neighborFinset_eq_degree, hv₁_deg, ← Set.ncard_coe_finset,
                Set.coe_toFinset] at hle
              exact hle
            have hleaf := card_deg_three_add_two_le_leaves_of_comp hF c₁ (by omega)
            let L₁ := Finset.univ.filter fun x : V ↦ x ∈ c₁.supp ∧ F.degree x = 1
            have hL₁_ge : 2 ≤ L₁.card := by
              have h1_eq : L₁.card = {x : V | x ∈ c₁.supp ∧ F.degree x = 1}.ncard := by
                rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [L₁]
              omega
            have hd_cF_pre : Disjoint cF_max.supp.toFinset preU₂ :=
              Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
                hpreU₂_out hMF_eq v hv₂ (Set.mem_toFinset.mp hv₁)
            have hd_cF_L₁ : Disjoint cF_max.supp.toFinset L₁ :=
              Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                have h1' := Set.mem_toFinset.mp hx₁
                have h2' := (Finset.mem_filter.mp hx₂).2.1
                rw [ConnectedComponent.mem_supp_iff] at h1' h2'
                exact hc₁_ne (h2'.symm.trans h1')
            have hpreU₂_deg : ∀ v ∈ preU₂, F.degree v = 2 := fun v hv ↦ by
              obtain ⟨⟨w, hw₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
              dsimp only
              have hbal := hdeg_bal (hiso (φ.symm ⟨w, (Finset.mem_filter.mp hw₂).1⟩))
              have hvw : (φ (φ.symm ⟨w, (Finset.mem_filter.mp hw₂).1⟩)).1 = w :=
                congrArg Subtype.val (φ.apply_symm_apply ⟨w, _⟩)
              have hdw : G.degree w = 2 := (Finset.mem_filter.mp hw₂).2
              rw [hvw] at hbal
              omega
            have hd_pre_L₁ : Disjoint preU₂ L₁ :=
              Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                have h2' := hpreU₂_deg x hx₁
                have h1' := (Finset.mem_filter.mp hx₂).2.2
                omega
            have htot := Finset.card_le_univ ((cF_max.supp.toFinset ∪ preU₂) ∪ L₁)
            rw [Finset.card_union_of_disjoint
                  (Finset.disjoint_union_left.mpr ⟨hd_cF_L₁, hd_pre_L₁⟩),
              Finset.card_union_of_disjoint hd_cF_pre, ← Set.ncard_coe_finset cF_max.supp.toFinset,
              Set.coe_toFinset, hpreU₂_card, hV] at htot
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hU₂
            have : U₂.card = 0 := by rw [hU₂, Finset.card_empty]
            omega
        · -- Case 3b: κ_F + 1 = κ_G and M_G < M_F
          have hv₀_supp : v₀ ∈ cF_max.supp := by
            by_contra hv₀_not
            have h_out := (maxCompSize_deleteVertex_lt_iff (hV.symm ▸ (by omega : 2 ≤ n)) cF_max
              (hV.symm ▸ (by omega : n < 2 * M_F)) v₀).2.1 hv₀_not
            exact hMF_eq (h_out.symm.trans hmax_del_v₀)
          have hdel_v₀_le := maxCompSize_deleteVertex_le_sub_two_of_isAcyclic_deg_two hF cF_max
            (hV.symm ▸ (by omega : n + 3 ≤ 2 * M_F)) hv₀_supp hdeg_v₀
          have hMG_lt_MF : M_G + 1 ≤ M_F := by omega
          have hS_sub_cF : ∀ v ∈ S, v ∈ cF_max.supp := fun v hvS ↦ by
            obtain ⟨e_del⟩ := hiso ⟨v, hvS⟩
            have hw_cG := hC_sub_cG _ (hU_sub_C (φ ⟨v, hvS⟩).2)
            have hlt_G := (maxCompSize_deleteVertex_lt_iff (hW.symm ▸ (by omega : 2 ≤ n)) cG_max
              (hW.symm ▸ (by omega : n < 2 * M_G)) (φ ⟨v, hvS⟩).1).1 hw_cG
            have hmax_v : maxCompSize (F.deleteVertex v) < M_F := by
              rw [maxCompSize_eq_of_iso e_del]; exact lt_of_le_of_lt hlt_G (by omega)
            exact (maxCompSize_deleteVertex_lt_iff (hV.symm ▸ (by omega : 2 ≤ n)) cF_max
              (hV.symm ▸ (by omega : n < 2 * M_F)) v).2.2.mpr hmax_v
          have hsum_F := sum_fst_otherComps cF_max
          have hsum_G := sum_fst_otherComps cG_max
          rw [hV] at hsum_F
          rw [hW] at hsum_G
          obtain ⟨x₀, hx₀_lt⟩ :
              ∃ x₀ : Σ m : ℕ, SimpleGraph.UnlabeledGraph m,
                (otherComps cF_max).count x₀ < (otherComps cG_max).count x₀ := by
            by_contra! hle
            have hle_m : otherComps cG_max ≤ otherComps cF_max := Multiset.le_iff_count.mpr hle
            obtain ⟨C_diff, hC_eq⟩ := Multiset.le_iff_exists_add.mp hle_m
            have hsum_le : ((otherComps cG_max).map Sigma.fst).sum ≤
                ((otherComps cF_max).map Sigma.fst).sum := by
              rw [hC_eq, Multiset.map_add, Multiset.sum_add]
              exact Nat.le_add_right _ _
            omega
          have hx₀_mem : x₀ ∈ otherComps cG_max := Multiset.count_pos.mp (by omega)
          obtain ⟨c₁, hc₁_ne, hc₁_iso⟩ := mem_otherComps_imp hx₀_mem
          set h₀ : ℕ := x₀.1
          have hh₀_eq : h₀ = c₁.supp.ncard := by
            dsimp only [h₀]
            rw [← hc₁_iso, compIsoClass_fst]
          have hh₀_pos : 1 ≤ h₀ := hh₀_eq ▸ (Set.ncard_pos (Set.toFinite _)).mpr c₁.nonempty_supp
          have hh₀_le : h₀ ≤ n - M_G := hh₀_eq ▸ (hW.symm ▸ hmaxG_eq.2 c₁ hc₁_ne)
          have : Fintype ↥cF_max := Fintype.ofFinite ↥cF_max
          have : Fintype ↥cG_max := Fintype.ofFinite ↥cG_max
          have hS_comp : ∀ v (hvS : v ∈ S),
              ∃ d : (cF_max.toSimpleGraph.deleteVertex ⟨v, hS_sub_cF v hvS⟩).ConnectedComponent,
                d.supp.ncard = h₀ := fun v hvS ↦ by
            have hw_cG := hC_sub_cG _ (hU_sub_C (φ ⟨v, hvS⟩).2)
            obtain ⟨e_v⟩ := hiso ⟨v, hvS⟩
            have hspec := compSpectrum_eq_of_iso e_v
            rw [compSpectrum_deleteVertex_of_mem cF_max (hS_sub_cF v hvS),
              compSpectrum_deleteVertex_of_mem cG_max hw_cG] at hspec
            have hcnt := congrArg (Multiset.count x₀) hspec
            rw [Multiset.count_add, Multiset.count_add] at hcnt
            have hcnt_pos :
                0 < (compSpectrum ((F.induce cF_max.supp).deleteVertex
                  ⟨v, hS_sub_cF v hvS⟩)).count x₀ := by omega
            have hx₀_in_del :
                x₀ ∈ compSpectrum (cF_max.toSimpleGraph.deleteVertex ⟨v, hS_sub_cF v hvS⟩) :=
              Multiset.count_pos.mp hcnt_pos
            exact exists_comp_ncard_eq_of_mem_compSpectrum hx₀_in_del
          let S' : Finset ↥cF_max := S.attach.map
            ⟨fun v ↦ ⟨v.1, hS_sub_cF v.1 v.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
          have hS'_card : S'.card = k := by
            rw [Finset.card_map, Finset.card_attach, hScard]
          have hS'_sub :
              (S' : Set ↥cF_max) ⊆ {v' : ↥cF_max |
                ∃ d : (cF_max.toSimpleGraph.deleteVertex v').ConnectedComponent,
                  d.supp.ncard = h₀} := fun v' hv' ↦ by
            obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv')
            exact hS_comp v.1 v.2
          have hk_le_nc :
              k ≤ {v' : ↥cF_max |
                ∃ d : (cF_max.toSimpleGraph.deleteVertex v').ConnectedComponent,
                  d.supp.ncard = h₀}.ncard := by
            rw [← hS'_card, ← Set.ncard_coe_finset S']
            exact Set.ncard_le_ncard hS'_sub (Set.toFinite _)
          have hcard_cF : Fintype.card ↥cF_max = M_F := by
            rw [← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp]
          by_cases h2h : 2 * h₀ < M_F
          · have hle := component_card_eq_cards_le cF_max.connected_toSimpleGraph hh₀_pos
              (hcard_cF.symm ▸ h2h)
            rw [hcard_cF] at hle
            have hdiv : (h₀ + 1) * (M_F / (h₀ + 1)) ≤ M_F := Nat.mul_div_le M_F (h₀ + 1)
            have h2_le : 2 * (M_F / (h₀ + 1)) ≤ M_F :=
              (Nat.mul_le_mul_right _ (by omega : 2 ≤ h₀ + 1)).trans hdiv
            omega
          · have hle := card_deleteVertex_component_card_eq_le_of_two_mul_ge
              cF_max.connected_toSimpleGraph
              (hcard_cF.symm ▸ (by omega : h₀ < M_F))
              (hcard_cF.symm ▸ (by omega : M_F ≤ 2 * h₀))
            rw [hcard_cF] at hle
            have hmul4 : 4 * k ≤ k * (M_F - h₀) :=
              (mul_comm 4 k).trans_le (Nat.mul_le_mul_left k (by omega : 4 ≤ M_F - h₀))
            have hmul_k :
                k * (M_F - h₀) ≤
                  {v' : ↥cF_max |
                    ∃ d : (cF_max.toSimpleGraph.deleteVertex v').ConnectedComponent,
                      d.supp.ncard = h₀}.ncard * (M_F - h₀) :=
              Nat.mul_le_mul_right (M_F - h₀) hk_le_nc
            omega
      · -- Case 4: κ_F + 2 ≤ κ_G
        have hKF2 : Nat.card F.ConnectedComponent + 2 ≤ Nat.card G.ConnectedComponent := by omega
        let D₃ := Finset.univ.filter fun v : V ↦ 3 ≤ F.degree v
        let D₁ := Finset.univ.filter fun v : V ↦ F.degree v = 1
        have hS_sub_D₃ : S ⊆ D₃ := fun v hvS ↦ by
          have hbal := hdeg_bal (hiso ⟨v, hvS⟩)
          dsimp only at hbal
          have h2 := two_le_degree_of_mem_cycle_support hc
            (List.mem_toFinset.mp (hU_sub_C (φ ⟨v, hvS⟩).2))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        let C_S := S.image F.connectedComponentMk
        have hC_S_ne : C_S.Nonempty := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          exact ⟨F.connectedComponentMk x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
        have hdeg_le_sum : ∀ c₀ ∈ C_S,
            (D₃.filter (· ∈ c₀.supp)).card + 2 ≤ (D₁.filter (· ∈ c₀.supp)).card := by
          intro c₀ hc₀
          obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hc₀
          have hv_deg : 3 ≤ F.degree v := (Finset.mem_filter.mp (hS_sub_D₃ hvS)).2
          have h2_c₀ : 2 ≤ (F.connectedComponentMk v).supp.ncard := by
            have hsub :
                insert v (F.neighborFinset v) ⊆ (F.connectedComponentMk v).supp.toFinset := by
              intro z hz
              rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
              rcases Finset.mem_insert.mp hz with rfl | hz_nb
              · exact Reachable.refl _
              · exact ((F.mem_neighborFinset v z).mp hz_nb).reachable.symm
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (F.notMem_neighborFinset_self v),
              F.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, Set.coe_toFinset] at hle
            omega
          have hleaf := card_deg_three_add_two_le_leaves_of_comp hF (F.connectedComponentMk v) h2_c₀
          have h3_eq : (D₃.filter (· ∈ (F.connectedComponentMk v).supp)).card =
              {x : V | x ∈ (F.connectedComponentMk v).supp ∧ 3 ≤ F.degree x}.ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [D₃, and_comm]
          have h1_eq : (D₁.filter (· ∈ (F.connectedComponentMk v).supp)).card =
              {x : V | x ∈ (F.connectedComponentMk v).supp ∧ F.degree x = 1}.ncard := by
            rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [D₁, and_comm]
          omega
        have hsum_ineq := Finset.sum_le_sum hdeg_le_sum
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_ineq
        have hD₃_sum : S.card ≤ ∑ c₀ ∈ C_S, (D₃.filter (· ∈ c₀.supp)).card := by
          calc S.card ≤ (C_S.biUnion fun c₀ ↦ D₃.filter (· ∈ c₀.supp)).card :=
                Finset.card_le_card fun v hvS ↦ Finset.mem_biUnion.mpr
                  ⟨F.connectedComponentMk v, Finset.mem_image.mpr ⟨v, hvS, rfl⟩,
                    Finset.mem_filter.mpr ⟨hS_sub_D₃ hvS, rfl⟩⟩
            _ = ∑ c₀ ∈ C_S, (D₃.filter (· ∈ c₀.supp)).card :=
                Finset.card_biUnion fun c₁ _ c₂ _ hne ↦
                Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                  have h1' := (Finset.mem_filter.mp hx₁).2
                  have h2' := (Finset.mem_filter.mp hx₂).2
                  rw [ConnectedComponent.mem_supp_iff] at h1' h2'
                  exact hne (h1'.symm.trans h2')
        have hD₁_sum : ∑ c₀ ∈ C_S, (D₁.filter (· ∈ c₀.supp)).card ≤ D₁.card := by
          calc ∑ c₀ ∈ C_S, (D₁.filter (· ∈ c₀.supp)).card =
                (C_S.biUnion fun c₀ ↦ D₁.filter (· ∈ c₀.supp)).card :=
                (Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                  have h1' := (Finset.mem_filter.mp hx₁).2
                  have h2' := (Finset.mem_filter.mp hx₂).2
                  rw [ConnectedComponent.mem_supp_iff] at h1' h2'
                  exact hne (h1'.symm.trans h2')).symm
            _ ≤ D₁.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
                Finset.filter_subset _ _)
        have hC_S_pos : 1 ≤ C_S.card := Finset.card_pos.mpr hC_S_ne
        have hdisj_SD₁ : Disjoint S D₁ := Finset.disjoint_left.mpr fun x hxS hxD₁ ↦ by
          have h3 := (Finset.mem_filter.mp (hS_sub_D₃ hxS)).2
          have h1' := (Finset.mem_filter.mp hxD₁).2; omega
        have htot := Finset.card_le_univ (S ∪ D₁)
        rw [Finset.card_union_of_disjoint hdisj_SD₁, hV] at htot
        omega

/-- Conditional Remark after Theorem `\label{main forest}` (`main.tex:463-464`): if `IsTree`
is recognizable on every component size `c₀` from `k' ≥ max (c₀ / 2 + 2) (n / 2 + 2)` cards, then
`IsAcyclic` is recognizable on `n`-vertex graphs from `n / 2 + 2` cards. -/
theorem isAcyclic_isRecognizableFromCards_of_tree_bound.{u} {n : ℕ}
    (htree : ∀ {c₀ k' : ℕ}, c₀ / 2 + 2 ≤ k' → n / 2 + 2 ≤ k' →
      IsRecognizableFromCards.{u}
        (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.IsTree) c₀ k') :
    IsRecognizableFromCards.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.IsAcyclic) n (n / 2 + 2) := by
  rw [isRecognizableFromCards_def]
  intro V W _ _ hV hW F G hcomm
  have hbot : ∀ {V' W' : Type u} [Fintype V'] [Fintype W']
      {T' : SimpleGraph V'} {G' : SimpleGraph W'} {c₀ k' : ℕ},
      Fintype.card V' = c₀ → Fintype.card W' = c₀ → T'.IsTree → ¬ G'.IsTree →
      c₀ / 2 + 2 ≤ k' → n / 2 + 2 ≤ k' → ¬ T'.HasCommonCards G' k' :=
    fun hV' hW' hT' hG' hc₀ hk' hcomm' ↦ by
      have hrec := @htree _ _ hc₀ hk'
      rw [isRecognizableFromCards_def] at hrec
      exact hG' ((hrec hV' hW' _ _ hcomm').mp hT')
  constructor
  · intro hF; by_contra hG
    exact not_hasCommonCards_isAcyclic_not_isAcyclic_of_tree_bound
      hV hW hF hG le_rfl hbot hcomm
  · intro hG; by_contra hF
    exact not_hasCommonCards_isAcyclic_not_isAcyclic_of_tree_bound
      hW hV hG hF le_rfl hbot hcomm.symm

/-- For `n ≥ 5000` and `k ≥ n / 2 + 2`, an `n`-vertex forest `F` and an `n`-vertex non-forest `G`
cannot share `k` common cards. -/
theorem not_hasCommonCards_isAcyclic_not_isAcyclic_half.{u, v}
    {V : Type u} {W : Type v} [Fintype V] [Fintype W] {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hn : 5000 ≤ n)
    {F : SimpleGraph V} {G : SimpleGraph W}
    (hF : F.IsAcyclic) (hG : ¬ G.IsAcyclic) (hk : n / 2 + 2 ≤ k)
    (hcomm : F.HasCommonCards G k) : False :=
  not_hasCommonCards_isAcyclic_not_isAcyclic_of_tree_bound hV hW hF hG hk
    (fun hV' _ hT' hG' hc₀ hk' hcomm' ↦
      not_hasCommonCards_isTree_not_isTree_of_ge hT' hG' (hV' ▸ hc₀) (by omega) hcomm')
    hcomm

/-- **Theorem `\label{main forest}`** (`main.tex:141-143, 422-459`): for all `n ≥ 5000`, whether
an `n`-vertex graph is a forest (`SimpleGraph.IsAcyclic`) is recognizable from any `⌊n / 2⌋ + 2`
cards. -/
theorem isAcyclic_isRecognizableFromCards.{u} {n : ℕ} (hn : 5000 ≤ n) :
    IsRecognizableFromCards.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.IsAcyclic) n (n / 2 + 2) := by
  rw [isRecognizableFromCards_def]
  intro V W _ _ hV hW F G hcomm
  constructor
  · intro hF; by_contra hG
    exact not_hasCommonCards_isAcyclic_not_isAcyclic_half hV hW hn hF hG le_rfl hcomm
  · intro hG; by_contra hF
    exact not_hasCommonCards_isAcyclic_not_isAcyclic_half hW hV hn hG hF le_rfl hcomm.symm

end Papers.arxiv_2311_16665
