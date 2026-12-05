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

public import Papers.arxiv_2304_11021.AvoidanceIndexBipartite
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Equipartite Avoidance Index (`cor:multipartite`) for arXiv:2304.11021

This module formalizes Corollary `cor:multipartite` from Section 5 (`sec:index`) of G. Erskine,
T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`):

- `avoidanceIndex_completeEquipartite_even`: for all `s ≥ 2` and `k ≥ 2`, the complete
  equipartite graph `completeEquipartiteGraph k (2 * s)` has avoidance index `2 * s - 1`, proved
  by splicing induction from `k = 2` (`thm:K2s2s`).

## Main declarations

- `Papers.arxiv_2304_11021.avoidanceIndex_completeEquipartite_even`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 5 `sec:index`):
- `cor:multipartite` (`Eulerian.tex:701-706`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Complete Equipartite Graphs (`cor:multipartite`) -/

section MultipartiteAvoidance

private def partialEquipGraph (k s : ℕ) (S : Finset (Fin k)) :
    SimpleGraph (Fin k × Fin (2 * s) ⊕ Fin (2 * s)) where
  Adj u v :=
    match u, v with
    | .inl (a, _), .inl (b, _) => a ≠ b
    | .inl (a, _), .inr _ => a ∈ S
    | .inr _, .inl (a, _) => a ∈ S
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp_all⟩

private instance instDecidableRelPartialEquipAdj (k s : ℕ) (S : Finset (Fin k)) :
    DecidableRel (partialEquipGraph k s S).Adj
  | .inl (a, _), .inl (b, _) => inferInstanceAs (Decidable (a ≠ b))
  | .inl (a, _), .inr _ => inferInstanceAs (Decidable (a ∈ S))
  | .inr _, .inl (a, _) => inferInstanceAs (Decidable (a ∈ S))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private lemma isEulerianGraph_completeEquipartite {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (completeEquipartiteGraph k (2 * s)).IsEulerianGraph := by
  let G := completeEquipartiteGraph k (2 * s)
  let h0k : Fin k := ⟨0, by omega⟩
  let h1k : Fin k := ⟨1, by omega⟩
  let h0s : Fin (2 * s) := ⟨0, by omega⟩
  have : Nonempty (Fin k × Fin (2 * s)) := ⟨(h0k, h0s)⟩
  have hconn : G.Connected := by
    have hreach : ∀ v : Fin k × Fin (2 * s), G.Reachable (h0k, h0s) v := fun ⟨a, x⟩ ↦ by
      by_cases ha : a = h0k
      · subst ha
        exact (by simp [G, h0k, h1k, Fin.ext_iff] : G.Adj (h0k, h0s) (h1k, h0s)).reachable.trans
          (by simp [G, h0k, h1k, Fin.ext_iff] : G.Adj (h1k, h0s) (h0k, x)).reachable
      · exact (by simp [G, Ne.symm ha] : G.Adj (h0k, h0s) (a, x)).reachable
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  refine isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ ?_⟩
  rw [isRegularOfDegree_completeEquipartiteGraph k (2 * s) v]
  exact ⟨(k - 1) * s, by ring⟩

private lemma completeEquipartiteGraph_vertex_transitive (k m : ℕ) :
    ∀ u v : Fin k × Fin m,
      ∃ φ : completeEquipartiteGraph k m ≃g completeEquipartiteGraph k m, φ u = v := by
  intro u v
  refine ⟨⟨Equiv.prodCongr (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2), fun {x y} ↦ ?_⟩,
    by simp [Prod.ext_iff]⟩
  simp [(Equiv.swap u.1 v.1).injective.eq_iff]

private lemma partialEquipGraph_step_ind {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (C₀ : Fin (2 * s - 1) →
      (completeEquipartiteGraph k (2 * s)).Walk (⟨0, by omega⟩, ⟨0, by omega⟩)
        (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hC₀ : (completeEquipartiteGraph k (2 * s)).MutuallyAvoidingEulerian C₀)
    (l : List (Fin k)) (hl : l.Nodup) :
    ∃ C : Fin (2 * s - 1) →
        (partialEquipGraph k s l.toFinset).Walk (.inl (⟨0, by omega⟩, ⟨0, by omega⟩))
          (.inl (⟨0, by omega⟩, ⟨0, by omega⟩)),
      (partialEquipGraph k s l.toFinset).MutuallyAvoidingEulerian C ∧
      ∀ (j : Fin (2 * s - 1)) (t : ℕ), t ≤ (C ⟨0, by omega⟩).length →
        ((C ⟨0, by omega⟩).getVert t).isLeft = ((C j).getVert t).isLeft := by
  have : NeZero (2 * s - 1) := ⟨by omega⟩
  have : NeZero (2 * s) := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  let u0 : Fin k × Fin (2 * s) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  induction l with
  | nil =>
    let liftHom : completeEquipartiteGraph k (2 * s) →g partialEquipGraph k s [].toFinset :=
      ⟨Sum.inl, fun {x y} h ↦ h⟩
    refine ⟨fun j ↦ (C₀ j).map liftHom, ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩, fun j t _ ↦ ?_⟩
    · have hnd : ((C₀ j).map liftHom).edges.Nodup := by
        rw [Walk.edges_map]
        exact (hC₀.1 j).isTrail.edges_nodup.map (Sym2.map.injective Sum.inl_injective)
      have htrail : ((C₀ j).map liftHom).IsTrail := ⟨hnd⟩
      refine htrail.isEulerian_of_forall_mem fun e he ↦ ?_
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeSet] at he
        rcases x with x | x <;> rcases y with y | y
        · have hxy : (completeEquipartiteGraph k (2 * s)).Adj x y := he
          rw [Walk.edges_map, List.mem_map]
          exact ⟨s(x, y), (hC₀.1 j).mem_edges_iff.mpr hxy, rfl⟩
        · simp [partialEquipGraph] at he
        · simp [partialEquipGraph] at he
        · simp [partialEquipGraph] at he
    · have hav := hC₀.2 hne
      refine ⟨by simpa only [Walk.length_map] using hav.1, fun t ht1 ht2 ↦ ?_⟩
      dsimp only at ht2; rw [Walk.length_map] at ht2
      have hget := hav.2 t ht1 ht2
      simp only [Walk.getVert_map, ne_eq, liftHom]
      exact ⟨fun h ↦ hget.1 (Sum.inl.inj h), hget.2⟩
    · dsimp only; rw [Walk.getVert_map, Walk.getVert_map]; rfl
  | cons a l' ih =>
    have hl' : l'.Nodup := (List.nodup_cons.mp hl).2
    have ha_not : a ∉ l' := (List.nodup_cons.mp hl).1
    have ha_fs : a ∉ l'.toFinset := by simpa using ha_not
    obtain ⟨C, hC, hleft⟩ := ih hl'
    let G' := partialEquipGraph k s l'.toFinset
    let G'' := partialEquipGraph k s (a :: l').toFinset
    have hsub_G' : ∀ u v, G'.Adj u v → G''.Adj u v := by
      intro u v huv
      cases u <;> cases v <;> simp_all [G', G'', partialEquipGraph]
    let va : Fin k × Fin (2 * s) := (a, 0)
    have hdeg_ge : 4 ≤ G'.degree (.inl va) := by
      let f : (completeEquipartiteGraph k (2 * s)).neighborFinset va →
          G'.neighborFinset (.inl va) := fun x ↦ ⟨.inl x.1, by
        have hx := (mem_neighborFinset _ _ _).mp x.2
        rw [mem_neighborFinset]; exact hx⟩
      have hinj : Function.Injective f := fun x y h ↦
        Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_coe, card_neighborFinset_eq_degree] at hcard
      rw [isRegularOfDegree_completeEquipartiteGraph] at hcard
      have hk1 : 1 ≤ k - 1 := by omega
      have h4 : 4 ≤ (k - 1) * (2 * s) := by nlinarith
      omega
    have hpos_C0 : 0 < (C 0).length := by
      rw [(hC.1 0).length_eq_card_edgeFinset]
      let b : Fin k := ⟨if a.1 = 0 then 1 else 0, by have := a.2; split_ifs <;> omega⟩
      have hba : a ≠ b := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp [b] at hv
        split_ifs at hv <;> omega
      refine Finset.card_pos.mpr ⟨s(.inl va, .inl (b, 0)), ?_⟩
      rw [mem_edgeFinset, mem_edgeSet]
      exact hba
    have hex_t : ∃ t : ℕ, 1 ≤ t ∧ t < (C 0).length ∧ (C 0).getVert t = .inl va := by
      have hcnt := count_getVert_eq_degree_of_isEulerian (hC.1 0) (.inl va)
      let S := Finset.univ.filter fun t : Fin (C 0).length ↦ (C 0).getVert t.1 = .inl va
      have hS_eq : 2 * S.card = G'.degree (.inl va) := by convert hcnt
      have hS2 : 2 ≤ S.card := by omega
      have hne0 : (S.filter fun t : Fin (C 0).length ↦ t.1 ≠ 0).Nonempty := by
        by_contra! hempty
        have hsub : S ⊆ {⟨0, hpos_C0⟩} := fun t ht ↦ by
          simp only [Finset.mem_singleton]
          by_contra h0
          exact Finset.notMem_empty t
            (hempty ▸ Finset.mem_filter.mpr ⟨ht, fun h ↦ h0 (Fin.ext h)⟩)
        have hc := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hc; omega
      obtain ⟨t₀_f, ht₀_mem⟩ := hne0
      obtain ⟨ht₀_S, ht₀_ne0⟩ := Finset.mem_filter.mp ht₀_mem
      exact ⟨t₀_f.1, Nat.pos_of_ne_zero ht₀_ne0, t₀_f.2, (Finset.mem_filter.mp ht₀_S).2⟩
    obtain ⟨t₀, ht₀_1, ht₀_lt, hC0_t⟩ := hex_t
    have hCj_left : ∀ j : Fin (2 * s - 1), ∃ b y, (C j).getVert t₀ = .inl (b, y) := fun j ↦ by
      have hl_eq := hleft j t₀ ht₀_lt.le
      change ((C 0).getVert t₀).isLeft = ((C j).getVert t₀).isLeft at hl_eq
      rw [hC0_t] at hl_eq
      cases hval : (C j).getVert t₀ with
      | inl p => exact ⟨p.1, p.2, rfl⟩
      | inr _ => rw [hval] at hl_eq; simp at hl_eq
    have hCj_a : ∀ j : Fin (2 * s - 1), ∃ y : Fin (2 * s),
        (C j).getVert t₀ = .inl (a, y) := fun j ↦ by
      obtain ⟨b, y, hy⟩ := hCj_left j
      by_cases hj0 : j = 0
      · subst hj0; rw [hC0_t] at hy
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj hy)
        exact ⟨0, hC0_t⟩
      · have hav := (hC.2 (Ne.symm hj0)).2 t₀ ht₀_1 ht₀_lt
        rw [hC0_t, hy] at hav
        have hba : b = a := by
          by_contra hne
          exact hav.2 (show G'.Adj (.inl (a, 0)) (.inl (b, y)) from Ne.symm hne)
        subst hba; exact ⟨y, hy⟩
    let y : Fin (2 * s - 1) → Fin (2 * s) := fun j ↦ (hCj_a j).choose
    have hy_spec : ∀ j, (C j).getVert t₀ = .inl (a, y j) := fun j ↦ (hCj_a j).choose_spec
    have hy_inj : Function.Injective y := fun j₁ j₂ heq ↦ by
      by_contra hne
      have ht₁_lt : t₀ < (C j₁).length := by
        rw [(hC.1 j₁).length_eq_card_edgeFinset, ← (hC.1 0).length_eq_card_edgeFinset]
        exact ht₀_lt
      have hav := (hC.2 hne).2 t₀ ht₀_1 ht₁_lt
      rw [hy_spec j₁, hy_spec j₂, heq] at hav
      exact hav.1 rfl
    let B₀ := bipartiteZigzagWalk s s 0 hs (by omega) (by omega)
    have hB₀_eul : B₀.IsEulerian := bipartiteZigzagWalk_isEulerian hs (by omega) (by omega)
    have hB₀_len : B₀.length = 4 * s * s := bipartiteZigzagWalk_length hs (by omega) (by omega)
    let embed : Fin (2 * s) → completeBipartiteGraph (Fin (2 * s)) (Fin (2 * s)) →g G'' :=
      fun y₀ ↦
        ⟨fun z ↦ match z with
          | .inl x => .inl (a, x + y₀)
          | .inr w => .inr (w + y₀),
         fun {z₁ z₂} hz ↦ by cases z₁ <;> cases z₂ <;> simp_all [G'', partialEquipGraph]⟩
    let incl : G' →g G'' := ⟨id, fun h ↦ hsub_G' _ _ h⟩
    let B : ∀ j : Fin (2 * s - 1),
        G''.Walk (((C j).map incl).getVert t₀) (((C j).map incl).getVert t₀) := fun j ↦
      (B₀.map (embed (y j))).copy
        (by rw [Walk.getVert_map, hy_spec j]; simp [embed, incl])
        (by rw [Walk.getVert_map, hy_spec j]; simp [embed, incl])
    let C' : Fin (2 * s - 1) → G''.Walk (.inl u0) (.inl u0) := fun j ↦
      spliceWalk ((C j).map incl) t₀ (B j)
    refine ⟨C', ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩, fun j t ht ↦ ?_⟩
    · have hlen_Cj : ((C j).map incl).length = (C 0).length := by
        rw [Walk.length_map, (hC.1 j).length_eq_card_edgeFinset,
          (hC.1 0).length_eq_card_edgeFinset]
      have ht₀_le : t₀ ≤ ((C j).map incl).length := by rw [hlen_Cj]; exact ht₀_lt.le
      have hperm : (C' j).edges.Perm ((B j).edges ++ ((C j).map incl).edges) :=
        spliceWalk_edges_perm _ _ _
      have hB_nd : (B j).edges.Nodup := by
        rw [Walk.edges_copy, Walk.edges_map]
        refine hB₀_eul.isTrail.edges_nodup.map (Sym2.map.injective fun z₁ z₂ h ↦ ?_)
        rcases z₁ with x₁ | w₁ <;> rcases z₂ with x₂ | w₂ <;> dsimp [embed] at h
        · exact congrArg Sum.inl (add_right_cancel (Prod.ext_iff.mp (Sum.inl.inj h)).2)
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact congrArg Sum.inr (add_right_cancel (Sum.inr.inj h))
      have hC_nd : ((C j).map incl).edges.Nodup := by
        rw [Walk.edges_map]
        exact (hC.1 j).isTrail.edges_nodup.map (Sym2.map.injective Function.injective_id)
      have hdisj : List.Disjoint (B j).edges ((C j).map incl).edges := by
        intro e heB heC
        rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at heB
        obtain ⟨e₀, he₀, rfl⟩ := heB
        have he₀_edge := B₀.edges_subset_edgeSet he₀
        rw [Walk.edges_map, List.mem_map] at heC
        obtain ⟨e₁, he₁, he_eq⟩ := heC
        have he₁_edge := (C j).edges_subset_edgeSet he₁
        induction e₀ using Sym2.ind with | _ p q =>
          induction e₁ using Sym2.ind with | _ r w =>
            replace he_eq : s(embed (y j) p, embed (y j) q) = s(incl r, incl w) := he_eq.symm
            rw [Sym2.eq_iff] at he_eq
            rcases p with xp | zp <;> rcases q with xq | zq
            · simp at he₀_edge
            · rcases he_eq with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ <;>
                (have hrw : G'.Adj (incl r) (incl w) := he₁_edge
                 rw [← hp', ← hq'] at hrw
                 exact ha_fs (by simpa [G', embed, partialEquipGraph] using hrw))
            · rcases he_eq with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ <;>
                (have hrw : G'.Adj (incl r) (incl w) := he₁_edge
                 rw [← hp', ← hq'] at hrw
                 exact ha_fs (by simpa [G', embed, partialEquipGraph] using hrw))
            · simp at he₀_edge
      have hnd : (C' j).edges.Nodup :=
        hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨hB_nd, hC_nd, fun x hx y hy hxy ↦
          hdisj hx (hxy ▸ hy)⟩)
      have htrail : (C' j).IsTrail := ⟨hnd⟩
      refine htrail.isEulerian_of_forall_mem fun e he ↦ ?_
      rw [hperm.mem_iff, List.mem_append]
      induction e using Sym2.ind with | _ p q =>
        rw [mem_edgeSet] at he
        rcases p with ⟨ap, xp⟩ | wp <;> rcases q with ⟨aq, xq⟩ | wq
        · right
          rw [Walk.edges_map, List.mem_map]
          exact ⟨s(.inl (ap, xp), .inl (aq, xq)), (hC.1 j).mem_edges_iff.mpr he, rfl⟩
        · have hap : ap ∈ (a :: l').toFinset := by simpa [G'', partialEquipGraph] using he
          rw [List.toFinset_cons, Finset.mem_insert] at hap
          rcases hap with rfl | hap'
          · left; rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
            exact ⟨s(.inl (xp - y j), .inr (wq - y j)),
              hB₀_eul.mem_edges_iff.mpr (by simp), by simp [embed]⟩
          · right; rw [Walk.edges_map, List.mem_map]
            exact ⟨s(.inl (ap, xp), .inr wq),
              (hC.1 j).mem_edges_iff.mpr (by simpa [G', partialEquipGraph] using hap'), rfl⟩
        · have haq : aq ∈ (a :: l').toFinset := by simpa [G'', partialEquipGraph] using he
          rw [List.toFinset_cons, Finset.mem_insert] at haq
          rcases haq with rfl | haq'
          · left; rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
            exact ⟨s(.inr (wp - y j), .inl (xq - y j)),
              hB₀_eul.mem_edges_iff.mpr (by simp), by simp [embed]⟩
          · right; rw [Walk.edges_map, List.mem_map]
            exact ⟨s(.inr wp, .inl (aq, xq)),
              (hC.1 j).mem_edges_iff.mpr (by simpa [G', partialEquipGraph] using haq'), rfl⟩
        · simp [G'', partialEquipGraph] at he
    · have hC_lift : G''.AreAvoidingWalks ((C j₁).map incl) ((C j₂).map incl) := by
        have hav := hC.2 hne
        refine ⟨by simpa only [Walk.length_map] using hav.1, fun t ht1 ht2 ↦ ?_⟩
        rw [Walk.length_map] at ht2
        have hget := hav.2 t ht1 ht2
        simp only [Walk.getVert_map, ne_eq, incl]
        refine ⟨hget.1, fun hadj ↦ hget.2 ?_⟩
        have hlen1 : (C j₁).length = (C ⟨0, by omega⟩).length := by
          rw [(hC.1 j₁).length_eq_card_edgeFinset,
            (hC.1 ⟨0, by omega⟩).length_eq_card_edgeFinset]
        have hl1 := hleft j₁ t (hlen1 ▸ ht2.le)
        have hl2 := hleft j₂ t (hlen1 ▸ ht2.le)
        cases h1 : (C j₁).getVert t <;> cases h2 : (C j₂).getVert t
        · rw [h1, h2] at hadj; exact hadj
        · rw [h1] at hl1; rw [h2] at hl2
          exact Bool.noConfusion (hl1.symm.trans hl2)
        · rw [h1] at hl1; rw [h2] at hl2
          exact Bool.noConfusion (hl1.symm.trans hl2)
        · rw [h1, h2] at hadj; change False at hadj; exact hadj.elim
      have hB_avoid : G''.AreAvoidingWalks (B j₁) (B j₂) := by
        refine ⟨by simp only [B, Walk.length_copy, Walk.length_map], fun r hr1 hr2 ↦ ?_⟩
        simp only [B, Walk.length_copy, Walk.length_map] at hr2
        simp only [B, Walk.getVert_copy, Walk.getVert_map]
        have hne_y : y j₁ ≠ y j₂ := fun h ↦ hne (hy_inj h)
        cases hBr : B₀.getVert r <;> simp only [embed, ne_eq, G'', partialEquipGraph]
        · exact ⟨fun h ↦ hne_y (add_left_cancel (Prod.ext_iff.mp (Sum.inl.inj h)).2),
            fun h ↦ h rfl⟩
        · exact ⟨fun h ↦ hne_y (add_left_cancel (Sum.inr.inj h)), fun h ↦ h⟩
      have hlen1 : ((C j₁).map incl).length = (C 0).length := by
        rw [Walk.length_map, (hC.1 j₁).length_eq_card_edgeFinset,
          (hC.1 0).length_eq_card_edgeFinset]
      have hB_pos : 0 < (B j₁).length := by
        simp only [B, Walk.length_copy, Walk.length_map, hB₀_len]; nlinarith
      exact spliceWalk_areAvoidingWalks hC_lift ht₀_1 (by rw [hlen1]; exact ht₀_lt) hB_avoid hB_pos
    · have hlen_Cj : ((C j).map incl).length = (C 0).length := by
        rw [Walk.length_map, (hC.1 j).length_eq_card_edgeFinset,
          (hC.1 0).length_eq_card_edgeFinset]
      have hlen_B : ∀ i, (B i).length = B₀.length := fun i ↦ by
        simp only [B, Walk.length_copy, Walk.length_map]
      have hlen0 : (C' 0).length = (C 0).length + B₀.length := by
        rw [spliceWalk_length _ (by rw [Walk.length_map]; exact ht₀_lt.le),
          Walk.length_map, hlen_B 0]
      change t ≤ (C' 0).length at ht
      rw [hlen0] at ht
      change ((C' 0).getVert t).isLeft = ((C' j).getVert t).isLeft
      by_cases hkt : t ≤ t₀
      · rw [spliceWalk_getVert_le _ (by rw [Walk.length_map]; exact ht₀_lt.le) _ hkt,
          spliceWalk_getVert_le _ (by rw [hlen_Cj]; exact ht₀_lt.le) _ hkt]
        simp only [Walk.getVert_map, incl]
        exact hleft j t (hkt.trans ht₀_lt.le)
      · by_cases hkB : t ≤ t₀ + B₀.length
        · have hk_eq : t = t₀ + (t - t₀) := by omega
          rw [hk_eq,
            spliceWalk_getVert_mid _ (by rw [Walk.length_map]; exact ht₀_lt.le) _
              (by rw [hlen_B 0]; omega),
            spliceWalk_getVert_mid _ (by rw [hlen_Cj]; exact ht₀_lt.le) _
              (by rw [hlen_B j]; omega)]
          simp only [B, Walk.getVert_copy, Walk.getVert_map]
          cases B₀.getVert (t - t₀) <;> simp [embed]
        · have hk_ge : t₀ + B₀.length ≤ t := by omega
          rw [spliceWalk_getVert_ge _ (by rw [Walk.length_map]; exact ht₀_lt.le) _
              (by rw [hlen_B 0]; exact hk_ge) (by rw [Walk.length_map, hlen_B 0]; exact ht),
            spliceWalk_getVert_ge _ (by rw [hlen_Cj]; exact ht₀_lt.le) _
              (by rw [hlen_B j]; exact hk_ge) (by rw [hlen_Cj, hlen_B j]; exact ht),
            hlen_B 0, hlen_B j]
          simp only [Walk.getVert_map, incl]
          exact hleft j (t - B₀.length) (by change t - B₀.length ≤ (C 0).length; omega)

/-- **Corollary `cor:multipartite` (`Eulerian.tex:701-706`)**: for all `s ≥ 2` and `k ≥ 2`,
`(completeEquipartiteGraph k (2 * s)).avoidanceIndex = 2 * s - 1`. -/
theorem avoidanceIndex_completeEquipartite_even {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) :
    (completeEquipartiteGraph k (2 * s)).avoidanceIndex = 2 * s - 1 := by
  have hub : ∀ {k'}, 2 ≤ k' → (completeEquipartiteGraph k' (2 * s)).avoidanceIndex ≤ 2 * s - 1 :=
    fun {k'} hk' ↦ by
      let G := completeEquipartiteGraph k' (2 * s)
      have : Nonempty (Fin k' × Fin (2 * s)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      have heul : G.IsEulerianGraph := isEulerianGraph_completeEquipartite hk' (by omega)
      have hne : G.edgeFinset.Nonempty := ⟨s((⟨0, by omega⟩, ⟨0, by omega⟩),
          (⟨1, by omega⟩, ⟨0, by omega⟩)), by
        rw [mem_edgeFinset, mem_edgeSet]; simp [G, Fin.ext_iff]⟩
      have hmax_eq : G.maxDegree = (k' - 1) * (2 * s) :=
        (isRegularOfDegree_completeEquipartiteGraph k' (2 * s)).maxDegree_eq
      have hcard_eq : Fintype.card (Fin k' × Fin (2 * s)) = (k' - 1) * (2 * s) + 2 * s := by
        calc Fintype.card (Fin k' × Fin (2 * s))
            = k' * (2 * s) := by simp
          _ = ((k' - 1) + 1) * (2 * s) := by congr 1; omega
          _ = (k' - 1) * (2 * s) + 2 * s := by ring
      have hmax : G.maxDegree ≤ Fintype.card (Fin k' × Fin (2 * s)) - 2 := by
        rw [hmax_eq, hcard_eq]; omega
      have h := avoidanceIndex_le_card_sub_maxDegree_sub_one heul hne hmax
      rw [hmax_eq, hcard_eq] at h
      have hle : G.avoidanceIndex ≤ (k' - 1) * (2 * s) + 2 * s - (k' - 1) * (2 * s) - 1 := h
      exact hle.trans (by omega)
  have hlb : ∀ k', 2 ≤ k' → 2 * s - 1 ≤ (completeEquipartiteGraph k' (2 * s)).avoidanceIndex := by
    intro k' hk'
    induction k', hk' using Nat.le_induction with
    | base =>
      rw [avoidanceIndex_completeEquipartite_two (by omega)]
    | succ k' hk' ih =>
      have : NeZero (2 * s) := ⟨by omega⟩
      have : NeZero k' := ⟨by omega⟩
      have : NeZero (k' + 1) := ⟨by omega⟩
      have heul' : (completeEquipartiteGraph k' (2 * s)).IsEulerianGraph :=
        isEulerianGraph_completeEquipartite hk' (by omega)
      have hne' : (completeEquipartiteGraph k' (2 * s)).edgeFinset.Nonempty :=
        ⟨s((0, 0), (⟨1, by omega⟩, 0)), by rw [mem_edgeFinset, mem_edgeSet]; simp [Fin.ext_iff]⟩
      obtain ⟨C₀, hC₀⟩ := (le_avoidanceIndex_iff_forall_exists heul' hne').mp ih (0, 0)
      obtain ⟨C, hC, _⟩ := partialEquipGraph_step_ind hk' hs C₀ hC₀
        (List.finRange k') (List.nodup_finRange k')
      have hmem : ∀ a : Fin k', a ∈ (List.finRange k').toFinset := fun a ↦ by simp
      let φ : partialEquipGraph k' s (List.finRange k').toFinset ≃g
          completeEquipartiteGraph (k' + 1) (2 * s) :=
        { toFun := fun
            | .inl (a, x) => (⟨a.1, by omega⟩, x)
            | .inr z => (⟨k', by omega⟩, z)
          invFun := fun (p : Fin (k' + 1) × Fin (2 * s)) ↦
            if hp : p.1.1 < k' then .inl (⟨p.1.1, hp⟩, p.2) else .inr p.2
          left_inv := fun
            | .inl (a, x) => by simp [a.2]
            | .inr z => by simp
          right_inv := fun (i, x) ↦ by
            by_cases hi : i.1 < k'
            · simp [hi]
            · have hik : i.1 = k' := by omega
              simp [Fin.ext_iff, hik]
          map_rel_iff' := by
            intro u v
            rcases u with ⟨a, x⟩ | x <;> rcases v with ⟨b, y⟩ | y <;>
              simp [partialEquipGraph, Fin.ext_iff] <;> omega }
      have heul_succ : (completeEquipartiteGraph (k' + 1) (2 * s)).IsEulerianGraph :=
        isEulerianGraph_completeEquipartite (by omega) (by omega)
      have hne_succ : (completeEquipartiteGraph (k' + 1) (2 * s)).edgeFinset.Nonempty :=
        ⟨s((0, 0), (⟨1, by omega⟩, 0)), by rw [mem_edgeFinset, mem_edgeSet]; simp [Fin.ext_iff]⟩
      let C_mapped : Fin (2 * s - 1) →
          (completeEquipartiteGraph (k' + 1) (2 * s)).Walk (0, 0) (0, 0) :=
        fun j ↦ (C j).map φ.toHom
      have hC_mapped :
          (completeEquipartiteGraph (k' + 1) (2 * s)).MutuallyAvoidingEulerian C_mapped :=
        ⟨fun j ↦ (hC.1 j).map_iso φ, fun j₁ j₂ hne ↦ (hC.2 hne).map_iso φ⟩
      have hvt := avoidanceIndex_eq_vertexAvoidanceIndex_of_iso
        (completeEquipartiteGraph_vertex_transitive (k' + 1) (2 * s)) (0, 0)
      rw [hvt]
      exact hC_mapped.card_le_vertexAvoidanceIndex hne_succ
  exact le_antisymm (hub hk) (hlb k hk)

end MultipartiteAvoidance

end Papers.arxiv_2304_11021
