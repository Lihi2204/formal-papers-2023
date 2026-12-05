/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Carme Alvarez, Arnau Messegué,
   "The Diameter of Sum Basic Equilibria Games", arXiv:2304.12795,
   https://arxiv.org/abs/2304.12795v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2304_12795.Defs
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Cactus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 3 (Part 1): Block Graphs in Sum Basic Equilibria

Formalizes the block-graph portion of Section 3 of Aida Abiad, Carme Alvarez, and Arnau
Messegué, *The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`):

- **Adjacent cut-vertex separation lemma**:
  `IsSumBasicEquilibrium.ncard_branchComponent_eq_one_or_of_isBlock_of_adj`, showing that for any
  block `H` and adjacent vertices `u₁, u₂ ∈ H`, at least one of `W_H(u₁)`, `W_H(u₂)` is a
  singleton (in particular, `u₁` and `u₂` cannot both be cut vertices).
- **Block-graph diameter theorem**:
  `IsSumBasicEquilibrium.diam_le_two_of_isBlockGraph`.
- **Shared 5-vertex equilibrium helper**: `totalEDist_le_swapEdge_of_card_five`.
- **Concrete witness**: `twoTriangleCactus_witness`, proving that `twoTriangleCactus` (the
  5-vertex friendship graph formed by two triangles sharing one vertex) is a non-bipartite,
  multi-block block graph that is a sum basic equilibrium of diameter `2`.

## Source correspondence

Corresponds to `main.tex`, Section 3:
Lemma  and Corollary .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph PaperLib.SimpleGraph Set

section BlockEquilibria

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_adj_mem_branchComponent_of_one_lt_ncard [Finite V] {H : Set V} (u : V)
    (hlt : 1 < (branchComponent G H u).ncard) :
    ∃ v ∈ branchComponent G H u, G.Adj v u := by
  have hnt : (branchComponent G H u).Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp hlt
  obtain ⟨x, hx, hxu⟩ := hnt.exists_ne u
  obtain ⟨p, -, _⟩ := (connected_induce_branchComponent G H u).exists_path_of_dist
    ⟨u, self_mem_branchComponent G H u⟩ ⟨x, hx⟩
  cases p with
  | nil => exact (hxu rfl).elim
  | @cons _ v _ huv _ =>
    exact ⟨v.1, v.2, huv.symm⟩

private lemma block_swap_sum_le [Fintype V] (hG : G.Connected) {H : Set V} (hH : G.IsBlock H)
    {u₁ u₂ v₁ v₂ : V} (hu₁ : u₁ ∈ H) (hu₂ : u₂ ∈ H) (hadj : G.Adj u₁ u₂)
    (hv₁ : v₁ ∈ branchComponent G H u₁) (hv₁_adj : G.Adj v₁ u₁)
    (hv₂ : v₂ ∈ branchComponent G H u₂) (hv₂_adj : G.Adj v₂ u₂) :
    (∑ z : V, ((swapEdge G v₁ u₁ u₂).dist v₁ z : ℤ)) - ∑ z : V, (G.dist v₁ z : ℤ) ≤
      ((branchComponent G H u₁).ncard : ℤ) - 1 - ((branchComponent G H u₂).ncard : ℤ) +
        ∑ z ∈ by
          classical
          exact (Finset.univ.filter (· ∈ branchComponent G H u₁) ∪
            Finset.univ.filter (· ∈ branchComponent G H u₂))ᶜ,
          ((G.dist v₂ z : ℤ) - (G.dist v₁ z : ℤ)) := by
  classical
  let W₁ := branchComponent G H u₁
  let W₂ := branchComponent G H u₂
  let G' := swapEdge G v₁ u₁ u₂
  have hnb := IsBlock.hasNoExternalBypass hH
  have hdisj : Disjoint W₁ W₂ := hnb.disjoint_branchComponent hu₁ hu₂ hadj.ne
  have hu₂_notW₁ : u₂ ∉ W₁ := fun h ↦
    hadj.ne' (mem_of_mem_branchComponent_of_mem hu₁ h hu₂)
  have hv₁_ne_u₁ : v₁ ≠ u₁ := hv₁_adj.ne
  have hv₁_ne_u₂ : v₁ ≠ u₂ := fun h ↦ hu₂_notW₁ (h ▸ hv₁)
  have hconn' : G'.Connected := connected_swapEdge_of_adj_of_ne hG hadj hv₁_ne_u₂.symm
  have hv₁u₂' : G'.Adj v₁ u₂ := ⟨hv₁_ne_u₂, Or.inr rfl⟩
  have hu₂u₁' : G'.Adj u₂ u₁ := by
    refine ⟨hadj.ne', Or.inl ⟨hadj.symm, fun heq ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hv₁_ne_u₂ h.symm
    · exact hadj.ne' h
  have hW₁_bound (z : V) (hz : z ∈ W₁) : (G'.dist v₁ z : ℤ) ≤ (G.dist v₁ z : ℤ) + 1 := by
    obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist v₁ z
    by_cases hmem : s(v₁, u₁) ∈ p.edges
    · cases p with
      | nil => simp at hmem
      | @cons _ y _ hv₁y q =>
        have hv₁_not_q : v₁ ∉ q.support := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hq_avoid : s(v₁, u₁) ∉ q.edges := fun he ↦
          hv₁_not_q (q.fst_mem_support_of_mem_edges he)
        have hyeq : y = u₁ := by
          rw [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with he | he
          · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact (hv₁y.ne h1).elim
          · exact (hq_avoid he).elim
        subst y
        have hle := dist_le (Walk.cons hv₁u₂' (Walk.cons hu₂u₁' (walkToSwapEdge q hq_avoid)))
        simp only [Walk.length_cons, length_walkToSwapEdge] at hle hlen
        omega
    · have hle : G'.dist v₁ z ≤ p.length :=
        (dist_le (walkToSwapEdge p hmem)).trans_eq (length_walkToSwapEdge p hmem)
      omega
  have hW₂_bound (z : V) (hz : z ∈ W₂) : (G'.dist v₁ z : ℤ) ≤ (G.dist v₁ z : ℤ) - 1 := by
    have hadd := hnb.dist_eq_add_add_of_ne hG hu₁ hu₂ hadj.ne hv₁ hz
    have hd1 : G.dist v₁ u₁ = 1 := dist_eq_one_iff_adj.mpr hv₁_adj
    have hd2 : G.dist u₁ u₂ = 1 := dist_eq_one_iff_adj.mpr hadj
    obtain ⟨q, -, hq_len⟩ := (connected_induce_branchComponent G H u₂).exists_path_of_dist
      ⟨u₂, self_mem_branchComponent G H u₂⟩ ⟨z, hz⟩
    let q' : G.Walk u₂ z := q.map (Embedding.induce W₂).toHom
    have hq'_len : q'.length = G.dist u₂ z := by
      change (q.map (Embedding.induce W₂).toHom).length = G.dist u₂ z
      rw [Walk.length_map, hq_len, hnb.dist_induce_branchComponent hu₂]
    have hv₁_not : v₁ ∉ q'.support := fun hmem ↦ by
      change v₁ ∈ (q.map (Embedding.induce W₂).toHom).support at hmem
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨w, _, hw_eq⟩ := hmem
      exact Set.disjoint_left.mp hdisj hv₁ (hw_eq ▸ w.2)
    have hq'_avoid : s(v₁, u₁) ∉ q'.edges := fun he ↦
      hv₁_not (q'.fst_mem_support_of_mem_edges he)
    have hle := dist_le (Walk.cons hv₁u₂' (walkToSwapEdge q' hq'_avoid))
    simp only [Walk.length_cons, length_walkToSwapEdge] at hle
    omega
  have hcompl_bound (z : V) (hz1 : z ∉ W₁) (hz2 : z ∉ W₂) :
      G'.dist v₁ z ≤ G.dist v₂ z := by
    have hadd := hnb.dist_eq_add_of_notMem hG hu₂ hv₂ hz2
    have hd2 : G.dist v₂ u₂ = 1 := dist_eq_one_iff_adj.mpr hv₂_adj
    obtain ⟨q, hq, hlen⟩ := hG.exists_path_of_dist u₂ z
    have hv₁_not : v₁ ∉ q.support := fun hmem ↦ by
      have h1 : u₁ ∈ (q.takeUntil v₁ hmem).support := by
        have := hnb.mem_support_of_branchComponent_of_notMem hu₁ hv₁ hu₂_notW₁
          (q.takeUntil v₁ hmem).reverse
        simpa [Walk.support_reverse] using this
      have h2 : u₁ ∈ (q.dropUntil v₁ hmem).support :=
        hnb.mem_support_of_branchComponent_of_notMem hu₁ hv₁ hz1
          (q.dropUntil v₁ hmem)
      exact (q.take_spec hmem ▸ hq).ne_of_mem_support_of_append hv₁_ne_u₁.symm h1 h2 rfl
    have hq_avoid : s(v₁, u₁) ∉ q.edges := fun he ↦
      hv₁_not (q.fst_mem_support_of_mem_edges he)
    have hle := dist_le (Walk.cons hv₁u₂' (walkToSwapEdge q hq_avoid))
    simp only [Walk.length_cons, length_walkToSwapEdge] at hle
    omega
  let F₁ : Finset V := Finset.univ.filter (· ∈ W₁)
  let F₂ : Finset V := Finset.univ.filter (· ∈ W₂)
  let F₃ : Finset V := (F₁ ∪ F₂)ᶜ
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
  have hv₁_F₁ : v₁ ∈ F₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
  have hcard₁ : F₁.card = W₁.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [F₁]
  have hcard₂ : F₂.card = W₂.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [F₂]
  have hsplit :
      (∑ z : V, (G'.dist v₁ z : ℤ)) - ∑ z : V, (G.dist v₁ z : ℤ) =
        ∑ z : V, ((G'.dist v₁ z : ℤ) - (G.dist v₁ z : ℤ)) :=
    (Finset.sum_sub_distrib _ _).symm
  rw [hsplit]
  have hpart : (Finset.univ : Finset V) = (F₁ ∪ F₂) ∪ F₃ :=
    (Finset.union_compl (F₁ ∪ F₂)).symm
  conv_lhs =>
    rw [hpart, Finset.sum_union disjoint_compl_right, Finset.sum_union hF_disj]
  have hsum1 : ∑ z ∈ F₁, ((G'.dist v₁ z : ℤ) - (G.dist v₁ z : ℤ)) ≤ (W₁.ncard : ℤ) - 1 := by
    rw [← Finset.add_sum_erase F₁ _ hv₁_F₁]
    have hv₁_zero : ((G'.dist v₁ v₁ : ℤ) - (G.dist v₁ v₁ : ℤ)) = 0 := by simp
    have hrest : ∑ z ∈ F₁.erase v₁, ((G'.dist v₁ z : ℤ) - (G.dist v₁ z : ℤ)) ≤
        ∑ _ ∈ F₁.erase v₁, (1 : ℤ) :=
      Finset.sum_le_sum fun z hz ↦ by
        have := hW₁_bound z (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
        omega
    rw [Finset.sum_const, Finset.card_erase_of_mem hv₁_F₁, hcard₁, nsmul_eq_mul, mul_one] at hrest
    have hpos : 1 ≤ W₁.ncard := (Set.Nonempty.ncard_pos (Set.toFinite W₁) ⟨v₁, hv₁⟩)
    omega
  have hsum2 : ∑ z ∈ F₂, ((G'.dist v₁ z : ℤ) - (G.dist v₁ z : ℤ)) ≤ -(W₂.ncard : ℤ) := by
    have hle : ∑ z ∈ F₂, ((G'.dist v₁ z : ℤ) - (G.dist v₁ z : ℤ)) ≤ ∑ _ ∈ F₂, (-1 : ℤ) :=
      Finset.sum_le_sum fun z hz ↦ by
        have := hW₂_bound z (Finset.mem_filter.mp hz).2
        omega
    rw [Finset.sum_const, hcard₂, nsmul_eq_mul, mul_neg_one] at hle
    exact hle
  have hsum3 : ∑ z ∈ F₃, ((G'.dist v₁ z : ℤ) - (G.dist v₁ z : ℤ)) ≤
      ∑ z ∈ F₃, ((G.dist v₂ z : ℤ) - (G.dist v₁ z : ℤ)) := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    simp only [F₃, Finset.mem_compl, Finset.mem_union, not_or] at hz
    have hz1 : z ∉ W₁ := fun h ↦ hz.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hz2 : z ∉ W₂ := fun h ↦ hz.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := hcompl_bound z hz1 hz2
    omega
  linarith

/-- **Lemma.** Let `H` be a block of a sum basic equilibrium
graph `G`, and let `u₁, u₂ ∈ H` be adjacent vertices. Then `|W_H(u₁)| = 1` or `|W_H(u₂)| = 1`
(in particular, `u₁` and `u₂` cannot both be cut vertices of `G`). -/
theorem IsSumBasicEquilibrium.ncard_branchComponent_eq_one_or_of_isBlock_of_adj [Fintype V]
    (hG : IsSumBasicEquilibrium G) {H : Set V} (hH : G.IsBlock H) {u₁ u₂ : V} (hu₁ : u₁ ∈ H)
    (hu₂ : u₂ ∈ H) (hadj : G.Adj u₁ u₂) :
    (branchComponent G H u₁).ncard = 1 ∨ (branchComponent G H u₂).ncard = 1 := by
  classical
  by_contra hnot
  push Not at hnot
  have hpos1 : 1 ≤ (branchComponent G H u₁).ncard :=
    (branchComponent_nonempty G H u₁).ncard_pos (Set.toFinite _)
  have hpos2 : 1 ≤ (branchComponent G H u₂).ncard :=
    (branchComponent_nonempty G H u₂).ncard_pos (Set.toFinite _)
  have hgt1 : 1 < (branchComponent G H u₁).ncard := by omega
  have hgt2 : 1 < (branchComponent G H u₂).ncard := by omega
  obtain ⟨v₁, hv₁, hv₁_adj⟩ := exists_adj_mem_branchComponent_of_one_lt_ncard u₁ hgt1
  obtain ⟨v₂, hv₂, hv₂_adj⟩ := exists_adj_mem_branchComponent_of_one_lt_ncard u₂ hgt2
  have hu₂_notW₁ : u₂ ∉ branchComponent G H u₁ := fun h ↦
    hadj.ne' (mem_of_mem_branchComponent_of_mem hu₁ h hu₂)
  have hu₁_notW₂ : u₁ ∉ branchComponent G H u₂ := fun h ↦
    hadj.ne (mem_of_mem_branchComponent_of_mem hu₂ h hu₁)
  have hv₁_ne_u₂ : v₁ ≠ u₂ := fun h ↦ hu₂_notW₁ (h ▸ hv₁)
  have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h ↦ hu₁_notW₂ (h ▸ hv₂)
  have hconn₁ : (swapEdge G v₁ u₁ u₂).Connected :=
    connected_swapEdge_of_adj_of_ne hG.connected hadj hv₁_ne_u₂.symm
  have hconn₂ : (swapEdge G v₂ u₂ u₁).Connected :=
    connected_swapEdge_of_adj_of_ne hG.connected hadj.symm hv₂_ne_u₁.symm
  have hswap₁ := hG.sum_dist_le_swapEdge hv₁_adj hv₁_ne_u₂.symm hadj.ne' hconn₁
  have hswap₂ := hG.sum_dist_le_swapEdge hv₂_adj hv₂_ne_u₁.symm hadj.ne hconn₂
  have hb₁ := block_swap_sum_le hG.connected hH hu₁ hu₂ hadj hv₁ hv₁_adj hv₂ hv₂_adj
  have hb₂ := block_swap_sum_le hG.connected hH hu₂ hu₁ hadj.symm hv₂ hv₂_adj hv₁ hv₁_adj
  let F₁ : Finset V := Finset.univ.filter (· ∈ branchComponent G H u₁)
  let F₂ : Finset V := Finset.univ.filter (· ∈ branchComponent G H u₂)
  have hcompl_eq : (F₁ ∪ F₂)ᶜ = (F₂ ∪ F₁)ᶜ := by rw [Finset.union_comm]
  have hsum_neg :
      (∑ z ∈ (F₁ ∪ F₂)ᶜ, ((G.dist v₂ z : ℤ) - (G.dist v₁ z : ℤ))) +
        (∑ z ∈ (F₂ ∪ F₁)ᶜ, ((G.dist v₁ z : ℤ) - (G.dist v₂ z : ℤ))) = 0 := by
    rw [← hcompl_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun z _ ↦ by omega
  change _ ≤ _ + ∑ z ∈ (F₁ ∪ F₂)ᶜ, _ at hb₁
  change _ ≤ _ + ∑ z ∈ (F₂ ∪ F₁)ᶜ, _ at hb₂
  linarith

/-- **Corollary.** Every block graph that is a sum basic equilibrium has
diameter at most `2`. -/
theorem IsSumBasicEquilibrium.diam_le_two_of_isBlockGraph [Fintype V]
    (hG : IsSumBasicEquilibrium G) (hBG : IsBlockGraph G) : G.diam ≤ 2 := by
  by_contra! hlt
  have : Nontrivial V := nontrivial_of_diam_ne_zero (G := G) (by omega)
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  have hdist : 2 < G.dist x y := by omega
  obtain ⟨B, u₁, u₂, hB, hu₁B, hu₂B, hadj, hcut₁, hcut₂⟩ :=
    hBG.exists_isBlock_adj_isCutVertex_of_two_lt_dist hdist
  have h1 :=
    (IsBlock.isCutVertex_iff_one_lt_ncard_branchComponent hG.connected hB hu₁B).mp hcut₁
  have h2 :=
    (IsBlock.isCutVertex_iff_one_lt_ncard_branchComponent hG.connected hB hu₂B).mp hcut₂
  rcases hG.ncard_branchComponent_eq_one_or_of_isBlock_of_adj hB hu₁B hu₂B hadj with h | h <;>
    omega

end BlockEquilibria

section ConcreteWitnesses

/-- Helper for `5`-vertex graphs: if `u` has `totalEDist u = 6` and degree at most `2`, then any
single-edge swap at `u` keeps `totalEDist u ≥ 6`. -/
theorem totalEDist_le_swapEdge_of_card_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 5) {u v v' : V} (huv : G.Adj u v) (htot : totalEDist G u = 6)
    (hdeg : ∀ s : Finset V, (∀ z ∈ s, G.Adj u z) → s.card ≤ 2) :
    totalEDist G u ≤ totalEDist (swapEdge G u v v') u := by
  classical
  let G' := swapEdge G u v v'
  let S : Finset V := Finset.univ.erase u
  let N : Finset V := S.filter (G'.Adj u ·)
  have hS_card : S.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  have hN_card : N.card ≤ 2 := by
    have hv_in : v ∈ S.filter (G.Adj u ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv.ne', Finset.mem_univ v⟩, huv⟩
    have hsub : N.erase v' ⊆ (S.filter (G.Adj u ·)).erase v := by
      intro z hz
      rw [Finset.mem_erase, Finset.mem_filter] at hz
      have hzu : z ≠ u := (Finset.mem_erase.mp hz.2.1).1
      have hzv : z ≠ v := fun heq ↦ by
        subst heq
        rcases (swapEdge_adj.mp hz.2.2).2 with ⟨_, hne⟩ | heq
        · exact hne rfl
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hz.1 h2
          · exact hzu h2
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨hzv, hz.2.1, ?_⟩
      rcases (swapEdge_adj.mp hz.2.2).2 with ⟨hG, _⟩ | heq
      · exact hG
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (hz.1 h2).elim
        · exact (hzu h2).elim
    have h2 : (S.filter (G.Adj u ·)).card ≤ 2 :=
      hdeg _ (fun z hz ↦ (Finset.mem_filter.mp hz).2)
    have h1 : N.card ≤ (N.erase v').card + 1 := by
      by_cases hv' : v' ∈ N
      · rw [Finset.card_erase_of_mem hv']
        have : 1 ≤ N.card := Finset.card_pos.mpr ⟨v', hv'⟩
        omega
      · rw [Finset.erase_eq_of_notMem hv']
        omega
    have hcard_sub := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_in] at hcard_sub
    omega
  have hbound : (6 : ℕ∞) ≤ totalEDist G' u := by
    rw [totalEDist_eq_sum_erase]
    have hN_sub : N ⊆ S := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hN_sub]
    have hs1 : (N.card : ℕ∞) ≤ ∑ z ∈ N, G'.edist u z := by
      have : (N.card : ℕ∞) = ∑ _ ∈ N, (1 : ℕ∞) := by simp
      rw [this]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hne : u ≠ z := ((Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1).symm
      exact Order.one_le_iff_pos.mpr (G'.edist_pos_of_ne hne)
    have hs2 : ((2 : ℕ∞) * (S \ N).card) ≤ ∑ z ∈ S \ N, G'.edist u z := by
      have : ((2 : ℕ∞) * (S \ N).card) = ∑ _ ∈ S \ N, (2 : ℕ∞) := by
        simp [mul_comm]
      rw [this]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      rw [Finset.mem_sdiff] at hz
      have hne : u ≠ z := (Finset.mem_erase.mp hz.1).1.symm
      have hnadj : ¬G'.Adj u z := fun hadj ↦ hz.2 (Finset.mem_filter.mpr ⟨hz.1, hadj⟩)
      by_contra! hlt
      have hne_top : G'.edist u z ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_edist
      cases p with
      | nil => exact hne rfl
      | cons hadj q =>
        cases q with
        | nil => exact hnadj hadj
        | cons _ _ =>
          simp only [Walk.length_cons] at hp
          have h2 : (2 : ℕ∞) ≤ G'.edist u z := by rw [← hp]; norm_cast; omega
          exact hlt.not_ge h2
    have hsum_card : N.card + (S \ N).card = 4 := by
      have h := Finset.card_sdiff_of_subset hN_sub
      have : N.card ≤ S.card := Finset.card_le_card hN_sub
      omega
    have hnat : 6 ≤ N.card + 2 * (S \ N).card := by omega
    have hcast : (6 : ℕ∞) ≤ (N.card : ℕ∞) + 2 * (S \ N).card := by
      norm_cast at hnat ⊢
    exact hcast.trans ((add_le_add hs1 hs2).trans_eq (add_comm _ _))
  rwa [htot]

private lemma twoTriangleCactus_adj_iff (x y : Fin 3 ⊕ Fin 2) :
    twoTriangleCactus.Adj x y ↔ match x, y with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inl i, Sum.inr _ => i = 0
      | Sum.inr _, Sum.inl j => j = 0
      | Sum.inr a, Sum.inr b => a ≠ b := by
  rcases x with i | a <;> rcases y with j | b
  · rw [twoTriangleCactus_def, attachGraph_adj_inl_inl, cycleGraph_three_eq_top, top_adj]
  · rw [twoTriangleCactus_def, attachGraph_adj_inl_inr]
    simp
  · rw [twoTriangleCactus_def, attachGraph_adj_inr_inl]
    simp
  · rw [twoTriangleCactus_def, attachGraph_adj_inr_inr]
    fin_cases a <;> fin_cases b <;> decide

/-- `twoTriangleCactus` is a non-bipartite, multi-block block graph that is a sum basic
equilibrium of diameter `2`. -/
theorem twoTriangleCactus_witness :
    IsBlockGraph twoTriangleCactus ∧ IsSumBasicEquilibrium twoTriangleCactus ∧
      twoTriangleCactus.diam = 2 := by
  have hBG : IsBlockGraph twoTriangleCactus := isBlockGraph_twoTriangleCactus
  have hconn : twoTriangleCactus.Connected := hBG.connected
  have h_center (z : Fin 3 ⊕ Fin 2) (hz : z ≠ Sum.inl 0) :
      twoTriangleCactus.Adj (Sum.inl 0) z := by
    rw [twoTriangleCactus_adj_iff]
    rcases z with i | a
    · exact fun h ↦ hz (congrArg Sum.inl h.symm)
    · rfl
  have hEq : IsSumBasicEquilibrium twoTriangleCactus := by
    refine ⟨hconn, fun u v v' huv hv'u hv'v ↦ ?_⟩
    by_cases hu0 : u = Sum.inl 0
    · subst hu0
      have hadj' := h_center v' hv'u
      have hle : swapEdge twoTriangleCactus (Sum.inl 0) v v' ≤ twoTriangleCactus :=
        le_of_eq_of_le (swapEdge_eq_deleteEdges_of_adj hadj' hv'v) (deleteEdges_le _)
      rw [totalEDist_def, totalEDist_def]
      exact Finset.sum_le_sum fun z _ ↦ edist_anti hle
    · have hcard : Fintype.card (Fin 3 ⊕ Fin 2) = 5 := by decide
      have hdist_two (a b : Fin 3 ⊕ Fin 2) : twoTriangleCactus.edist a b ≤ 2 := by
        by_cases ha : a = Sum.inl 0
        · subst ha
          by_cases hb : b = Sum.inl 0
          · subst hb; simp
          · exact (edist_eq_one_iff_adj.mpr (h_center b hb)).le.trans (by norm_num)
        · by_cases hb : b = Sum.inl 0
          · subst hb
            exact (edist_eq_one_iff_adj.mpr (h_center a ha).symm).le.trans (by norm_num)
          · calc twoTriangleCactus.edist a b
                ≤ twoTriangleCactus.edist a (Sum.inl 0) +
                    twoTriangleCactus.edist (Sum.inl 0) b := SimpleGraph.edist_triangle
              _ ≤ 1 + 1 := add_le_add
                (edist_eq_one_iff_adj.mpr (h_center a ha).symm).le
                (edist_eq_one_iff_adj.mpr (h_center b hb)).le
              _ = 2 := by norm_num
      have hed_eq (a b : Fin 3 ⊕ Fin 2) (hne : a ≠ b) (hnadj : ¬twoTriangleCactus.Adj a b) :
          twoTriangleCactus.edist a b = 2 := by
        refine le_antisymm (hdist_two a b) ?_
        by_contra! hlt
        have hne_top : twoTriangleCactus.edist a b ≠ ⊤ := ne_top_of_lt hlt
        obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_edist
        cases p with
        | nil => exact hne rfl
        | cons hadj q =>
          cases q with
          | nil => exact hnadj hadj
          | cons _ _ =>
            simp only [Walk.length_cons] at hp
            have h2 : (2 : ℕ∞) ≤ twoTriangleCactus.edist a b := by rw [← hp]; norm_cast; omega
            exact hlt.not_ge h2
      have htot6 : totalEDist twoTriangleCactus u = 6 := by
        rw [totalEDist_def]
        rcases u with i | a
        · fin_cases i
          · exact (hu0 rfl).elim
          · change ∑ z, twoTriangleCactus.edist (Sum.inl 1) z = 6
            simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
              SimpleGraph.edist_self]
            rw [edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr (by decide)),
              edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr (by decide)),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide)]
            norm_num
          · change ∑ z, twoTriangleCactus.edist (Sum.inl 2) z = 6
            simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
              SimpleGraph.edist_self]
            rw [edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr (by decide)),
              edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr (by decide)),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide)]
            norm_num
        · fin_cases a
          · change ∑ z, twoTriangleCactus.edist (Sum.inr 0) z = 6
            simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
              SimpleGraph.edist_self]
            rw [edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr rfl),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide),
              edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr (by decide))]
            norm_num
          · change ∑ z, twoTriangleCactus.edist (Sum.inr 1) z = 6
            simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
              SimpleGraph.edist_self]
            rw [edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr rfl),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide),
              hed_eq _ _ (by simp) (by rw [twoTriangleCactus_adj_iff]; decide),
              edist_eq_one_iff_adj.mpr ((twoTriangleCactus_adj_iff _ _).mpr (by decide))]
            norm_num
      have hdeg :
          ∀ s : Finset (Fin 3 ⊕ Fin 2), (∀ z ∈ s, twoTriangleCactus.Adj u z) → s.card ≤ 2 := by
        intro s hs
        rcases u with i | a
        · fin_cases i
          · exact (hu0 rfl).elim
          · have hsub : s ⊆ {Sum.inl 0, Sum.inl 2} := fun z hz ↦ by
              have hz' := hs z hz
              rw [twoTriangleCactus_adj_iff] at hz'
              rcases z with j | b
              · fin_cases j <;> simp_all
              · simp at hz'
            exact (Finset.card_le_card hsub).trans (by decide)
          · have hsub : s ⊆ {Sum.inl 0, Sum.inl 1} := fun z hz ↦ by
              have hz' := hs z hz
              rw [twoTriangleCactus_adj_iff] at hz'
              rcases z with j | b
              · fin_cases j <;> simp_all
              · simp at hz'
            exact (Finset.card_le_card hsub).trans (by decide)
        · fin_cases a
          · have hsub : s ⊆ {Sum.inl 0, Sum.inr 1} := fun z hz ↦ by
              have hz' := hs z hz
              rw [twoTriangleCactus_adj_iff] at hz'
              rcases z with j | b
              · fin_cases j <;> simp_all
              · fin_cases b <;> simp_all
            exact (Finset.card_le_card hsub).trans (by decide)
          · have hsub : s ⊆ {Sum.inl 0, Sum.inr 0} := fun z hz ↦ by
              have hz' := hs z hz
              rw [twoTriangleCactus_adj_iff] at hz'
              rcases z with j | b
              · fin_cases j <;> simp_all
              · fin_cases b <;> simp_all
            exact (Finset.card_le_card hsub).trans (by decide)
      exact totalEDist_le_swapEdge_of_card_five twoTriangleCactus hcard huv htot6 hdeg
  refine ⟨hBG, hEq, ?_⟩
  have hle : twoTriangleCactus.diam ≤ 2 := hEq.diam_le_two_of_isBlockGraph hBG
  have hge : 2 ≤ twoTriangleCactus.diam := by
    have hne_top : twoTriangleCactus.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    have h2 : 2 ≤ twoTriangleCactus.dist (Sum.inl 1) (Sum.inr 0) := by
      by_contra! hlt
      obtain ⟨p, -, hlen⟩ := hconn.exists_path_of_dist (Sum.inl 1) (Sum.inr 0)
      cases p with
      | @cons _ y _ hadj q =>
        cases q with
        | nil =>
          rw [twoTriangleCactus_adj_iff] at hadj
          simp at hadj
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
    exact h2.trans (twoTriangleCactus.dist_le_diam hne_top)
  omega

end ConcreteWitnesses

end Papers.arxiv_2304_12795
