module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.Basic
public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian

import Papers.arxiv_2303_02548.WalkLifting

/-!
# Ore and Dirac Theorems for Dynamic Cycles and Simple-Graph Hamiltonian Connectedness

This module formalizes Ore's Hamiltonian-connected theorem on finite simple graphs, shared
cycle-closing and `walkUp`/`walkDown` helpers, and part (a) of the dynamic Ore theorem for
spanning dynamic $H$-cycles with at most one parallel-edge change. Part (b) (spanning $H$-cycles
with `0` changes) lives in `Papers/arxiv_2303_02548/DynamicOreCycles.lean`, while spanning
$H$-path theorems and Dirac corollaries live in `Papers/arxiv_2303_02548/DynamicOrePaths.lean`.

## Main declarations

* `exists_isHamiltonian_walk_between_of_ore`: Ore's Hamiltonian-connectedness theorem on finite
  simple graphs (`Fintype.card V + 1 ≤ S.degree u + S.degree v`).
* `hamiltonianDynamicCycle_of_ore_adjDynamic`,
  `hamiltonianDynamicCycle_of_ore_loopless_completeMultipartite`: Ore's theorem for spanning
  dynamic $H$-cycles with at most one parallel-edge change.

## Source correspondence

Corresponds to Ore's Hamiltonian-connectedness theorem and Section 3 Theorem 9(a)
(`main.tex:283-286`).

## Formalization Notes

See `README.md#formalization-notes` for the distinction between `IsDynamicEdgeSet` and the
repaired `IsAdjDynamicEdgeSet` predicate outside loopless complete multipartite color graphs `H`.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section RangeWalkHelpers

private lemma isChain_map_range' {V : Type*} {S : SimpleGraph V} (f : ℕ → V) :
    ∀ (s len : ℕ), (∀ t : ℕ, s ≤ t → t + 1 < s + len → S.Adj (f t) (f (t + 1))) →
      ((List.range' s len).map f).IsChain S.Adj
  | _, 0, _ => by simp
  | _, 1, _ => by simp
  | s, len + 2, h => by
    simp only [List.range'_succ, List.map_cons]
    refine List.IsChain.cons_cons (h s (le_refl s) (by omega))
      (isChain_map_range' f (s + 1) (len + 1) fun t ht1 ht2 ↦
        h t (by omega) (by omega))

private lemma isChain_reverse_adj {V : Type*} {S : SimpleGraph V} {l : List V}
    (hl : l.IsChain S.Adj) : l.reverse.IsChain S.Adj := by
  rw [List.isChain_reverse]
  exact hl.imp fun _ _ hadj ↦ hadj.symm

private lemma range'_head? {s len : ℕ} (hlen : 0 < len) :
    (List.range' s len).head? = some s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  rw [List.range'_succ, List.head?_cons]

private lemma range'_getLast? {s len : ℕ} (hlen : 0 < len) :
    (List.range' s len).getLast? = some (s + len - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  simp [List.getLast?_range']

private lemma reverse_range'_head? {s len : ℕ} (hlen : 0 < len) :
    (List.range' s len).reverse.head? = some (s + len - 1) := by
  rw [List.head?_reverse, range'_getLast? hlen]

private lemma reverse_range'_getLast? {s len : ℕ} (hlen : 0 < len) :
    (List.range' s len).reverse.getLast? = some s := by
  rw [List.getLast?_reverse, range'_head? hlen]

private lemma isChain_append_of_rel {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hrel : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) :
    (l₁ ++ l₂).IsChain R :=
  List.isChain_append.mpr ⟨h₁, h₂, hrel⟩

end RangeWalkHelpers

section SimpleGraphHamiltonianConnected

private lemma exists_walk_top_support_eq {V : Type*} (u v : V) (L : List V)
    (hnd : (u :: (L ++ [v])).Nodup) :
    ∃ p : (⊤ : SimpleGraph V).Walk u v, p.support = u :: (L ++ [v]) := by
  induction L generalizing u with
  | nil =>
    have huv : u ≠ v := by simpa using hnd
    exact ⟨.cons ((SimpleGraph.top_adj u v).mpr huv) .nil, rfl⟩
  | cons a L ih =>
    rw [List.cons_append, List.nodup_cons] at hnd
    have hua : u ≠ a := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
    obtain ⟨p, hp⟩ := ih a hnd.2
    exact ⟨.cons ((SimpleGraph.top_adj u a).mpr hua) p, by simp [hp]⟩

private lemma exists_isHamiltonian_walk_between_of_eq_top {V : Type*} [Finite V]
    [DecidableEq V] {S : SimpleGraph V} (htop : S = ⊤) {x y : V} (hxy : x ≠ y) :
    ∃ p : S.Walk x y, p.IsHamiltonian := by
  have : Fintype V := Fintype.ofFinite V
  subst htop
  let L : List V := ((Finset.univ.erase x).erase y).toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hxL : x ∉ L := by simp [L]
  have hyL : y ∉ L := by simp [L]
  have hnd : (x :: (L ++ [y])).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, List.Nodup.append hL_nd (List.nodup_singleton y) ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hmem
      exact hmem.elim hxL hxy
    · intro z hz1 hz2
      rw [List.mem_singleton] at hz2
      exact hyL (hz2 ▸ hz1)
  obtain ⟨p, hp_supp⟩ := exists_walk_top_support_eq x y L hnd
  refine ⟨p, (SimpleGraph.Walk.IsPath.mk' (hp_supp ▸ hnd)).isHamiltonian_of_mem fun z ↦ ?_⟩
  rw [hp_supp]
  by_cases hzx : z = x
  · simp [hzx]
  · by_cases hzy : z = y
    · simp [hzy]
    · right
      exact List.mem_append_left _ (by simp [L, hzx, hzy])

private lemma edges_subset_of_notMem_edge {V : Type*} {S : SimpleGraph V} {a b x y : V}
    (p : (S ⊔ SimpleGraph.edge a b).Walk x y) (he : s(a, b) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ S.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hsup
    rcases hsup with huv | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact huv
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep
      exact (he hep).elim

private lemma exists_getVert_edge_eq_of_mem_edges {V : Type*} {S : SimpleGraph V} :
    ∀ {x y : V} (p : S.Walk x y) {e : Sym2 V}, e ∈ p.edges →
      ∃ k : ℕ, k < p.length ∧ s(p.getVert k, p.getVert (k + 1)) = e
  | _, _, .nil, _, he => by simp at he
  | u, _, .cons (v := w) h q, e, he => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, heq⟩ := exists_getVert_edge_eq_of_mem_edges q hq
      exact ⟨k + 1, by simp [hk], by simpa using heq⟩

private lemma isHamiltonian_walk_between_of_sup_edge_walk {V : Type*} [Fintype V]
    [DecidableEq V] {S : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ S.Adj u v →
      Fintype.card V + 1 ≤ (S.neighborSet u).ncard + (S.neighborSet v).ncard)
    {a b x y : V} (hnot : ¬ S.Adj a b)
    (p : (S ⊔ SimpleGraph.edge a b).Walk x y) (hp : p.IsHamiltonian)
    (he : s(a, b) ∈ p.edges) :
    ∃ q : S.Walk x y, q.IsHamiltonian := by
  classical
  let n : ℕ := Fintype.card V
  let S' := S ⊔ SimpleGraph.edge a b
  have hp_path : p.IsPath := hp.isPath
  have hp_len : p.length = n - 1 := hp.length_eq
  obtain ⟨k, hk_lt, hk_edge⟩ := exists_getVert_edge_eq_of_mem_edges p he
  let v : ℕ → V := p.getVert
  have hv_inj : Set.InjOn v {j | j ≤ n - 1} := by
    simpa [hp_len, v] using hp_path.getVert_injOn
  have hv_adj : ∀ t : ℕ, t < n - 1 → t ≠ k → S.Adj (v t) (v (t + 1)) := by
    intro t ht htk
    have hS' : S'.Adj (v t) (v (t + 1)) := p.adj_getVert_succ (by omega)
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hS'
    rcases hS' with hS | ⟨hmk, _⟩
    · exact hS
    · exfalso
      have hsym : s(v t, v (t + 1)) = s(v k, v (k + 1)) :=
        (Sym2.eq_iff.mpr hmk).trans hk_edge.symm
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact htk (hv_inj (by dsimp; omega) (by dsimp; omega) h1)
      · have ht1 : t + 1 = k := hv_inj (by dsimp; omega) (by dsimp; omega) h2
        have hk1 : t = k + 1 := hv_inj (by dsimp; omega) (by dsimp; omega) h1
        omega
  have hv_all : ∀ w : V, ∃ j : Fin n, v j.1 = w := by
    intro w
    obtain ⟨j, hj_eq, hj_le⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    exact ⟨⟨j, by omega⟩, hj_eq⟩
  let kfin : Fin (n - 1) := ⟨k, by omega⟩
  let A : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ S.Adj (v k) (v i.1)
  let B : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ S.Adj (v (k + 1)) (v (i.1 + 1))
  have hA_card : (S.neighborSet (v k)).ncard - 1 ≤ A.card := by
    rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : S.neighborFinset (v k) ⊆ insert (v (n - 1)) (A.image fun i ↦ v i.1) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨j, rfl⟩ := hv_all w
      rcases Nat.lt_or_eq_of_le (by omega : j.1 ≤ n - 1) with hlt | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨j.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      · rw [heq]
        exact Finset.mem_insert_self _ _
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have himg : (A.image fun i : Fin (n - 1) ↦ v i.1).card ≤ A.card := Finset.card_image_le
    omega
  have hB_card : (S.neighborSet (v (k + 1))).ncard - 1 ≤ B.card := by
    rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : S.neighborFinset (v (k + 1)) ⊆
        insert (v 0) (B.image fun i ↦ v (i.1 + 1)) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨j, rfl⟩ := hv_all w
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [hj0]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
        · simpa [Nat.sub_add_cancel hjpos] using hw
        · simp [Nat.sub_add_cancel hjpos]
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have himg : (B.image fun i : Fin (n - 1) ↦ v (i.1 + 1)).card ≤ B.card :=
      Finset.card_image_le
    omega
  have hk_not_A : kfin ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, kfin]
    exact S.irrefl
  have hk_not_B : kfin ∉ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, kfin]
    exact S.irrefl
  have hunion_sub : A ∪ B ⊆ Finset.univ.erase kfin := by
    intro i hi
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact (Finset.mem_union.mp hi).elim hk_not_A hk_not_B
  have hunion_card : (A ∪ B).card ≤ n - 2 := by
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ kfin), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hv_k_ne : v k ≠ v (k + 1) := hv_inj.ne (by dsimp; omega) (by dsimp; omega) (by omega)
  have hv_k_not : ¬ S.Adj (v k) (v (k + 1)) := by
    intro hadj
    change S.Adj (p.getVert k) (p.getVert (k + 1)) at hadj
    rcases Sym2.eq_iff.mp hk_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hadj; exact hnot hadj
    · rw [h1, h2] at hadj; exact hnot hadj.symm
  have hore_k : n + 1 ≤ (S.neighborSet (v k)).ncard + (S.neighborSet (v (k + 1))).ncard :=
    hore hv_k_ne hv_k_not
  have hn3 : 3 ≤ n := hn
  have hinter_pos : 0 < (A ∩ B).card := by
    have hsum := Finset.card_union_add_card_inter A B
    omega
  obtain ⟨ifin, hifin⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hifin
  let i : ℕ := ifin.1
  have hi_lt : i < n - 1 := ifin.2
  have hi_adjA : S.Adj (v k) (v i) := hifin.1.2
  have hi_adjB : S.Adj (v (k + 1)) (v (i + 1)) := hifin.2.2
  have hi_ne_k : i ≠ k := fun h ↦ hk_not_A (by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [← h] at hi_adjA)
  have buildSplitPath : ∀ (a' b' : ℕ), a' < b' → b' < n - 1 → (k = a' ∨ k = b') →
      S.Adj (v a') (v b') → S.Adj (v (a' + 1)) (v (b' + 1)) →
      ∃ q : S.Walk x y, q.IsHamiltonian := by
    intro a' b' hab_lt hb_lt hkab hadj1 hadj2
    let L1 := List.range' 0 (a' + 1)
    let L2 := (List.range' (a' + 1) (b' - a')).reverse
    let L3 := List.range' (b' + 1) (n - 1 - b')
    let L := L1 ++ L2 ++ L3
    have hperm : L.Perm (List.range n) := by
      have h1 : L.Perm (L1 ++ List.range' (a' + 1) (b' - a') ++ L3) :=
        ((List.Perm.refl L1).append (List.reverse_perm (l := _))).append (List.Perm.refl L3)
      refine h1.trans ?_
      have h12 : L1 ++ List.range' (a' + 1) (b' - a') = List.range' 0 (b' + 1) := by
        dsimp only [L1]
        have hstep := List.range'_append (s := 0) (m := a' + 1) (n := b' - a') (step := 1)
        simp only [Nat.one_mul, Nat.zero_add] at hstep
        rw [hstep, show a' + 1 + (b' - a') = b' + 1 by omega]
      have h123 : List.range' 0 (b' + 1) ++ L3 = List.range' 0 n := by
        dsimp only [L3]
        have hstep := List.range'_append (s := 0) (m := b' + 1) (n := n - 1 - b') (step := 1)
        simp only [Nat.one_mul, Nat.zero_add] at hstep
        rw [hstep, show b' + 1 + (n - 1 - b') = n by omega]
      rw [h12, h123, List.range_eq_range']
    have hL_ne : L.map v ≠ [] := by
      intro h
      have hl : (L.map v).length = ([].length : ℕ) := congrArg List.length h
      rw [List.length_map, hperm.length_eq, List.length_range, List.length_nil] at hl
      omega
    have hL1_ne : L1 ≠ [] := List.ne_nil_of_length_pos (by simp [L1])
    have hL2_ne : L2 ≠ [] := List.ne_nil_of_length_pos (by simp [L2]; omega)
    have hL3_ne : L3 ≠ [] := List.ne_nil_of_length_pos (by simp [L3]; omega)
    have hhead : L.head? = some 0 := by
      dsimp only [L]
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hL1_ne]
      exact range'_head? (by omega)
    have hlast : L.getLast? = some (n - 1) := by
      dsimp only [L]
      rw [List.getLast?_append_of_ne_nil _ hL3_ne, range'_getLast? (by omega)]
      congr 2
      omega
    have hhead_v : (L.map v).head hL_ne = x := by
      have h1 : (L.map v).head? = some x := by
        rw [List.head?_map, hhead]
        change some (p.getVert 0) = some x
        simp
      exact Option.some.inj ((List.head?_eq_some_head hL_ne).symm.trans h1)
    have hlast_v : (L.map v).getLast hL_ne = y := by
      have h1 : (L.map v).getLast? = some y := by
        rw [List.getLast?_map, hlast]
        change some (p.getVert (n - 1)) = some y
        rw [← hp_len, SimpleGraph.Walk.getVert_length]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hL_ne).symm.trans h1)
    have hch1 : (L1.map v).IsChain S.Adj :=
      isChain_map_range' v 0 (a' + 1) fun t _ ht ↦ hv_adj t (by omega) (by omega)
    have hch2 : (L2.map v).IsChain S.Adj := by
      dsimp only [L2]
      rw [List.map_reverse]
      exact isChain_reverse_adj
        (isChain_map_range' v (a' + 1) (b' - a') fun t ht1 ht2 ↦ hv_adj t (by omega) (by omega))
    have hch3 : (L3.map v).IsChain S.Adj :=
      isChain_map_range' v (b' + 1) (n - 1 - b') fun t ht1 ht2 ↦ hv_adj t (by omega) (by omega)
    have hch12 : ((L1 ++ L2).map v).IsChain S.Adj := by
      rw [List.map_append]
      refine isChain_append_of_rel hch1 hch2 fun u₁ hu₁ u₂ hu₂ ↦ ?_
      rw [List.getLast?_map, range'_getLast? (by omega)] at hu₁
      dsimp only [L2] at hu₂
      rw [List.head?_map, reverse_range'_head? (by omega)] at hu₂
      simp only [Option.mem_def, Option.map_some, Option.some.injEq] at hu₁ hu₂
      rw [← hu₁, ← hu₂, show 0 + (a' + 1) - 1 = a' by omega,
        show a' + 1 + (b' - a') - 1 = b' by omega]
      exact hadj1
    have hch : (L.map v).IsChain S.Adj := by
      dsimp only [L]
      rw [List.map_append]
      refine isChain_append_of_rel hch12 hch3 fun u₁ hu₁ u₂ hu₂ ↦ ?_
      rw [List.map_append, List.getLast?_append_of_ne_nil _ (by simp [hL2_ne]),
        List.getLast?_map] at hu₁
      dsimp only [L2] at hu₁
      rw [reverse_range'_getLast? (by omega)] at hu₁
      rw [List.head?_map] at hu₂
      dsimp only [L3] at hu₂
      rw [range'_head? (by omega)] at hu₂
      simp only [Option.mem_def, Option.map_some, Option.some.injEq] at hu₁ hu₂
      rw [← hu₁, ← hu₂]
      exact hadj2
    let q0 := SimpleGraph.Walk.ofSupport (L.map v) hL_ne hch
    let q : S.Walk x y := q0.copy hhead_v hlast_v
    refine ⟨q, (SimpleGraph.Walk.IsPath.mk' ?_).isHamiltonian_of_mem fun w ↦ ?_⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
      exact (hperm.nodup_iff.mpr List.nodup_range).map_on fun u₁ hu₁ u₂ hu₂ heq ↦
        hv_inj (by dsimp; have := hperm.mem_iff.mp hu₁; rw [List.mem_range] at this; omega)
          (by dsimp; have := hperm.mem_iff.mp hu₂; rw [List.mem_range] at this; omega) heq
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport, List.mem_map]
      obtain ⟨j, rfl⟩ := hv_all w
      exact ⟨j.1, hperm.mem_iff.mpr (List.mem_range.mpr j.isLt), rfl⟩
  rcases Nat.lt_or_gt_of_ne hi_ne_k with hik | hki
  · exact buildSplitPath i k hik (by omega) (.inr rfl) hi_adjA.symm hi_adjB.symm
  · exact buildSplitPath k i hki hi_lt (.inl rfl) hi_adjA hi_adjB

private lemma exists_isHamiltonian_walk_between_of_ore_aux {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    ∀ (k : ℕ) (S : SimpleGraph V),
      (⊤ : SimpleGraph V).edgeSet.ncard - S.edgeSet.ncard ≤ k →
      (∀ ⦃u v : V⦄, u ≠ v → ¬ S.Adj u v →
        Fintype.card V + 1 ≤ (S.neighborSet u).ncard + (S.neighborSet v).ncard) →
      ∀ ⦃x y : V⦄, x ≠ y → ∃ p : S.Walk x y, p.IsHamiltonian
  | 0, S, hk, _, x, y, hxy => by
    have hsub : S.edgeSet ⊆ (⊤ : SimpleGraph V).edgeSet := SimpleGraph.edgeSet_mono le_top
    have hle : (⊤ : SimpleGraph V).edgeSet.ncard ≤ S.edgeSet.ncard := by omega
    have htop : S = ⊤ :=
      SimpleGraph.edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub hle)
    exact exists_isHamiltonian_walk_between_of_eq_top htop hxy
  | k + 1, S, hk, hore, x, y, hxy => by
    by_cases htop : S = ⊤
    · exact exists_isHamiltonian_walk_between_of_eq_top htop hxy
    · obtain ⟨a, b, hab, hnot⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp htop
      let S' := S ⊔ SimpleGraph.edge a b
      have hlt : S.edgeSet.ncard < S'.edgeSet.ncard :=
        Set.ncard_lt_ncard (SimpleGraph.edgeSet_ssubset_edgeSet.mpr (S.lt_sup_edge a b hab hnot))
      have hle_top : S'.edgeSet.ncard ≤ (⊤ : SimpleGraph V).edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top)
      have hk' : (⊤ : SimpleGraph V).edgeSet.ncard - S'.edgeSet.ncard ≤ k :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (Nat.sub_lt_sub_left (lt_of_lt_of_le hlt hle_top) hlt) hk)
      have hore' : ∀ ⦃u v : V⦄, u ≠ v → ¬ S'.Adj u v →
          Fintype.card V + 1 ≤ (S'.neighborSet u).ncard + (S'.neighborSet v).ncard := by
        intro u v huv hnot'
        have h1 : (S.neighborSet u).ncard ≤ (S'.neighborSet u).ncard :=
          Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (le_sup_left : S ≤ S') u)
        have h2 : (S.neighborSet v).ncard ≤ (S'.neighborSet v).ncard :=
          Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (le_sup_left : S ≤ S') v)
        have hS := hore huv fun h ↦ hnot' ((le_sup_left : S ≤ S') h)
        omega
      obtain ⟨p, hp⟩ := exists_isHamiltonian_walk_between_of_ore_aux hn k S' hk' hore' hxy
      by_cases he : s(a, b) ∈ p.edges
      · exact isHamiltonian_walk_between_of_sup_edge_walk hn hore hnot p hp he
      · exact ⟨p.transfer S (edges_subset_of_notMem_edge p he), hp.transfer _⟩

/-- **Ore's Hamiltonian-connectedness theorem**: if `2 ≤ Fintype.card V` and every pair of
distinct non-adjacent vertices has degree sum at least `Fintype.card V + 1`, then any two distinct
vertices are joined by a Hamiltonian path. -/
theorem exists_isHamiltonian_walk_between_of_ore {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} [DecidableRel S.Adj] (hn : 2 ≤ Fintype.card V)
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ S.Adj u v →
      Fintype.card V + 1 ≤ S.degree u + S.degree v)
    {x y : V} (hxy : x ≠ y) : ∃ p : S.Walk x y, p.IsHamiltonian := by
  classical
  rcases hn.eq_or_lt with h2 | h3
  · have hadj : S.Adj x y := by
      by_contra hnot
      have hdeg_le : ∀ z : V, S.degree z ≤ 1 := fun z ↦ by
        have := S.degree_lt_card_verts z
        omega
      have := hore hxy hnot
      have := hdeg_le x
      have := hdeg_le y
      omega
    refine ⟨.cons hadj .nil,
      (SimpleGraph.Walk.IsPath.mk' (by simp [hxy])).isHamiltonian_of_mem fun z ↦ ?_⟩
    have huniv : ({x, y} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hxy, ← h2]
    have hz : z ∈ ({x, y} : Finset V) := huniv ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  · have hore' : ∀ ⦃u v : V⦄, u ≠ v → ¬ S.Adj u v →
        Fintype.card V + 1 ≤ (S.neighborSet u).ncard + (S.neighborSet v).ncard := by
      intro u v huv hnot
      rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
      exact hore huv hnot
    exact exists_isHamiltonian_walk_between_of_ore_aux h3 _ S le_rfl hore' hxy

end SimpleGraphHamiltonianConnected

section SharedGraphHelpers

lemma isCompleteMultipartite_of_forall_kPartite {V E C : Type*} {G : Graph V E}
    {H : LoopedGraph C} {c : E(G) → C}
    (hpart : ∀ w ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c w) k) :
    ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite := fun w hw ↦
  let ⟨_, _, hk⟩ := hpart w hw
  hk.isCompleteMultipartite

lemma ncard_vertexSet_eq_fintypeCard {V E : Type*} (G : Graph V E) [Fintype V(G)] :
    V(G).ncard = Fintype.card V(G) := by
  have h1 : V(G).ncard = (Set.univ : Set V(G)).ncard := by
    refine (Set.ncard_congr (fun x hx ↦ ⟨x, hx⟩) (fun _ _ ↦ Set.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x _ ↦ ⟨x.1, x.2, rfl⟩)).symm.symm
  rw [h1, Set.ncard_univ, Nat.card_eq_fintype_card]

lemma two_le_card_of_kPartite {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) (hV : V(G).Nonempty) [Fintype V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k) :
    2 ≤ Fintype.card V(G) := by
  obtain ⟨u₀, hu₀⟩ := hV
  obtain ⟨k, hk, P, hsurj, -⟩ := hpart u₀ hu₀
  obtain ⟨e₀, -⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨v₀, hv₀_link⟩ := e₀.2
  have hv₀_ne : u₀ ≠ v₀ := hv₀_link.ne
  have hv₀_mem : v₀ ∈ V(G) := hv₀_link.right_mem
  have h1 : 1 < Fintype.card V(G) :=
    Fintype.one_lt_card_iff.mpr
      ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀_mem⟩, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩
  omega

private lemma edgesAttach_ne_nil_of_pos {V E : Type*} {G : Graph V E}
    {u v : V} {p : G.Walk u v} (hp : 0 < p.length) : p.edgesAttach ≠ [] := by
  cases p with
  | nil => simp at hp
  | cons _ _ _ => simp [Graph.Walk.edgesAttach_cons]

private lemma head?_edgesAttach_of_pos {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
      ∃ e : E(G), p.edgesAttach.head? = some e ∧ G.Inc e.1 u
  | _, _, .nil, hp => by simp at hp
  | _, _, .cons e h _, _ => ⟨⟨e, h.edge_mem⟩, by simp [Graph.Walk.edgesAttach_cons], h.inc_left⟩

private lemma getLast?_edgesAttach_of_pos {V E : Type*} {G : Graph V E} :
    ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
      ∃ e : E(G), p.edgesAttach.getLast? = some e ∧ G.Inc e.1 v
  | _, _, .nil, hp => by simp at hp
  | _, _, .cons e h .nil, _ =>
    ⟨⟨e, h.edge_mem⟩, by simp [Graph.Walk.edgesAttach_cons], h.inc_right⟩
  | _, v, .cons e h (.cons e' h' p'), _ => by
    obtain ⟨el, hlast, hinc⟩ := getLast?_edgesAttach_of_pos (.cons e' h' p') (by simp)
    refine ⟨el, ?_, hinc⟩
    rw [Graph.Walk.edgesAttach_cons, List.getLast?_cons, hlast]
    rfl

lemma two_vertex_hCycle_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) [Fintype V(G)] (h2 : Fintype.card V(G) = 2)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v) :
    ∃ (u : V) (C : G.Walk u u), isHCycle C H c ∧ ∀ z ∈ V(G), z ∈ C.support := by
  classical
  have h1 : 1 < Fintype.card V(G) := by omega
  obtain ⟨u₀, v₀, huv_ne⟩ := Fintype.one_lt_card_iff.mp h1
  have huv_val : u₀.1 ≠ v₀.1 := fun h ↦ huv_ne (Subtype.ext h)
  have huniv : ({u₀, v₀} : Finset V(G)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair huv_ne, h2]
  have hadj : (adjDynamicGraph G H c).Adj u₀ v₀ := by
    by_contra hnot
    have hnot_dyn : ¬ IsAdjDynamicEdgeSet G H c u₀.1 v₀.1 := fun hd ↦
      hnot ((adjDynamicGraph_adj G H c u₀ v₀).mpr ⟨huv_ne, hd⟩)
    have hdeg_u : adjDynamicDegree G H c u₀.1 = 0 := by
      rw [← degree_adjDynamicGraph G H c u₀, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw_mem : w ∈ ({u₀, v₀} : Finset V(G)) := huniv ▸ Finset.mem_univ w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with hwu | hwv
      · rw [hwu] at hw
        exact (adjDynamicGraph G H c).loopless.irrefl u₀ hw
      · rw [hwv] at hw
        exact hnot hw
    have hdeg_v : adjDynamicDegree G H c v₀.1 = 0 := by
      rw [← degree_adjDynamicGraph G H c v₀, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw_mem : w ∈ ({u₀, v₀} : Finset V(G)) := huniv ▸ Finset.mem_univ w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with hwu | hwv
      · rw [hwu] at hw
        exact hnot hw.symm
      · rw [hwv] at hw
        exact (adjDynamicGraph G H c).loopless.irrefl v₀ hw
    have hsum := hore u₀.1 u₀.2 v₀.1 v₀.2 huv_val hnot_dyn
    rw [ncard_vertexSet_eq_fintypeCard G, h2, hdeg_u, hdeg_v] at hsum
    omega
  obtain ⟨e₀, e₁, he₀₁_ne, he₀, he₁, hadj₀₁⟩ :=
    ((adjDynamicGraph_adj G H c u₀ v₀).mp hadj).2
  let C : G.Walk u₀.1 u₀.1 := .cons e₀.1 he₀ (.cons e₁.1 he₁.symm .nil)
  have hC_ne : C ≠ .nil := by
    intro h
    have hl := congrArg Graph.Walk.length h
    simp [C] at hl
  have hC_edges : C.edges = [e₀.1, e₁.1] := by simp [C]
  have hC_nd_edges : C.edges.Nodup := by
    rw [hC_edges]
    simp [Subtype.val_injective.ne he₀₁_ne]
  have hC_nd_tail : C.support.tail.Nodup := by
    simp [C, huv_val.symm]
  have hC_hwalk : isHWalk C H c := by
    simp [C, isHWalk_cons, hadj₀₁]
  have hC_closed : isClosedHWalk C H c := by
    refine ⟨hC_ne, hC_hwalk, fun a ha b hb ↦ ?_⟩
    simp only [C, Graph.Walk.edgesAttach_cons, Graph.Walk.edgesAttach_nil,
      List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
    simp only [C, Graph.Walk.edgesAttach_cons, List.head?_cons,
      Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    exact H.adj_symm (by simpa using hadj₀₁)
  refine ⟨u₀.1, C,
    ⟨(Graph.Walk.isCycle_def C).mpr ⟨hC_ne, hC_nd_edges, hC_nd_tail⟩, hC_closed⟩, ?_⟩
  intro z hz
  have hmem : (⟨z, hz⟩ : V(G)) ∈ ({u₀, v₀} : Finset V(G)) := huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
  rcases hmem with rfl | rfl <;> simp [C]

end SharedGraphHelpers

section DynamicOrePartA

/-- **Dynamic Ore theorem (Theorem 9(a), `main.tex:283-286`) under `IsAdjDynamicEdgeSet`**: if
`G` is finite, nonempty, every `auxGraph G H c u` is complete `k_u`-partite (`2 ≤ k_u`), and every
pair of distinct vertices not joined by an adjacent-dynamic edge set satisfies
`V(G).ncard ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v`, then `G` admits a spanning
dynamic `H`-cycle with at most one parallel-edge change. -/
theorem hamiltonianDynamicCycle_of_ore_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ W.IsSpanning := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have hcard2 := two_le_card_of_kPartite G H c hV hpart
  rcases hcard2.eq_or_lt with h2 | h3
  · obtain ⟨u, C, hC, hC_span⟩ := two_vertex_hCycle_adjDynamic G H c h2.symm hore
    obtain ⟨hW_cyc, hW_ch⟩ := isHCycle_to_dynamic hC
    refine ⟨u, DynamicWalk.ofWalk C, hW_cyc, by omega, ?_⟩
    rw [DynamicWalk.isSpanning_def]
    intro z hz
    simpa using hC_span z hz
  · let S := adjDynamicGraph G H c
    have hS_ore : ∀ ⦃u v : V(G)⦄, u ≠ v → ¬ S.Adj u v →
        Fintype.card V(G) ≤ S.degree u + S.degree v := by
      intro u v huv hnot
      have hnot_dyn : ¬ IsAdjDynamicEdgeSet G H c u.1 v.1 := fun hd ↦
        hnot ((adjDynamicGraph_adj G H c u v).mpr ⟨huv, hd⟩)
      rw [degree_adjDynamicGraph G H c u, degree_adjDynamicGraph G H c v,
        ← ncard_vertexSet_eq_fintypeCard G]
      exact hore u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h)) hnot_dyn
    have hS_ham : S.IsHamiltonian := SimpleGraph.isHamiltonian_of_ore h3 hS_ore
    obtain ⟨u₀, hu₀⟩ := hV
    have : Nontrivial V(G) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C, hC⟩ := hS_ham.exists_isHamiltonianCycle ⟨u₀, hu₀⟩
    have hC_pos : 0 < C.length := by
      rw [hC.length_eq]
      omega
    let v := C.penultimate
    have hv_adj : S.Adj v ⟨u₀, hu₀⟩ := C.adj_penultimate hC.not_nil
    have huv : IsAdjDynamicEdgeSet G H c u₀ v.1 :=
      ((adjDynamicGraph_adj G H c v ⟨u₀, hu₀⟩).mp hv_adj).2.symm
    let T := C.dropLast
    have hT_path : T.IsPath := hC.isCycle.isPath_dropLast
    have hT_ham : T.IsHamiltonian := hC.isHamiltonian_dropLast
    have hcm := isCompleteMultipartite_of_forall_kPartite hpart
    obtain ⟨W, hW_cyc, hW_ch, -, hW_supp⟩ :=
      exists_dynamicHCycle_of_path_adjDynamic G H c hcm hT_path huv
    refine ⟨u₀, W, hW_cyc, hW_ch, ?_⟩
    rw [DynamicWalk.isSpanning_def]
    intro z hz
    rw [hW_supp, List.mem_map]
    exact ⟨⟨z, hz⟩, List.mem_append_left _ (hT_ham.mem_support ⟨z, hz⟩), rfl⟩

/-- **Verbatim Dynamic Ore theorem (Theorem 9(a), `main.tex:283-286`)** when `H` is loopless and
complete multipartite, phrased directly in terms of `IsDynamicEdgeSet` and `dynamicDegree`. -/
theorem hamiltonianDynamicCycle_of_ore_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsDynamicEdgeSet G H c u v →
      V(G).ncard ≤ dynamicDegree G H c u + dynamicDegree G H c v) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ W.IsSpanning := by
  have hore' : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v := by
    intro u hu v hv huv hnot
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u,
      ← dynamicDegree_eq_adjDynamicDegree H hloop hcm c v]
    rw [← isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite H hloop hcm]
      at hnot
    exact hore u hu v hv huv hnot
  exact hamiltonianDynamicCycle_of_ore_adjDynamic G H c hV hpart hore'

end DynamicOrePartA

section CycleWalkHelpers

lemma fin_ofNat_add_one {n : ℕ} [NeZero n] (a : Fin n) (d : ℕ) :
    (a + 1) + Fin.ofNat n d = a + Fin.ofNat n (d + 1) := by
  have h1 : Fin.ofNat n 1 + Fin.ofNat n d = Fin.ofNat n (d + 1) := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm 1 d]
  have hone : (1 : Fin n) = Fin.ofNat n 1 := rfl
  rw [hone, add_assoc, h1]

/-- Walk advancing `d` steps forward along a cyclic enumeration `v : Fin n ≃ W` starting from
`v a`. -/
@[expose] def walkUp {W : Type*} {S : SimpleGraph W} {n : ℕ} [NeZero n]
    (v : Fin n ≃ W) (hc : ∀ i : Fin n, S.Adj (v i) (v (i + 1))) (a : Fin n) :
    (d : ℕ) → S.Walk (v a) (v (a + Fin.ofNat n d))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | d + 1 => SimpleGraph.Walk.cons (hc a)
      ((walkUp v hc (a + 1) d).copy rfl (by rw [fin_ofNat_add_one]))

lemma mem_support_walkUp {W : Type*} {S : SimpleGraph W} {n : ℕ} [NeZero n]
    (v : Fin n ≃ W) (hc : ∀ i : Fin n, S.Adj (v i) (v (i + 1))) (a : Fin n) (d : ℕ)
    (w : W) :
    w ∈ (walkUp v hc a d).support ↔ ∃ t : ℕ, t ≤ d ∧ w = v (a + Fin.ofNat n t) := by
  induction d generalizing a with
  | zero =>
    simp only [walkUp, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton, Nat.le_zero]
    constructor
    · intro h
      exact ⟨0, rfl, by simpa using h⟩
    · rintro ⟨t, rfl, h⟩
      simpa using h
  | succ d ih =>
    simp only [walkUp, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons, ih (a + 1)]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · exact ⟨t + 1, by omega, by rw [fin_ofNat_add_one]⟩
    · rintro ⟨t, ht, rfl⟩
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · left; simp
      · right
        refine ⟨t - 1, by omega, ?_⟩
        rw [fin_ofNat_add_one, Nat.sub_add_cancel htpos]

lemma isPath_walkUp {W : Type*} {S : SimpleGraph W} {n : ℕ} [NeZero n]
    (v : Fin n ≃ W) (hc : ∀ i : Fin n, S.Adj (v i) (v (i + 1))) (a : Fin n) :
    ∀ d : ℕ, d < n → (walkUp v hc a d).IsPath
  | 0, _ => by simp [walkUp]
  | d + 1, hd => by
    rw [walkUp, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_copy]
    refine ⟨isPath_walkUp v hc (a + 1) d (by omega), fun hmem ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, mem_support_walkUp] at hmem
    obtain ⟨t, ht, hveq⟩ := hmem
    have hinj := v.injective hveq
    rw [fin_ofNat_add_one] at hinj
    have hzero : Fin.ofNat n (t + 1) = 0 :=
      (add_left_cancel (by simpa using hinj : a + 0 = a + Fin.ofNat n (t + 1))).symm
    have hval := congrArg Fin.val hzero
    simp only [Fin.val_ofNat, Fin.val_zero] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega

private lemma fin_sub_add_cancel_ofNat {n : ℕ} [NeZero n] (a : Fin n) {d s : ℕ} (hs : s ≤ d) :
    (a - Fin.ofNat n d) + Fin.ofNat n s = a - Fin.ofNat n (d - s) := by
  have hfin : Fin.ofNat n s + Fin.ofNat n (d - s) = Fin.ofNat n d := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' hs]
  rw [sub_eq_add_neg, add_assoc, sub_eq_add_neg]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  rw [add_assoc, hfin, neg_add_cancel]

/-- Walk stepping `d` vertices backward along a cyclic enumeration `v : Fin n ≃ W` starting from
`v a`. -/
@[expose] def walkDown {W : Type*} {S : SimpleGraph W} {n : ℕ} [NeZero n]
    (v : Fin n ≃ W) (hc : ∀ i : Fin n, S.Adj (v i) (v (i + 1))) (a : Fin n) (d : ℕ) :
    S.Walk (v a) (v (a - Fin.ofNat n d)) :=
  (walkUp v hc (a - Fin.ofNat n d) d).reverse.copy (by congr 1; simp) rfl

lemma mem_support_walkDown {W : Type*} {S : SimpleGraph W} {n : ℕ} [NeZero n]
    (v : Fin n ≃ W) (hc : ∀ i : Fin n, S.Adj (v i) (v (i + 1))) (a : Fin n) (d : ℕ)
    (w : W) :
    w ∈ (walkDown v hc a d).support ↔ ∃ t : ℕ, t ≤ d ∧ w = v (a - Fin.ofNat n t) := by
  rw [walkDown, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
    mem_support_walkUp]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨d - s, by omega, by rw [fin_sub_add_cancel_ofNat a hs]⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨d - t, by omega, ?_⟩
    rw [fin_sub_add_cancel_ofNat a (by omega : d - t ≤ d), Nat.sub_sub_self ht]

lemma isPath_walkDown {W : Type*} {S : SimpleGraph W} {n : ℕ} [NeZero n]
    (v : Fin n ≃ W) (hc : ∀ i : Fin n, S.Adj (v i) (v (i + 1))) (a : Fin n) (d : ℕ)
    (hd : d < n) : (walkDown v hc a d).IsPath := by
  rw [walkDown, SimpleGraph.Walk.isPath_copy]
  exact (isPath_walkUp v hc (a - Fin.ofNat n d) d hd).reverse

lemma close_path_to_hCycle_via_triangle {V E C : Type*} (G : Graph V E)
    (H : LoopedGraph C) (c : E(G) → C)
    (hcm : ∀ w ∈ V(G), (auxGraph G H c w).IsCompleteMultipartite)
    {x y z : V(G)} (hyz : y ≠ z)
    {g e f : E(G)} (hg : G.IsLink g.1 x.1 y.1) (he : G.IsLink e.1 x.1 z.1)
    (hf : G.IsLink f.1 x.1 z.1) (hef_ne : e ≠ f) (hef_adj : H.Adj (c e) (c f))
    (hge_adj : H.Adj (c g) (c e)) (hgf_adj : H.Adj (c g) (c f))
    {T : (adjDynamicGraph G H c).Walk y z} (hT : T.IsPath)
    (hx_not : x ∉ T.support) (hspan : ∀ w : V(G), w = x ∨ w ∈ T.support) :
    ∃ (u : V) (Cy : G.Walk u u), isHCycle Cy H c ∧ ∀ w ∈ V(G), w ∈ Cy.support := by
  have hT_pos : 0 < T.length := by
    rw [← SimpleGraph.Walk.not_nil_iff_lt_length]
    exact SimpleGraph.Walk.not_nil_of_ne hyz
  obtain ⟨p, hp_supp, hp_path, hp_head, hp_edges⟩ :=
    exists_hPath_of_path_with_first_adj G H c hcm hT g hg.inc_right
  have hp_len : p.length = T.length := by
    have hl := congrArg List.length hp_supp
    simp only [Graph.Walk.length_support, List.length_map,
      SimpleGraph.Walk.length_support] at hl
    omega
  have hp_pos : 0 < p.length := by omega
  obtain ⟨e_first, he_first, -⟩ := head?_edgesAttach_of_pos p hp_pos
  obtain ⟨e_last, he_last, hinc_last⟩ := getLast?_edgesAttach_of_pos p hp_pos
  have haux_z : (auxGraph G H c z.1).Adj ⟨e, he.inc_right⟩ ⟨f, hf.inc_right⟩ :=
    ⟨fun h ↦ hef_ne (congrArg Subtype.val h), hef_adj⟩
  have hex_end : ∃ e_end : E(G),
      G.IsLink e_end.1 x.1 z.1 ∧ H.Adj (c e_last) (c e_end) ∧ H.Adj (c g) (c e_end) := by
    rcases isCompleteMultipartite_adj_or_adj (hcm z.1 z.2) haux_z ⟨e_last, hinc_last⟩ with
      h1 | h2
    · exact ⟨e, he, h1.2, hge_adj⟩
    · exact ⟨f, hf, h2.2, hgf_adj⟩
  obtain ⟨e_end, he_end_link, he_last_end, hg_end⟩ := hex_end
  let q : G.Walk y.1 x.1 := p.append (.cons e_end.1 he_end_link.symm .nil)
  let Cy : G.Walk x.1 x.1 := .cons g.1 hg q
  have hCy_ne : Cy ≠ .nil := by
    intro h
    have hl := congrArg Graph.Walk.length h
    simp [Cy] at hl
  have hq_hwalk : isHWalk q H c := by
    dsimp only [q]
    rw [isHWalk_append]
    refine ⟨hp_path.2, by simp [isHWalk_cons], fun a ha b hb ↦ ?_⟩
    rw [he_last, Option.mem_def, Option.some.injEq] at ha
    have hb' : e_end = b := by
      simpa [Graph.Walk.edgesAttach_cons] using hb
    exact hb' ▸ ha ▸ he_last_end
  have hCy_hwalk : isHWalk Cy H c := by
    dsimp only [Cy]
    rw [isHWalk_cons]
    refine ⟨fun a ha ↦ ?_, hq_hwalk⟩
    have hq_head : q.edgesAttach.head? = some e_first := by
      have hatt : q.edgesAttach = p.edgesAttach ++ [⟨e_end.1, he_end_link.edge_mem⟩] := by
        apply List.map_injective_iff.mpr Subtype.val_injective
        simp [q, Graph.Walk.edges_append]
      rw [hatt, List.head?_append_of_ne_nil _ (edgesAttach_ne_nil_of_pos hp_pos)]
      exact he_first
    rw [hq_head, Option.mem_def, Option.some.injEq] at ha
    exact ha ▸ hp_head e_first he_first
  have hCy_att : Cy.edgesAttach =
      ⟨g.1, hg.edge_mem⟩ :: (p.edgesAttach ++ [⟨e_end.1, he_end_link.edge_mem⟩]) := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp [Cy, q, Graph.Walk.edges_append]
  have hCy_closed : isClosedHWalk Cy H c := by
    refine ⟨hCy_ne, hCy_hwalk, fun a ha b hb ↦ ?_⟩
    have hap_ne : p.edgesAttach ++ [⟨e_end.1, he_end_link.edge_mem⟩] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [hCy_att, List.getLast?_cons_of_ne_nil hap_ne,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
    rw [hCy_att, List.head?_cons] at hb
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha hb
    have ha' : a = e_end := Subtype.ext (congrArg Subtype.val ha.symm)
    have hb' : b = g := Subtype.ext (congrArg Subtype.val hb.symm)
    rw [ha', hb']
    exact H.adj_symm hg_end
  have hnot_x_edges : ∀ a : E, G.Inc a x.1 → a ∉ p.edges := fun a ha_inc hap ↦ by
    obtain ⟨u₁, u₂, hu_link, hmem⟩ := hp_edges a hap
    obtain ⟨w, hw_link⟩ := ha_inc
    rcases hw_link.left_eq_or_eq hu_link with hxa | hxb
    · exact hx_not (Subtype.ext hxa.symm ▸ T.fst_mem_support_of_mem_edges hmem)
    · exact hx_not (Subtype.ext hxb.symm ▸ T.snd_mem_support_of_mem_edges hmem)
  have hg_ne_end : g.1 ≠ e_end.1 := fun h ↦
    hyz (Subtype.ext (hg.right_unique (h ▸ he_end_link)))
  have hCy_edges_nd : Cy.edges.Nodup := by
    have hq_edges : q.edges = p.edges ++ [e_end.1] := by
      simp [q, Graph.Walk.edges_append]
    have hq_nd : q.edges.Nodup := by
      rw [hq_edges]
      exact List.Nodup.append ((Graph.Walk.isTrail_def p).mp hp_path.1.isTrail)
        (List.nodup_singleton _) (by simpa using hnot_x_edges e_end.1 he_end_link.inc_left)
    dsimp only [Cy]
    rw [Graph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hq_nd⟩
    rw [hq_edges, List.mem_append, List.mem_singleton]
    rintro (hg_p | hg_end_eq)
    · exact hnot_x_edges g.1 hg.inc_left hg_p
    · exact hg_ne_end hg_end_eq
  have hCy_tail_nd : Cy.support.tail.Nodup := by
    have hsupp : Cy.support = x.1 :: (p.support ++ [x.1]) := by
      simp [Cy, q, Graph.Walk.support_append]
    rw [hsupp, List.tail_cons]
    refine List.Nodup.append hp_path.1.support_nodup (List.nodup_singleton _) ?_
    intro w hw₁ hw₂
    rw [List.mem_singleton] at hw₂
    subst hw₂
    rw [hp_supp, List.mem_map] at hw₁
    obtain ⟨w', hw', hweq⟩ := hw₁
    exact hx_not (Subtype.ext hweq ▸ hw')
  refine ⟨x.1, Cy, ⟨(Graph.Walk.isCycle_def Cy).mpr ⟨hCy_ne, hCy_edges_nd, hCy_tail_nd⟩,
    hCy_closed⟩, fun w hw ↦ ?_⟩
  have hsupp : Cy.support = x.1 :: (p.support ++ [x.1]) := by
    simp [Cy, q, Graph.Walk.support_append]
  rw [hsupp, List.mem_cons, List.mem_append, hp_supp, List.mem_map]
  rcases hspan ⟨w, hw⟩ with hwx | hwT
  · left; exact congrArg Subtype.val hwx
  · right; left; exact ⟨⟨w, hw⟩, hwT, rfl⟩

end CycleWalkHelpers

end Papers.arxiv_2303_02548
