module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Fang and Xiying Yuan,
   "Turán problems for linear forests and cliques", arXiv:2304.11645v1,
   https://arxiv.org/abs/2304.11645v1. Original paper copyright (c) 2023 Tao Fang and Xiying Yuan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2304_11645.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Shifting, Strong-Shifting, and Refutation of Lemma 2.2 for `arXiv:2304.11645v1`

This module formalizes the shifting and strong-shifting results from Section 2 of Tao Fang and
Xiying Yuan, *"Turán problems for linear forests and cliques"* (`arXiv:2304.11645v1`), under
standard Lean axioms:

- **Lemma 2.1** (`lemma_L_free_kelmans`, `lemma_L_free_kelmans_fin`): Kelmans shifting preserves
  $\mathcal{L}_{n,s}$-freeness (`main.tex:151-153`).
- **Positive properties of strong-shifting** (`strongShift_coloring`, `strongShift_cliqueFree`,
  `strongShift_eq_of_two_coloring`, `lemma_KLfree_two_coloring`): strong-shifting preserves proper
  colorings and $(r + 1)$-clique-freeness, and for $2$-colorings coincides with either the
  identity or Kelmans shifting, preserving $\{K_3, \mathcal{L}_{n,s}\}$-freeness
  (`main.tex:165, 173`).
- **Refutation of Lemma 2.2** (`klFreeCounterexample`, `klFreeCounterexampleColoring`,
  `klFreeCounterexample_free`, `not_linearForestFree_strongShift_klFreeCounterexample`,
  `not_lemma_KLfree`, `lemma_KLfree_hypotheses_nonvacuous`): a 5-vertex counterexample
  ($n = 5, r = 3, s = 3$) refuting the general claim that strong-shifting preserves
  $\{K_{r+1}, \mathcal{L}_{n,s}\}$-freeness (`main.tex:169-176`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2304_11645

section LinearForestSurgery

variable {V : Type*}

private lemma edge_le_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    SimpleGraph.edge u v ≤ G := by
  intro x y hxy
  rw [SimpleGraph.edge_adj] at hxy
  rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

private lemma not_reachable_deleteEdges_of_isAcyclic {H : SimpleGraph V}
    (hH : H.IsAcyclic) {u v : V} (hadj : H.Adj u v) :
    ¬ (H.deleteEdges {s(u, v)}).Reachable u v := by
  have hbr : H.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_isBridge.mp hH hadj
  exact SimpleGraph.isBridge_iff.mp hbr

private lemma reachable_sup_edge_iff {H : SimpleGraph V} {u v x y : V} :
    (H ⊔ SimpleGraph.edge u v).Reachable x y ↔
      H.Reachable x y ∨
        (H.Reachable x u ∧ H.Reachable v y) ∨
        (H.Reachable x v ∧ H.Reachable u y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | cons hadj _ ih =>
      rcases hadj with hH | hedge
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hH.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨hH.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hH.reachable.trans h1, h2⟩)
      · rw [SimpleGraph.edge_adj] at hedge
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h1⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h2⟩)
          · exact Or.inl h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h1⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h2⟩)
  · intro h
    have hle : H ≤ H ⊔ SimpleGraph.edge u v := le_sup_left
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.mono hle
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono hle
      · have hedge : (H ⊔ SimpleGraph.edge u v).Adj u v := by
          right; rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
        exact ((h1.mono hle).trans hedge.reachable).trans (h2.mono hle)
    · by_cases huv : u = v
      · subst huv; exact (h1.trans h2).mono hle
      · have hedge : (H ⊔ SimpleGraph.edge u v).Adj v u := by
          right; rw [SimpleGraph.edge_adj]; exact ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm huv⟩
        exact ((h1.mono hle).trans hedge.reachable).trans (h2.mono hle)

private lemma ncard_neighborSet_deleteEdges_of_adj
    (H : SimpleGraph V) {u v : V} (hadj : H.Adj u v) :
    ((H.deleteEdges {s(u, v)}).neighborSet u).ncard = (H.neighborSet u).ncard - 1 := by
  have hns : (H.deleteEdges {s(u, v)}).neighborSet u = H.neighborSet u \ {v} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Set.mem_sdiff, Sym2.eq_iff]
    constructor
    · rintro ⟨hw, hne⟩
      refine ⟨hw, fun h ↦ hne (Or.inl ⟨trivial, h⟩)⟩
    · rintro ⟨hw, hne⟩
      refine ⟨hw, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne rfl
      · exact H.ne_of_adj hadj rfl
  rw [hns, Set.ncard_sdiff_singleton_of_mem hadj]

private lemma ncard_neighborSet_deleteEdges_of_ne
    (H : SimpleGraph V) {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    ((H.deleteEdges {s(u, v)}).neighborSet x).ncard = (H.neighborSet x).ncard := by
  have hns : (H.deleteEdges {s(u, v)}).neighborSet x = H.neighborSet x := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hw
      refine ⟨hw, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hxu rfl
      · exact hxv rfl
  rw [hns]

private lemma ncard_neighborSet_sup_edge_of_not_adj [Finite V]
    (H : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    ((H ⊔ SimpleGraph.edge u v).neighborSet u).ncard = (H.neighborSet u).ncard + 1 := by
  have hns : (H ⊔ SimpleGraph.edge u v).neighborSet u = insert v (H.neighborSet u) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Set.mem_insert_iff]
    constructor
    · rintro (hw | ⟨⟨_, rfl⟩ | ⟨rfl, _⟩, _⟩)
      · exact Or.inr hw
      · exact Or.inl rfl
      · exact (huv rfl).elim
    · rintro (rfl | hw)
      · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, huv⟩
      · exact Or.inl hw
  rw [hns, Set.ncard_insert_of_notMem hnadj (Set.toFinite _)]

private lemma ncard_neighborSet_sup_edge_of_ne
    (H : SimpleGraph V) {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    ((H ⊔ SimpleGraph.edge u v).neighborSet x).ncard = (H.neighborSet x).ncard := by
  have hns : (H ⊔ SimpleGraph.edge u v).neighborSet x = H.neighborSet x := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (hw | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩)
      · exact hw
      · exact (hxu rfl).elim
      · exact (hxv rfl).elim
    · exact Or.inl
  rw [hns]

private lemma ncard_edgeSet_deleteEdges_singleton
    (H : SimpleGraph V) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (H.deleteEdges {e}).edgeSet.ncard = H.edgeSet.ncard - 1 := by
  rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he]

private lemma ncard_edgeSet_sup_edge [Finite V]
    (H : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    (H ⊔ SimpleGraph.edge u v).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  have hes : (H ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        Set.mem_insert_iff, Sym2.eq_iff]
      constructor
      · rintro (hxy | ⟨hxy, _⟩)
        · exact Or.inr hxy
        · exact Or.inl hxy
      · rintro (hxy | hxy)
        · refine Or.inr ⟨hxy, ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact Ne.symm huv
        · exact Or.inl hxy
  rw [hes, Set.ncard_insert_of_notMem hnadj (Set.toFinite _)]

private lemma isLinearForest_sup_edge [Finite V]
    {H : SimpleGraph V} (hH : H.IsLinearForest) {u v : V} (hnreach : ¬ H.Reachable u v)
    (hu : (H.neighborSet u).ncard ≤ 1) (hv : (H.neighborSet v).ncard ≤ 1) :
    (H ⊔ SimpleGraph.edge u v).IsLinearForest := by
  rw [SimpleGraph.isLinearForest_iff_of_finite] at hH ⊢
  have huv : u ≠ v := fun h ↦ hnreach (h ▸ SimpleGraph.Reachable.rfl)
  have hnadj : ¬ H.Adj u v := fun h ↦ hnreach h.reachable
  refine ⟨hH.1.sup_edge_of_not_reachable hnreach, fun x ↦ ?_⟩
  by_cases hxu : x = u
  · subst hxu
    rw [ncard_neighborSet_sup_edge_of_not_adj H huv hnadj]
    omega
  · by_cases hxv : x = v
    · subst hxv
      rw [SimpleGraph.edge_comm,
        ncard_neighborSet_sup_edge_of_not_adj H (Ne.symm huv) (fun h ↦ hnadj h.symm)]
      omega
    · rw [ncard_neighborSet_sup_edge_of_ne H hxu hxv]
      exact hH.2 x

private lemma reachable_deleteEdges_of_two_neighbors {H : SimpleGraph V} (hH : H.IsAcyclic)
    {j c₁ c₂ i : V} (hjc₁ : H.Adj j c₁) (hjc₂ : H.Adj j c₂) (hcne : c₁ ≠ c₂) :
    ¬ (H.deleteEdges {s(j, c₁)}).Reachable i c₁ ∨
      ¬ (H.deleteEdges {s(j, c₂)}).Reachable i c₂ := by
  by_contra h
  push Not at h
  obtain ⟨h₁, h₂⟩ := h
  have hnb₂ : ¬ (H.deleteEdges {s(j, c₂)}).Reachable j c₂ :=
    not_reachable_deleteEdges_of_isAcyclic hH hjc₂
  have hnb₁ : ¬ (H.deleteEdges {s(j, c₁)}).Reachable j c₁ :=
    not_reachable_deleteEdges_of_isAcyclic hH hjc₁
  have h₂_c₁j : (H.deleteEdges {s(j, c₂)}).Adj c₁ j := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hjc₁.symm, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨h', _⟩)
    · exact H.ne_of_adj hjc₁ rfl
    · exact hcne h'
  have h₁_jc₂ : (H.deleteEdges {s(j, c₁)}).Adj j c₂ := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hjc₂, ?_⟩
    rintro (⟨_, h'⟩ | ⟨h', _⟩)
    · exact hcne h'.symm
    · exact H.ne_of_adj hjc₁ h'
  have hstep : ∀ {x y : V}, (H.deleteEdges {s(j, c₂)}).Walk x y →
      (H.deleteEdges {s(j, c₂)}).Reachable c₂ x →
      (H.deleteEdges {s(j, c₁)}).Reachable x y := by
    intro x y p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons x z y hadj _ ih =>
      intro hrx
      have hrz : (H.deleteEdges {s(j, c₂)}).Reachable c₂ z := hrx.trans hadj.reachable
      have hadj₁ : (H.deleteEdges {s(j, c₁)}).Adj x z := by
        rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
        refine ⟨hadj.1, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hnb₂ hrx.symm
        · exact hnb₂ (hrx.trans h₂_c₁j.reachable).symm
      exact hadj₁.reachable.trans (ih hrz)
  obtain ⟨p⟩ := h₂.symm
  have hc₂i : (H.deleteEdges {s(j, c₁)}).Reachable c₂ i := hstep p SimpleGraph.Reachable.rfl
  exact hnb₁ ((h₁_jc₂.reachable.trans hc₂i).trans h₁)

end LinearForestSurgery

section KelmansLinearForestFree

variable {V : Type*}

private lemma exists_le_isLinearForest_of_le_kelmans [Finite V]
    (G : SimpleGraph V) (i j : V) {L : SimpleGraph V}
    (hL_le : L ≤ G.kelmans i j) (hL_lf : L.IsLinearForest) :
    ∃ L' : SimpleGraph V,
      L' ≤ G ∧ L'.IsLinearForest ∧ L'.edgeSet.ncard = L.edgeSet.ncard := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [SimpleGraph.kelmans_self] at hL_le
    exact ⟨L, hL_le, hL_lf, rfl⟩
  have hG_of_ne_i : ∀ {x y : V}, x ≠ i → y ≠ i → L.Adj x y → G.Adj x y := by
    intro x y hxi hyi hxy
    have hk : (G.kelmans i j).Adj x y := hL_le hxy
    by_cases hxj : x = j
    · subst hxj
      have hmem : y ∈ (G.kelmans i x).neighborSet x := hk
      rw [SimpleGraph.kelmans_neighborSet_v] at hmem
      exact hmem.1
    · by_cases hyj : y = j
      · subst hyj
        have hmem : x ∈ (G.kelmans i y).neighborSet y := hk.symm
        rw [SimpleGraph.kelmans_neighborSet_v] at hmem
        exact hmem.1.symm
      · exact (SimpleGraph.kelmans_adj_of_ne G hxi hxj hyi hyj).mp hk
  have hG_i_of_j : ∀ {w : V}, w ≠ i → L.Adj j w → G.Adj i w ∧ G.Adj j w := by
    intro w hwi hjw
    have hmem : w ∈ (G.kelmans i j).neighborSet j := hL_le hjw
    rw [SimpleGraph.kelmans_neighborSet_v] at hmem
    rcases hmem with ⟨hjwG, hwi' | hiwG⟩
    · exact (hwi hwi').elim
    · exact ⟨hiwG, hjwG⟩
  have hG_ij : L.Adj i j → G.Adj i j := fun h ↦
    (SimpleGraph.kelmans_adj_u_v G i j).mp (hL_le h)
  have hG_i_or_j : ∀ {w : V}, w ≠ j → L.Adj i w → G.Adj i w ∨ G.Adj j w := by
    intro w _ hiw
    have hmem : w ∈ (G.kelmans i j).neighborSet i := hL_le hiw
    rw [SimpleGraph.kelmans_neighborSet_u] at hmem
    rcases hmem with hiwG | ⟨hjwG, _⟩
    · exact Or.inl hiwG
    · exact Or.inr hjwG
  by_cases hCaseA : ∀ w : V, L.Adj i w → G.Adj i w
  · refine ⟨L, ?_, hL_lf, rfl⟩
    intro x y hxy
    by_cases hxi : x = i
    · subst hxi; exact hCaseA y hxy
    · by_cases hyi : y = i
      · subst hyi; exact (hCaseA x hxy.symm).symm
      · exact hG_of_ne_i hxi hyi hxy
  by_cases hCaseB : ∀ w : V, w ≠ j → L.Adj i w → G.Adj j w
  · let e : V ≃ V := Equiv.swap i j
    let L' : SimpleGraph V := L.map e.toEmbedding
    have hIso : L ≃g L' :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          simp only [L', Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, x', y', hxy', hx', hy'⟩
            rw [e.injective hx', e.injective hy'] at hxy'
            exact hxy'
          · intro hxy
            exact ⟨fun h ↦ L.ne_of_adj hxy (e.injective h), x, y, hxy, rfl, rfl⟩ }
    refine ⟨L', ?_, hIso.isLinearForest_iff.mp hL_lf, ?_⟩
    · intro x y hxy
      obtain ⟨_, x', y', hxy', rfl, rfl⟩ := hxy
      change G.Adj (e x') (e y')
      by_cases hx'i : x' = i
      · subst hx'i
        have hswap_i : e x' = j := Equiv.swap_apply_left x' j
        rw [hswap_i]
        by_cases hy'j : y' = j
        · subst hy'j
          rw [Equiv.swap_apply_right]
          exact (hG_ij hxy').symm
        · have hy'i : y' ≠ x' := (L.ne_of_adj hxy').symm
          rw [Equiv.swap_apply_of_ne_of_ne hy'i hy'j]
          exact hCaseB y' hy'j hxy'
      · by_cases hy'i : y' = i
        · subst hy'i
          rw [Equiv.swap_apply_left]
          by_cases hx'j : x' = j
          · subst hx'j
            rw [Equiv.swap_apply_right]
            exact hG_ij hxy'.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hx'i hx'j]
            exact (hCaseB x' hx'j hxy'.symm).symm
        · by_cases hx'j : x' = j
          · subst hx'j
            have hy'j : y' ≠ x' := (L.ne_of_adj hxy').symm
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy'i hy'j]
            exact (hG_i_of_j hy'i hxy').1
          · by_cases hy'j : y' = j
            · subst hy'j
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx'i hx'j]
              exact (hG_i_of_j hx'i hxy'.symm).1.symm
            · rw [Equiv.swap_apply_of_ne_of_ne hx'i hx'j,
                Equiv.swap_apply_of_ne_of_ne hy'i hy'j]
              exact hG_of_ne_i hx'i hy'i hxy'
    · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr hIso.mapEdgeSet).symm
  -- Case C: `i` has two neighbors `a, b` with `¬ G.Adj i a`, `G.Adj j a`, `G.Adj i b`,
  -- and `¬ G.Adj j b`.
  push Not at hCaseA hCaseB
  obtain ⟨a, hLia, hnGia⟩ := hCaseA
  obtain ⟨b, hbj, hLib, hnGjb⟩ := hCaseB
  have hai : a ≠ i := (L.ne_of_adj hLia).symm
  have haj : a ≠ j := fun h ↦ hnGia (h ▸ hG_ij (h ▸ hLia))
  have hGja : G.Adj j a := (hG_i_or_j haj hLia).resolve_left hnGia
  have hbi : b ≠ i := (L.ne_of_adj hLib).symm
  have hab : a ≠ b := fun h ↦ hnGjb (h ▸ hGja)
  have hGib : G.Adj i b := (hG_i_or_j hbj hLib).resolve_right hnGjb
  have hL_deg_all := (SimpleGraph.isLinearForest_iff_of_finite L).mp hL_lf
  have hLi_ns : L.neighborSet i = {a, b} := by
    have hsub : ({a, b} : Set V) ⊆ L.neighborSet i := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hLia
      · exact hLib
    have hcard : ({a, b} : Set V).ncard = 2 := Set.ncard_pair hab
    have hle : (L.neighborSet i).ncard ≤ 2 := hL_deg_all.2 i
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm
  have hnLij : ¬ L.Adj i j := by
    intro h
    have hmem : j ∈ L.neighborSet i := h
    rw [hLi_ns] at hmem
    rcases hmem with rfl | rfl
    · exact haj rfl
    · exact hbj rfl
  let L₀ : SimpleGraph V := L.deleteEdges {s(i, a)}
  have hL₀_le_L : L₀ ≤ L := SimpleGraph.deleteEdges_le _
  have hL₀_lf : L₀.IsLinearForest := isLinearForest_deleteEdges hL_lf _
  have hL₀_acyc : L₀.IsAcyclic := ((SimpleGraph.isLinearForest_iff_of_finite L₀).mp hL₀_lf).1
  have hL₀_deg_all : ∀ v : V, (L₀.neighborSet v).ncard ≤ 2 :=
    ((SimpleGraph.isLinearForest_iff_of_finite L₀).mp hL₀_lf).2
  have hL₀_le_G : L₀ ≤ G := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    obtain ⟨hLxy, hne⟩ := hxy
    by_cases hxi : x = i
    · subst hxi
      have hy : y ∈ L.neighborSet x := hLxy
      rw [hLi_ns] at hy
      rcases hy with rfl | rfl
      · exact (hne (Set.mem_singleton _)).elim
      · exact hGib
    · by_cases hyi : y = i
      · subst hyi
        have hx : x ∈ L.neighborSet y := hLxy.symm
        rw [hLi_ns] at hx
        rcases hx with rfl | rfl
        · exact (hne (by rw [Set.mem_singleton_iff, Sym2.eq_swap])).elim
        · exact hGib.symm
      · exact hG_of_ne_i hxi hyi hLxy
  have hL₀_card : L₀.edgeSet.ncard = L.edgeSet.ncard - 1 :=
    ncard_edgeSet_deleteEdges_singleton L hLia
  have hL_card_pos : 1 ≤ L.edgeSet.ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(i, a), hLia⟩
  have hnreach_ia : ¬ L₀.Reachable i a :=
    not_reachable_deleteEdges_of_isAcyclic hL_deg_all.1 hLia
  have hdeg_L₀_i : (L₀.neighborSet i).ncard ≤ 1 := by
    have hdi : (L₀.neighborSet i).ncard = (L.neighborSet i).ncard - 1 :=
      ncard_neighborSet_deleteEdges_of_adj L hLia
    have hle := hL_deg_all.2 i
    omega
  have hdeg_L₀_a : (L₀.neighborSet a).ncard ≤ 1 := by
    have hcomm : L₀ = L.deleteEdges {s(a, i)} := by simp only [L₀, Sym2.eq_swap]
    have hda : (L₀.neighborSet a).ncard = (L.neighborSet a).ncard - 1 := by
      rw [hcomm]; exact ncard_neighborSet_deleteEdges_of_adj L hLia.symm
    have hle := hL_deg_all.2 a
    omega
  have hj_nbr_props : ∀ c : V, L₀.Adj j c → c ≠ i ∧ c ≠ j ∧ c ≠ a ∧ G.Adj i c := by
    intro c hjc
    have hLjc : L.Adj j c := hL₀_le_L hjc
    have hci : c ≠ i := fun h ↦ hnLij (h ▸ hLjc).symm
    have hcj : c ≠ j := (L.ne_of_adj hLjc).symm
    have hGic : G.Adj i c := (hG_i_of_j hci hLjc).1
    have hca : c ≠ a := fun h ↦ hnGia (h ▸ hGic)
    exact ⟨hci, hcj, hca, hGic⟩
  -- Subcase C1: `¬ L₀.Reachable a j` and `(L₀.neighborSet j).ncard ≤ 1`.
  by_cases hC1 : ¬ L₀.Reachable a j ∧ (L₀.neighborSet j).ncard ≤ 1
  · let L' : SimpleGraph V := L₀ ⊔ SimpleGraph.edge j a
    have hnreach_ja : ¬ L₀.Reachable j a := fun h ↦ hC1.1 h.symm
    refine ⟨L', sup_le hL₀_le_G (edge_le_of_adj hGja),
      isLinearForest_sup_edge hL₀_lf hnreach_ja hC1.2 hdeg_L₀_a, ?_⟩
    have hcard : L'.edgeSet.ncard = L₀.edgeSet.ncard + 1 :=
      ncard_edgeSet_sup_edge L₀ (Ne.symm haj) (fun h ↦ hnreach_ja h.reachable)
    omega
  -- Subcase C2: `L₀.Reachable a j`.
  by_cases hreach_aj : L₀.Reachable a j
  · obtain ⟨p, hp⟩ := hreach_aj.symm.exists_isPath
    cases p with
    | nil => exact (haj rfl).elim
    | cons hjc q =>
      rename_i c
      obtain ⟨hci, hcj, hca, hGic⟩ := hj_nbr_props c hjc
      let L₁ : SimpleGraph V := L₀.deleteEdges {s(j, c)}
      have hL₁_le_L₀ : L₁ ≤ L₀ := SimpleGraph.deleteEdges_le _
      have hL₁_lf : L₁.IsLinearForest := isLinearForest_deleteEdges hL₀_lf _
      have hL₁_card : L₁.edgeSet.ncard = L₀.edgeSet.ncard - 1 :=
        ncard_edgeSet_deleteEdges_singleton L₀ hjc
      have hL₀_card_pos : 1 ≤ L₀.edgeSet.ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(j, c), hjc⟩
      have hnsjc : s(j, c) ∉ q.edges :=
        (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      have hreach_ca : L₁.Reachable c a :=
        SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnsjc⟩
      have hnreach_jc : ¬ L₁.Reachable j c :=
        not_reachable_deleteEdges_of_isAcyclic hL₀_acyc hjc
      have hnreach_ja : ¬ L₁.Reachable j a :=
        fun h ↦ hnreach_jc (h.trans hreach_ca.symm)
      have hnreach_ic : ¬ L₁.Reachable i c :=
        fun h ↦ hnreach_ia ((h.trans hreach_ca).mono hL₁_le_L₀)
      have hnreach_ij : ¬ L₁.Reachable i j :=
        fun h ↦ hnreach_ia ((h.mono hL₁_le_L₀).trans hreach_aj.symm)
      have hdeg_L₁_i : (L₁.neighborSet i).ncard ≤ 1 := by
        rw [ncard_neighborSet_deleteEdges_of_ne L₀ hij hci.symm]; exact hdeg_L₀_i
      have hdeg_L₁_c : (L₁.neighborSet c).ncard ≤ 1 := by
        have hcomm : L₁ = L₀.deleteEdges {s(c, j)} := by simp only [L₁, Sym2.eq_swap]
        have hdc : (L₁.neighborSet c).ncard = (L₀.neighborSet c).ncard - 1 := by
          rw [hcomm]; exact ncard_neighborSet_deleteEdges_of_adj L₀ hjc.symm
        have hle := hL₀_deg_all c
        omega
      have hdeg_L₁_j : (L₁.neighborSet j).ncard ≤ 1 := by
        have hdj : (L₁.neighborSet j).ncard = (L₀.neighborSet j).ncard - 1 :=
          ncard_neighborSet_deleteEdges_of_adj L₀ hjc
        have hle := hL₀_deg_all j
        omega
      have hdeg_L₁_a : (L₁.neighborSet a).ncard ≤ 1 := by
        rw [ncard_neighborSet_deleteEdges_of_ne L₀ haj hca.symm]; exact hdeg_L₀_a
      let L₂ : SimpleGraph V := L₁ ⊔ SimpleGraph.edge i c
      have hL₂_lf : L₂.IsLinearForest :=
        isLinearForest_sup_edge hL₁_lf hnreach_ic hdeg_L₁_i hdeg_L₁_c
      have hL₂_card : L₂.edgeSet.ncard = L₁.edgeSet.ncard + 1 :=
        ncard_edgeSet_sup_edge L₁ hci.symm (fun h ↦ hnreach_ic h.reachable)
      have hdeg_L₂_j : (L₂.neighborSet j).ncard ≤ 1 := by
        rw [ncard_neighborSet_sup_edge_of_ne L₁ (Ne.symm hij) hcj.symm]; exact hdeg_L₁_j
      have hdeg_L₂_a : (L₂.neighborSet a).ncard ≤ 1 := by
        rw [ncard_neighborSet_sup_edge_of_ne L₁ hai hca.symm]; exact hdeg_L₁_a
      have hnreach_L₂_ja : ¬ L₂.Reachable j a := by
        rw [reachable_sup_edge_iff]
        rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact hnreach_ja h
        · exact hnreach_ij h.symm
        · exact hnreach_jc h
      let L' : SimpleGraph V := L₂ ⊔ SimpleGraph.edge j a
      refine ⟨L', sup_le (sup_le (hL₁_le_L₀.trans hL₀_le_G) (edge_le_of_adj hGic))
          (edge_le_of_adj hGja),
        isLinearForest_sup_edge hL₂_lf hnreach_L₂_ja hdeg_L₂_j hdeg_L₂_a, ?_⟩
      have hcard : L'.edgeSet.ncard = L₂.edgeSet.ncard + 1 :=
        ncard_edgeSet_sup_edge L₂ (Ne.symm haj) (fun h ↦ hnreach_L₂_ja h.reachable)
      omega
  -- Subcase C3: `¬ L₀.Reachable a j` and `(L₀.neighborSet j).ncard = 2`.
  have hdeg_L₀_j : (L₀.neighborSet j).ncard = 2 := by
    have hle := hL₀_deg_all j
    have hnotle : ¬ (L₀.neighborSet j).ncard ≤ 1 := fun h ↦ hC1 ⟨hreach_aj, h⟩
    omega
  obtain ⟨c₁, c₂, hcne, hns_j⟩ := Set.ncard_eq_two.mp hdeg_L₀_j
  have hjc₁ : L₀.Adj j c₁ := by
    change c₁ ∈ L₀.neighborSet j; rw [hns_j]; exact Or.inl rfl
  have hjc₂ : L₀.Adj j c₂ := by
    change c₂ ∈ L₀.neighborSet j; rw [hns_j]; exact Or.inr rfl
  have hex_c : ∃ c : V, L₀.Adj j c ∧ ¬ (L₀.deleteEdges {s(j, c)}).Reachable i c := by
    rcases reachable_deleteEdges_of_two_neighbors hL₀_acyc hjc₁ hjc₂ hcne with h₁ | h₂
    · exact ⟨c₁, hjc₁, h₁⟩
    · exact ⟨c₂, hjc₂, h₂⟩
  obtain ⟨c, hjc, hnreach_ic⟩ := hex_c
  obtain ⟨hci, hcj, hca, hGic⟩ := hj_nbr_props c hjc
  let L₁ : SimpleGraph V := L₀.deleteEdges {s(j, c)}
  have hL₁_le_L₀ : L₁ ≤ L₀ := SimpleGraph.deleteEdges_le _
  have hL₁_lf : L₁.IsLinearForest := isLinearForest_deleteEdges hL₀_lf _
  have hL₁_card : L₁.edgeSet.ncard = L₀.edgeSet.ncard - 1 :=
    ncard_edgeSet_deleteEdges_singleton L₀ hjc
  have hL₀_card_pos : 1 ≤ L₀.edgeSet.ncard :=
    Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(j, c), hjc⟩
  have hnreach_jc : ¬ L₁.Reachable j c :=
    not_reachable_deleteEdges_of_isAcyclic hL₀_acyc hjc
  have hnreach_ja : ¬ L₁.Reachable j a :=
    fun h ↦ hreach_aj (h.mono hL₁_le_L₀).symm
  have hnreach_ac : ¬ L₁.Reachable a c :=
    fun h ↦ hreach_aj ((h.mono hL₁_le_L₀).trans hjc.symm.reachable)
  have hnreach_L₁_ia : ¬ L₁.Reachable i a :=
    fun h ↦ hnreach_ia (h.mono hL₁_le_L₀)
  have hdeg_L₁_i : (L₁.neighborSet i).ncard ≤ 1 := by
    rw [ncard_neighborSet_deleteEdges_of_ne L₀ hij hci.symm]; exact hdeg_L₀_i
  have hdeg_L₁_c : (L₁.neighborSet c).ncard ≤ 1 := by
    have hcomm : L₁ = L₀.deleteEdges {s(c, j)} := by simp only [L₁, Sym2.eq_swap]
    have hdc : (L₁.neighborSet c).ncard = (L₀.neighborSet c).ncard - 1 := by
      rw [hcomm]; exact ncard_neighborSet_deleteEdges_of_adj L₀ hjc.symm
    have hle := hL₀_deg_all c
    omega
  have hdeg_L₁_j : (L₁.neighborSet j).ncard ≤ 1 := by
    have hdj : (L₁.neighborSet j).ncard = (L₀.neighborSet j).ncard - 1 :=
      ncard_neighborSet_deleteEdges_of_adj L₀ hjc
    have hle := hL₀_deg_all j
    omega
  have hdeg_L₁_a : (L₁.neighborSet a).ncard ≤ 1 := by
    rw [ncard_neighborSet_deleteEdges_of_ne L₀ haj hca.symm]; exact hdeg_L₀_a
  let L₂ : SimpleGraph V := L₁ ⊔ SimpleGraph.edge j a
  have hL₂_lf : L₂.IsLinearForest :=
    isLinearForest_sup_edge hL₁_lf hnreach_ja hdeg_L₁_j hdeg_L₁_a
  have hL₂_card : L₂.edgeSet.ncard = L₁.edgeSet.ncard + 1 :=
    ncard_edgeSet_sup_edge L₁ (Ne.symm haj) (fun h ↦ hnreach_ja h.reachable)
  have hdeg_L₂_i : (L₂.neighborSet i).ncard ≤ 1 := by
    rw [ncard_neighborSet_sup_edge_of_ne L₁ hij hai.symm]; exact hdeg_L₁_i
  have hdeg_L₂_c : (L₂.neighborSet c).ncard ≤ 1 := by
    rw [ncard_neighborSet_sup_edge_of_ne L₁ hcj hca]; exact hdeg_L₁_c
  have hnreach_L₂_ic : ¬ L₂.Reachable i c := by
    rw [reachable_sup_edge_iff]
    rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
    · exact hnreach_ic h
    · exact hnreach_ac h
    · exact hnreach_L₁_ia h
  let L' : SimpleGraph V := L₂ ⊔ SimpleGraph.edge i c
  refine ⟨L', sup_le (sup_le (hL₁_le_L₀.trans hL₀_le_G) (edge_le_of_adj hGja))
      (edge_le_of_adj hGic),
    isLinearForest_sup_edge hL₂_lf hnreach_L₂_ic hdeg_L₂_i hdeg_L₂_c, ?_⟩
  have hcard : L'.edgeSet.ncard = L₂.edgeSet.ncard + 1 :=
    ncard_edgeSet_sup_edge L₂ hci.symm (fun h ↦ hnreach_L₂_ic h.reachable)
  omega

/-- Kelmans shifting preserves $\mathcal{L}_{n,s}$-freeness (Lemma 2.1, Zhang–Wang–Zhou). -/
theorem lemma_L_free_kelmans [Fintype V] {n s : ℕ} (hn : Fintype.card V = n)
    (G : SimpleGraph V) (i j : V) (hG : LinearForestFree n s G) :
    LinearForestFree n s (G.kelmans i j) := by
  classical
  rw [linearForestFree_iff_forall_le_edgeFinset_lt hn] at hG ⊢
  intro L _ hL_le hL_lf
  obtain ⟨L', hL'_le, hL'_lf, hL'_card⟩ :=
    exists_le_isLinearForest_of_le_kelmans G i j hL_le hL_lf
  have hcard_eq : L'.edgeFinset.card = L.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset, hL'_card]
  rw [← hcard_eq]
  exact hG L' hL'_le hL'_lf

/-- Specialization of Kelmans shifting preserving $\mathcal{L}_{n,s}$-freeness to `Fin n` with
`i < j`. -/
theorem lemma_L_free_kelmans_fin {n s : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n)
    (_hij : i < j) (hG : LinearForestFree n s G) :
    LinearForestFree n s (G.kelmans i j) :=
  lemma_L_free_kelmans (Fintype.card_fin n) G i j hG

end KelmansLinearForestFree

section StrongShiftProperties

variable {V α : Type*}

/-- Strong-shifting preserves any proper vertex coloring `c` of `G`. -/
theorem strongShift_coloring {G : SimpleGraph V} (c : G.Coloring α) (i j : V) :
    ∀ ⦃x y : V⦄, (strongShift G c i j).Adj x y → c x ≠ c y := by
  intro x y hxy
  rw [strongShift_adj] at hxy
  rcases hxy with ⟨hGxy, _⟩ | ⟨rfl, hcy, _⟩ | ⟨rfl, hcx, _⟩
  · exact c.valid hGxy
  · exact hcy.symm
  · exact hcx

private lemma cliqueFree_of_coloring {G : SimpleGraph V} {r : ℕ} (c : G.Coloring (Fin r)) :
    G.CliqueFree (r + 1) := by
  intro t ht
  have hinj : Set.InjOn c (t : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    exact c.valid (ht.1 hx hy hne) hxy
  have hcard : (t.image c).card = t.card := Finset.card_image_of_injOn hinj
  have hle : (t.image c).card ≤ Fintype.card (Fin r) := Finset.card_le_univ _
  rw [ht.2] at hcard
  rw [Fintype.card_fin] at hle
  omega

/-- If `G` admits a proper `r`-coloring `c`, then `strongShift G c i j` is
`(r + 1)`-clique-free. -/
theorem strongShift_cliqueFree {G : SimpleGraph V} {r : ℕ} (c : G.Coloring (Fin r)) (i j : V) :
    (strongShift G c i j).CliqueFree (r + 1) :=
  cliqueFree_of_coloring (SimpleGraph.Coloring.mk c (fun {_ _} h ↦ strongShift_coloring c i j h))

/-- For a proper `2`-coloring `c : G.Coloring (Fin 2)`, strong-shifting `strongShift G c i j`
equals either `G` (when `c i ≠ c j`) or Kelmans shifting `G.kelmans i j` (when `c i = c j`). -/
theorem strongShift_eq_of_two_coloring (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (i j : V) :
    strongShift G c i j = G ∨ strongShift G c i j = G.kelmans i j := by
  by_cases hcij : c i = c j
  · refine Or.inr ?_
    ext x y
    rw [strongShift_adj, SimpleGraph.kelmans_adj]
    have hc_of_j : ∀ z : V, G.Adj j z → c z ≠ c i := fun z hz ↦ by
      rw [hcij]
      exact (c.valid hz).symm
    constructor
    · rintro (⟨hxy, hndel⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩)
      · refine Or.inl ⟨hxy, ?_⟩
        rintro (⟨rfl, hjy, hyi, hniy⟩ | ⟨rfl, hjx, hxi, hnix⟩)
        · exact hndel (Or.inl ⟨rfl, hc_of_j y hjy, hjy, hyi, hniy⟩)
        · exact hndel (Or.inr ⟨rfl, hc_of_j x hjx, hjx, hxi, hnix⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · rintro (⟨hxy, hndel⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · refine Or.inl ⟨hxy, ?_⟩
        rintro (⟨rfl, _, hjy, hyi, hniy⟩ | ⟨rfl, _, hjx, hxi, hnix⟩)
        · exact hndel (Or.inl ⟨rfl, hjy, hyi, hniy⟩)
        · exact hndel (Or.inr ⟨rfl, hjx, hxi, hnix⟩)
      · exact Or.inr (Or.inl ⟨rfl, hc_of_j y h.1, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, hc_of_j x h.1, h⟩)
  · refine Or.inl ?_
    have hc_eq_i : ∀ z : V, G.Adj j z → c z = c i := by
      intro z hz
      have hne : c z ≠ c j := (c.valid hz).symm
      have hi2 := (c i).isLt
      have hj2 := (c j).isLt
      have hz2 := (c z).isLt
      ext
      have h1 : (c i).val ≠ (c j).val := fun h ↦ hcij (Fin.ext h)
      have h2 : (c z).val ≠ (c j).val := fun h ↦ hne (Fin.ext h)
      omega
    ext x y
    rw [strongShift_adj]
    constructor
    · rintro (⟨hxy, _⟩ | ⟨_, hcy, hjy, _⟩ | ⟨_, hcx, hjx, _⟩)
      · exact hxy
      · exact (hcy (hc_eq_i y hjy)).elim
      · exact (hcx (hc_eq_i x hjx)).elim
    · intro hxy
      refine Or.inl ⟨hxy, ?_⟩
      rintro (⟨_, hcy, hjy, _⟩ | ⟨_, hcx, hjx, _⟩)
      · exact hcy (hc_eq_i y hjy)
      · exact hcx (hc_eq_i x hjx)

/-- Strong-shifting preserves $\{K_3, \mathcal{L}_{n,s}\}$-freeness for every proper
`2`-coloring. -/
theorem lemma_KLfree_two_coloring [Fintype V] {n s : ℕ} (hn : Fintype.card V = n)
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (i j : V)
    (hG : CliqueLinearForestFree n 2 s G) :
    CliqueLinearForestFree n 2 s (strongShift G c i j) := by
  rw [cliqueLinearForestFree_iff] at hG ⊢
  refine ⟨strongShift_cliqueFree c i j, ?_⟩
  rcases strongShift_eq_of_two_coloring G c i j with h | h <;> rw [h]
  · exact hG.2
  · exact lemma_L_free_kelmans hn G i j hG.2

end StrongShiftProperties

section LemmaKLFreeRefutation

/-- A `5`-vertex star graph $K_{1,3} \cup K_1$ with center `1`, leaves `2, 3, 4`, and isolated
vertex `0`. It serves as a counterexample to Lemma 2.2 at `(n, r, s) = (5, 3, 3)`. -/
def klFreeCounterexample : SimpleGraph (Fin 5) where
  Adj u v := (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 2 ∨ u = 3 ∨ u = 4))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Adjacency characterization of `klFreeCounterexample`. -/
@[simp] theorem klFreeCounterexample_adj (u v : Fin 5) :
    klFreeCounterexample.Adj u v ↔
      (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 2 ∨ u = 3 ∨ u = 4)) := by
  rfl

/-- Decidability of adjacency in `klFreeCounterexample`. -/
instance instDecidableRelKlFreeCounterexampleAdj : DecidableRel klFreeCounterexample.Adj :=
  fun u v ↦ decidable_of_iff _ (klFreeCounterexample_adj u v).symm

/-- A proper `3`-coloring of `klFreeCounterexample` sending `0, 2, 3 ↦ 1`, `1 ↦ 0`, and
`4 ↦ 2`. -/
def klFreeCounterexampleColoring : klFreeCounterexample.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun v ↦ match v with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2)
    (by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp [klFreeCounterexample_adj] at huv ⊢)

/-- Evaluation of `klFreeCounterexampleColoring`. -/
@[simp] theorem klFreeCounterexampleColoring_apply (v : Fin 5) :
    klFreeCounterexampleColoring v =
      (match v with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2) := by
  rfl

/-- `klFreeCounterexample` is $\{K_4, \mathcal{L}_{5,3}\}$-free. -/
theorem klFreeCounterexample_free :
    CliqueLinearForestFree 5 3 3 klFreeCounterexample := by
  rw [cliqueLinearForestFree_iff]
  refine ⟨cliqueFree_of_coloring klFreeCounterexampleColoring, ?_⟩
  rw [linearForestFree_fin_iff]
  intro H _ hHle hHlf
  have hsub : H.edgeFinset ⊆ (H.neighborFinset 1).image (fun w ↦ s((1 : Fin 5), w)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hGuv : klFreeCounterexample.Adj u v := hHle huv
      rw [klFreeCounterexample_adj] at hGuv
      rw [Finset.mem_image]
      rcases hGuv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨v, (SimpleGraph.mem_neighborFinset H 1 v).mpr huv, rfl⟩
      · exact ⟨u, (SimpleGraph.mem_neighborFinset H 1 u).mpr huv.symm, Sym2.eq_swap⟩
  have hdeg : H.degree 1 ≤ 2 :=
    ((isLinearForest_iff_isAcyclic_and_degree_le_two H).mp hHlf).2 1
  have hle1 : H.edgeFinset.card ≤ ((H.neighborFinset 1).image (fun w ↦ s((1 : Fin 5), w))).card :=
    Finset.card_le_card hsub
  have hle2 : ((H.neighborFinset 1).image (fun w ↦ s((1 : Fin 5), w))).card ≤
      (H.neighborFinset 1).card := Finset.card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle2
  omega

/-- Strong-shifting `klFreeCounterexample` from `1` to `0` produces a `3`-edge linear forest
$P_3 \cup P_2$ (edges `{1, 2}, {1, 3}, {0, 4}`), so it is not $\mathcal{L}_{5,3}$-free. -/
theorem not_linearForestFree_strongShift_klFreeCounterexample :
    ¬ LinearForestFree 5 3
      (strongShift klFreeCounterexample klFreeCounterexampleColoring 0 1) := by
  classical
  set G' := strongShift klFreeCounterexample klFreeCounterexampleColoring 0 1
  let σ : Fin 5 ≃ Fin 5 :=
    { toFun := fun v ↦ match v with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 4
      invFun := fun v ↦ match v with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 4
      left_inv := by intro v; fin_cases v <;> rfl
      right_inv := by intro v; fin_cases v <;> rfl }
  have hle : G' ≤ (SimpleGraph.pathGraph 5).comap σ := by
    intro u v huv
    rw [strongShift_adj] at huv
    fin_cases u <;> fin_cases v <;>
      simp [klFreeCounterexample_adj, klFreeCounterexampleColoring_apply, σ,
        SimpleGraph.pathGraph_adj] at huv ⊢
  have hPath_lf : ((SimpleGraph.pathGraph 5).comap σ).IsLinearForest :=
    (SimpleGraph.Iso.comap σ (SimpleGraph.pathGraph 5)).isLinearForest_iff.mpr
      (SimpleGraph.isLinearForest_pathGraph 5)
  have hG'_lf : G'.IsLinearForest := isLinearForest_of_le hle hPath_lf
  have hcard_orig : klFreeCounterexample.edgeFinset.card = 3 := by decide
  have hcard : G'.edgeFinset.card = 3 := by
    rw [card_edgeFinset_strongShift, hcard_orig]
  intro hfree
  rw [linearForestFree_fin_iff] at hfree
  have hlt := hfree G' le_rfl hG'_lf
  omega

/-- Disproof of Lemma 2.2: strong-shifting with respect to a proper `r`-coloring does not in
general preserve $\{K_{r+1}, \mathcal{L}_{n,s}\}$-freeness. -/
theorem not_lemma_KLfree :
    ¬ (∀ (n r s : ℕ) (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin r)) (i j : Fin n),
      i < j → CliqueLinearForestFree n r s G →
        CliqueLinearForestFree n r s (strongShift G c i j)) := by
  intro h
  have hres := h 5 3 3 klFreeCounterexample klFreeCounterexampleColoring 0 1
    (by decide) klFreeCounterexample_free
  rw [cliqueLinearForestFree_iff] at hres
  exact not_linearForestFree_strongShift_klFreeCounterexample hres.2

/-- Non-vacuity witness for the hypotheses of Lemma 2.2: there exist `n, r, s`, a graph `G` on
`Fin n`, a proper `r`-coloring `c`, and indices `i < j` such that `G` is
$\{K_{r+1}, \mathcal{L}_{n,s}\}$-free and `strongShift G c i j ≠ G`. -/
theorem lemma_KLfree_hypotheses_nonvacuous :
    ∃ (n r s : ℕ) (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin r)) (i j : Fin n),
      i < j ∧ CliqueLinearForestFree n r s G ∧ strongShift G c i j ≠ G := by
  refine ⟨5, 3, 3, klFreeCounterexample, klFreeCounterexampleColoring, 0, 1,
    by decide, klFreeCounterexample_free, ?_⟩
  intro heq
  have hlf : LinearForestFree 5 3 klFreeCounterexample :=
    (cliqueLinearForestFree_iff 5 3 3 klFreeCounterexample).mp klFreeCounterexample_free |>.2
  rw [← heq] at hlf
  exact not_linearForestFree_strongShift_klFreeCounterexample hlf

end LemmaKLFreeRefutation

end Papers.arxiv_2304_11645
