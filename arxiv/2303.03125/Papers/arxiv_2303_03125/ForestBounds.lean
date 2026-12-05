module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.RankLemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Same-Rank Forest `F` Structure and Counting Bounds (Section 3)

This module proves the structural characterization of the same-rank spanning forest `F`,
the exact leaf-count identity `|L(F)| + 1 = |L(T)| + k`, the per-component size bound
`|V(F_i)| ≤ 2|L(F_i)| - 1`, and the combined upper bound `n + 2 ≤ 2|L(T)| + |U| + k` from
Section 3 of I-Cheng Liao and Hsueh-I Lu, *A Simple 2-Approximation for Maximum-Leaf Spanning
Tree* (`arXiv:2303.03125`, `main.tex:349-407`).

## Main results

- `Papers.arxiv_2303_03125.TreeAlgoTrace.rankForest_reachable_iff_rank_eq`: `F`-connectivity
  characterizes equal ranks (`main.tex:350`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.uniqueRankSet_eq_isolatedSet_rankForest`: `U = V₀(F)`
  (`main.tex:400`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.rankForest_comp_ncard_eq_one_or_ge_three`: every
  component of `F` has size `1` (in `U`) or size at least `3` (`main.tex:389`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.card_edgeSet_add_components_of_isAcyclic`: Euler forest
  identity `|E(H)| + |π₀(H)| = |V|`.
- `Papers.arxiv_2303_03125.TreeAlgoTrace.ncard_leafSet_rankForest_add_one`: exact leaf count
  identity `|L(F)| + 1 = |L(T)| + k` (`main.tex:391-393`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.ncard_largeComp_le_two_mul_leaves`: per-component bound
  `|V(F_i)| + 1 ≤ 2|L(F_i)|` (`main.tex:396-397`).
- `Papers.arxiv_2303_03125.TreeAlgoTrace.card_verts_sub_U_bound`: combined upper bound
  `n + 2 ≤ 2|L(T)| + |U| + k` (`main.tex:403-407`).
-/

public section

namespace Papers.arxiv_2303_03125

open SimpleGraph

private theorem ncard_eq_fintype_card {α : Type*} (s : Set α) [Fintype s] :
    s.ncard = Fintype.card s := by
  classical
  rw [Set.ncard_eq_toFinset_card' s, Set.toFinset_card]

private theorem finite_connectedComponent {V : Type*} [Finite V] (H : SimpleGraph V) :
    Finite H.ConnectedComponent :=
  Finite.of_surjective H.connectedComponentMk Quot.exists_rep

private theorem ncard_image_of_injOn {α β : Type*} [Finite α] {s : Set α} {f : α → β}
    (hf : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have := (Set.toFinite s).fintype
  have := ((Set.toFinite s).image f).fintype
  have hfin : (f '' s).toFinset = s.toFinset.image f := by
    ext y
    simp
  rw [Set.ncard_eq_toFinset_card' (f '' s), Set.ncard_eq_toFinset_card' s, hfin]
  exact Finset.card_image_of_injOn fun x hx y hy hxy ↦
    hf (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hxy

private theorem ncard_sdiff_add_ncard_inter {α : Type*} [Finite α] (s t : Set α) :
    (s \ t).ncard + (s ∩ t).ncard = s.ncard := by
  have hdisj : Disjoint (s \ t) (s ∩ t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx1.2 hx2.2
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]

/-- In any finite acyclic graph `H`, `|E(H)| + |π₀(H)| = |V|`. -/
theorem card_edgeSet_add_components_of_isAcyclic {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) :
    H.edgeSet.ncard + Nat.card H.ConnectedComponent = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := finite_connectedComponent H
  have := Fintype.ofFinite H.ConnectedComponent
  have hcomp_tree : ∀ c : H.ConnectedComponent, (H.induce c.supp).IsTree := by
    intro c
    obtain ⟨v, hv_eq⟩ := c.exists_rep
    have hv_mem : v ∈ c.supp := hv_eq
    have : Nonempty c.supp := ⟨⟨v, hv_mem⟩⟩
    refine ⟨⟨fun x y ↦ ?_⟩, fun x p hp ↦ ?_⟩
    · have hxy : H.Reachable x.1 y.1 := by
        have hx : H.connectedComponentMk x.1 = c := x.2
        have hy : H.connectedComponentMk y.1 = c := y.2
        exact ConnectedComponent.eq.mp (hx.trans hy.symm)
      obtain ⟨p⟩ := hxy
      have hlift : ∀ {a₁ b₁ : V} (q : H.Walk a₁ b₁), (ha : a₁ ∈ c.supp) → (hb : b₁ ∈ c.supp) →
          (H.induce c.supp).Reachable ⟨a₁, ha⟩ ⟨b₁, hb⟩ := by
        intro a₁ b₁ q
        induction q with
        | nil => intro _ _; exact Reachable.rfl
        | @cons x₁ y₁ z₁ hxy q' ih =>
          intro hx hz
          have hy : y₁ ∈ c.supp := (ConnectedComponent.sound hxy.symm.reachable).trans hx
          exact (show (H.induce c.supp).Adj ⟨x₁, hx⟩ ⟨y₁, hy⟩ from hxy).reachable.trans (ih hy hz)
      exact hlift p x.2 y.2
    · exact hH (p.map (Embedding.induce c.supp).toHom) (hp.map Subtype.val_injective)
  have hsum_eq : ∑ c : H.ConnectedComponent, ((H.induce c.supp).edgeFinset.card + 1) =
      ∑ c : H.ConnectedComponent, Fintype.card c.supp :=
    Finset.sum_congr rfl fun c _ ↦ (hcomp_tree c).card_edgeFinset
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_eq
  have hsum_verts : ∑ c : H.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p ↦ p.2.1
        invFun := fun v ↦ ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
          have hc : H.connectedComponentMk v = c := hv
          subst hc
          rfl
        right_inv := fun _ ↦ rfl }
  have hsum_edges : ∑ c : H.ConnectedComponent, (H.induce c.supp).edgeFinset.card =
      H.edgeFinset.card := by
    let g : (Σ c : H.ConnectedComponent, (H.induce c.supp).edgeSet) → H.edgeSet :=
      fun ⟨_, ⟨e, he⟩⟩ ↦ ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with
        | _ x y => simpa [SimpleGraph.mem_edgeSet] using he⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨c₁, ⟨e₁, he₁⟩⟩ ⟨c₂, ⟨e₂, he₂⟩⟩ heq
        induction e₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with
          | _ x₂ y₂ =>
            have hsym : s(x₁.1, y₁.1) = s(x₂.1, y₂.1) := by
              simpa [g] using congrArg Subtype.val heq
            rw [Sym2.eq_iff] at hsym
            have hc : c₁ = c₂ := by
              rcases hsym with ⟨hx, _⟩ | ⟨hx, _⟩
              · exact x₁.2.symm.trans (hx ▸ x₂.2)
              · exact x₁.2.symm.trans (hx ▸ y₂.2)
            subst hc
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
            rw [Sym2.eq_iff]
            rcases hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
            · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : H.Adj x y := he
          have hmem_x : x ∈ (H.connectedComponentMk x).supp := rfl
          have hmem_y : y ∈ (H.connectedComponentMk x).supp :=
            ConnectedComponent.sound hxy.symm.reachable
          exact ⟨⟨H.connectedComponentMk x, ⟨s(⟨x, hmem_x⟩, ⟨y, hmem_y⟩), hxy⟩⟩, rfl⟩
    have hcard_eq := Fintype.card_congr (Equiv.ofBijective g hg_bij)
    simp only [Fintype.card_sigma] at hcard_eq
    simpa [SimpleGraph.edgeFinset] using hcard_eq
  rw [hsum_edges, hsum_verts] at hsum_eq
  have he_ncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [he_ncard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hsum_eq

namespace TreeAlgoTrace

variable {V : Type*} [Finite V] {G : SimpleGraph V} {a : V} (tr : TreeAlgoTrace G a)

/-- `r(u) = r(v)` iff `u` and `v` are connected in `F` (`main.tex:350`). -/
theorem rankForest_reachable_iff_rank_eq {u v : V} :
    tr.rankForest.Reachable u v ↔ tr.rank u = tr.rank v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  · intro heq
    have hreach_min : ∀ k (hk : k ≤ tr.steps) (x : V),
        x ∈ (tr.tree ⟨k, Nat.lt_succ_of_le hk⟩).verts →
        ∀ y : V, y ∈ (tr.tree ⟨k, Nat.lt_succ_of_le hk⟩).verts →
          tr.rank x = tr.rank y → tr.rankForest.Reachable x y := by
      intro k
      induction k with
      | zero =>
        intro _ x hx y hy _
        change x ∈ (tr.tree 0).verts at hx
        change y ∈ (tr.tree 0).verts at hy
        rw [tr.tree_zero] at hx hy
        have hxa : x = a := by simpa [SimpleGraph.singletonSubgraph] using hx
        have hya : y = a := by simpa [SimpleGraph.singletonSubgraph] using hy
        rw [hxa, hya]
      | succ k ih =>
        intro hk x hx y hy hxy
        let i : Fin tr.steps := ⟨k, hk⟩
        have hx' : x ∈ (tr.tree i.castSucc).verts ∨
            x ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) := by
          change x ∈ (tr.tree i.succ).verts at hx
          rwa [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)] at hx
        have hy' : y ∈ (tr.tree i.castSucc).verts ∨
            y ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) := by
          change y ∈ (tr.tree i.succ).verts at hy
          rwa [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)] at hy
        by_cases hW2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc)
        · have hx_reach : ∃ x₀ ∈ (tr.tree i.castSucc).verts,
              tr.rankForest.Reachable x x₀ ∧ tr.rank x₀ = tr.rank x := by
            rcases hx' with h | h
            · exact ⟨x, h, Reachable.rfl, rfl⟩
            · refine ⟨tr.expanded i, tr.expanded_mem_verts i, ?_, ?_⟩
              · exact (show tr.rankForest.Adj x (tr.expanded i) from
                  ⟨(tr.outputTree_adj_of_mem_outside h).symm,
                    tr.rank_of_mem_outside_W2 h hW2⟩).reachable
              · exact (tr.rank_of_mem_outside_W2 h hW2).symm
          have hy_reach : ∃ y₀ ∈ (tr.tree i.castSucc).verts,
              tr.rankForest.Reachable y₀ y ∧ tr.rank y₀ = tr.rank y := by
            rcases hy' with h | h
            · exact ⟨y, h, Reachable.rfl, rfl⟩
            · refine ⟨tr.expanded i, tr.expanded_mem_verts i, ?_, ?_⟩
              · exact (show tr.rankForest.Adj (tr.expanded i) y from
                  ⟨tr.outputTree_adj_of_mem_outside h,
                    (tr.rank_of_mem_outside_W2 h hW2).symm⟩).reachable
              · exact (tr.rank_of_mem_outside_W2 h hW2).symm
          obtain ⟨x₀, hx₀, hrx₀, hreqx⟩ := hx_reach
          obtain ⟨y₀, hy₀, hry₀, hreqy⟩ := hy_reach
          exact hrx₀.trans ((ih (Nat.le_of_succ_le hk) x₀ hx₀ y₀ hy₀ (by omega)).trans hry₀)
        · rcases hx' with hx_old | hx_new <;> rcases hy' with hy_old | hy_new
          · exact ih (Nat.le_of_succ_le hk) x hx_old y hy_old hxy
          · have hle := tr.rank_le_maxRank hx_old
            have hry := tr.rank_of_mem_outside_not_W2 hy_new hW2
            omega
          · have hle := tr.rank_le_maxRank hy_old
            have hrx := tr.rank_of_mem_outside_not_W2 hx_new hW2
            omega
          · have hcard : (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)).ncard = 1 := by
              rcases tr.expanded_mem_W2_or_W1_or_W0 i with h2 | h1 | h0
              · exact (hW2 h2).elim
              · exact h1.2.1
              · exact h0.2.1
            obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
            have hxz : x = z := by simpa [hz] using hx_new
            have hyz : y = z := by simpa [hz] using hy_new
            rw [hxz, hyz]
    exact hreach_min tr.steps le_rfl u (tr.verts_last ▸ Set.mem_univ u) v
      (tr.verts_last ▸ Set.mem_univ v) heq

/-- `U = V₀(F)` (`main.tex:400`). -/
theorem uniqueRankSet_eq_isolatedSet_rankForest :
    tr.uniqueRankSet = isolatedSet tr.rankForest := by
  ext v
  rw [mem_uniqueRankSet, mem_isolatedSet_iff_forall_not_adj]
  constructor
  · intro hv w hw
    exact hw.1.ne (hv w hw.2.symm).symm
  · intro hno w hrw
    obtain ⟨p⟩ := tr.rankForest_reachable_iff_rank_eq.mpr hrw.symm
    cases p with
    | nil => rfl
    | cons hadj _ => exact (hno _ hadj).elim

/-- Every connected component of `F` has size `1` (iff it consists of a vertex in `U`) or size
at least `3` (`main.tex:389`). -/
theorem rankForest_comp_ncard_eq_one_or_ge_three (c : tr.rankForest.ConnectedComponent) :
    (c.supp.ncard = 1 ∧ ∃ u ∈ tr.uniqueRankSet, c.supp = {u}) ∨ 3 ≤ c.supp.ncard := by
  obtain ⟨v, hv_eq⟩ := c.exists_rep
  have hv_eq' : tr.rankForest.connectedComponentMk v = c := hv_eq
  have hsupp_eq : c.supp = {w : V | tr.rank w = tr.rank v} := by
    ext w
    change tr.rankForest.connectedComponentMk w = c ↔ tr.rank w = tr.rank v
    rw [← hv_eq', ConnectedComponent.eq, tr.rankForest_reachable_iff_rank_eq]
  by_cases hvU : v ∈ tr.uniqueRankSet
  · have hsing : c.supp = {v} := by
      rw [hsupp_eq]
      ext w
      exact ⟨fun h ↦ hvU w h, fun h ↦ by rw [Set.mem_singleton_iff.mp h]; rfl⟩
    exact Or.inl ⟨by rw [hsing, Set.ncard_singleton], v, hvU, hsing⟩
  · right
    have hex_w2 : ∃ i : Fin tr.steps, tr.expanded i ∈ W2 G (tr.tree i.castSucc) ∧
        tr.rank (tr.expanded i) = tr.rank v := by
      by_cases hr1 : tr.rank v = 1
      · refine ⟨⟨0, tr.steps_pos⟩, ?_, ?_⟩
        · refine ⟨tr.expanded_mem_verts _, ?_⟩
          rw [tr.expanded_zero]
          have hset : outsideNeighbors G (tr.tree (⟨0, tr.steps_pos⟩ : Fin tr.steps).castSucc) a =
              G.neighborSet a := by
            ext x
            simp only [mem_outsideNeighbors, mem_neighborSet]
            change (x ∉ (tr.tree 0).verts ∧ G.Adj a x) ↔ G.Adj a x
            rw [tr.tree_zero]
            exact ⟨fun h ↦ h.2, fun h' ↦
              ⟨by simpa [SimpleGraph.singletonSubgraph] using h'.ne', h'⟩⟩
          rw [hset]
          exact tr.deg_root_ge_two
        · rw [tr.expanded_zero, tr.rank_root, hr1]
      · have hr_gt : 1 < tr.rank v := by have := tr.one_le_rank v; omega
        obtain ⟨i, hi_prev, hi_succ, _, _⟩ := tr.exists_step_creating_rank hr_gt ⟨v, le_rfl⟩
        obtain ⟨x, hx⟩ := tr.outsideNeighbors_expanded_nonempty i
        have hrx : tr.rank x = tr.rank v :=
          (tr.rank_eq_maxRank_succ_of_mem_outside hx).trans hi_succ
        have hx_notU : x ∉ tr.uniqueRankSet := by
          intro hxU
          have hxv : v = x := hxU v hrx.symm
          exact hvU (hxv ▸ hxU)
        have hi_notW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) := by
          intro h2
          rw [tr.maxRank_succ_of_W2 h2] at hi_succ
          omega
        have hlt_ix : tr.rank (tr.expanded i) < tr.rank x := by
          have := tr.rank_le_maxRank (tr.expanded_mem_verts i)
          omega
        have hi_W1 : tr.expanded i ∈ W1 G (tr.tree i.castSucc) :=
          (tr.mem_W1_iff_rank_lt_not_mem_U hx).mpr ⟨hlt_ix, hx_notU⟩
        obtain ⟨_, hcard, x', hx', hx'2⟩ := hi_W1
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
        have hxx' : x' = x := (by simpa [hz] using hx' : x' = z).trans
          (by simpa [hz] using hx : x = z).symm
        rw [hxx'] at hx'2
        rw [← tr.tree_succ i] at hx'2
        have hx_ne : (outsideNeighbors G (tr.tree i.succ) x).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        obtain ⟨hlt_s, hj_exp⟩ := tr.expanded_succ_of_not_W2 hi_notW2 hx hx_ne
        let j : Fin tr.steps := ⟨i.1 + 1, hlt_s⟩
        refine ⟨j, ?_, by rw [hj_exp, hrx]⟩
        rw [hj_exp]
        refine ⟨?_, hx'2⟩
        change x ∈ (tr.tree i.succ).verts
        rw [tr.tree_succ i, verts_expandSubgraph G (tr.expanded_mem_verts i)]
        exact Or.inr hx
    obtain ⟨i, hi_W2, hi_rank⟩ := hex_w2
    have hsub : insert (tr.expanded i) (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) ⊆
        c.supp := by
      rw [hsupp_eq]
      intro w hw
      change tr.rank w = tr.rank v
      rcases hw with rfl | hw_out
      · exact hi_rank
      · rw [tr.rank_of_mem_outside_W2 hw_out hi_W2, hi_rank]
    have hnot_mem : tr.expanded i ∉ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) :=
      fun h ↦ h.1 (tr.expanded_mem_verts i)
    have h3 : 3 ≤ (insert (tr.expanded i)
        (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i))).ncard := by
      rw [Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _)]
      have := hi_W2.2
      omega
    exact h3.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- `k ≥ 1` (`main.tex:386`). -/
theorem one_le_largeCompCount : 1 ≤ tr.largeCompCount := by
  rw [tr.largeCompCount_eq_ncard]
  have hmem : tr.rankForest.connectedComponentMk a ∈
      {c : tr.rankForest.ConnectedComponent | 3 ≤ c.supp.ncard} := by
    rcases tr.rankForest_comp_ncard_eq_one_or_ge_three (tr.rankForest.connectedComponentMk a) with
      ⟨_, u, huU, hsupp⟩ | h3
    · have ha_mem : a ∈ (tr.rankForest.connectedComponentMk a).supp := rfl
      rw [hsupp, Set.mem_singleton_iff] at ha_mem
      exact (tr.root_notMem_uniqueRankSet (ha_mem ▸ huU)).elim
    · exact h3
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩)

/-- The total number of connected components of `F` equals `k + |U|` (`main.tex:449`). -/
theorem card_rankForest_components :
    Nat.card tr.rankForest.ConnectedComponent = tr.largeCompCount + tr.uniqueRankSet.ncard := by
  classical
  have := finite_connectedComponent tr.rankForest
  let big : Set tr.rankForest.ConnectedComponent := {c | 3 ≤ c.supp.ncard}
  let small : Set tr.rankForest.ConnectedComponent := {c | c.supp.ncard = 1}
  have hunion : big ∪ small = Set.univ := by
    ext c
    simp only [Set.mem_union, Set.mem_univ, iff_true, big, small, Set.mem_ofPred_eq]
    rcases tr.rankForest_comp_ncard_eq_one_or_ge_three c with ⟨h1, _⟩ | h3
    · exact Or.inr h1
    · exact Or.inl h3
  have hdisj : Disjoint big small := by
    rw [Set.disjoint_left]
    intro c h3 h1
    simp only [big, small, Set.mem_ofPred_eq] at h3 h1
    omega
  have hsmall_eq : small.ncard = tr.uniqueRankSet.ncard := by
    have himg : tr.rankForest.connectedComponentMk '' tr.uniqueRankSet = small := by
      ext c
      simp only [Set.mem_image, small, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases tr.rankForest_comp_ncard_eq_one_or_ge_three
            (tr.rankForest.connectedComponentMk u) with ⟨h1, _⟩ | h3
        · exact h1
        · exfalso
          have hsupp : (tr.rankForest.connectedComponentMk u).supp = {u} := by
            ext w
            change tr.rankForest.connectedComponentMk w = tr.rankForest.connectedComponentMk u ↔
              w = u
            rw [ConnectedComponent.eq, tr.rankForest_reachable_iff_rank_eq]
            exact ⟨fun h ↦ hu w h, fun h ↦ h ▸ rfl⟩
          rw [hsupp, Set.ncard_singleton] at h3
          omega
      · intro h1
        rcases tr.rankForest_comp_ncard_eq_one_or_ge_three c with ⟨_, u, huU, hsupp⟩ | h3
        · refine ⟨u, huU, ?_⟩
          have hu_mem : u ∈ c.supp := by rw [hsupp]; exact Set.mem_singleton u
          exact hu_mem
        · omega
    rw [← himg]
    exact ncard_image_of_injOn fun x hx y _ hxy ↦
      (hx y (tr.rankForest_reachable_iff_rank_eq.mp (ConnectedComponent.eq.mp hxy)).symm).symm
  calc Nat.card tr.rankForest.ConnectedComponent
      = (Set.univ : Set tr.rankForest.ConnectedComponent).ncard := (Set.ncard_univ _).symm
    _ = (big ∪ small).ncard := by rw [hunion]
    _ = big.ncard + small.ncard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    _ = tr.largeCompCount + tr.uniqueRankSet.ncard := by
      rw [tr.largeCompCount_eq_ncard, hsmall_eq]

/-- Exact leaf-count identity `|L(F)| + 1 = |L(T)| + k` (`main.tex:391-393`), proving
`|L(F)| ≤ |L(T)| + k - 1`. -/
theorem ncard_leafSet_rankForest_add_one :
    (leafSet tr.rankForest).ncard + 1 = (leafSet tr.outputTree).ncard + tr.largeCompCount := by
  classical
  have := Fintype.ofFinite V
  have hET : tr.outputTree.edgeSet.ncard + 1 = Nat.card V := by
    have h1 := tr.isSpanningTree_outputTree.2.card_edgeFinset
    have h2 : tr.outputTree.edgeSet.ncard = tr.outputTree.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [h2, Nat.card_eq_fintype_card]
    exact h1
  have hEF := card_edgeSet_add_components_of_isAcyclic tr.isAcyclic_rankForest
  rw [tr.card_rankForest_components] at hEF
  have hsubE : tr.rankForest.edgeSet ⊆ tr.outputTree.edgeSet :=
    SimpleGraph.edgeSet_mono tr.rankForest_le_outputTree
  have hdiffE : (tr.outputTree.edgeSet \ tr.rankForest.edgeSet).ncard + 1 =
      tr.largeCompCount + tr.uniqueRankSet.ncard := by
    have hcard_diff := Set.ncard_sdiff hsubE (Set.toFinite _)
    have hk1 := tr.one_le_largeCompCount
    omega
  let crossParents : Set V := (leafSet tr.rankForest \ leafSet tr.outputTree) ∪
      (tr.uniqueRankSet \ leafSet tr.outputTree)
  have hbij : (tr.outputTree.edgeSet \ tr.rankForest.edgeSet).ncard = crossParents.ncard := by
    have hchar : ∀ x ∈ crossParents, ∃! y : V, y ≠ a ∧ tr.parent y = x ∧ tr.rank x < tr.rank y := by
      intro x hx
      have hx_not_leaf : x ∉ leafSet tr.outputTree := by
        rcases hx with h | h <;> exact h.2
      have hx_exp : ∃ i : Fin tr.steps, tr.expanded i = x := by
        by_contra hno
        push Not at hno
        exact hx_not_leaf (tr.mem_leafSet_outputTree_iff_not_expanded.mpr hno)
      obtain ⟨i, hi⟩ := hx_exp
      have hnotW2 : tr.expanded i ∉ W2 G (tr.tree i.castSucc) := by
        intro hW2
        have hsub : outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) ⊆
            tr.rankForest.neighborSet x := by
          intro w hw
          refine ⟨hi ▸ tr.outputTree_adj_of_mem_outside hw, ?_⟩
          rw [tr.rank_of_mem_outside_W2 hw hW2, hi]
        have h2 : 2 ≤ (tr.rankForest.neighborSet x).ncard :=
          hW2.2.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
        rcases hx with ⟨hL, _⟩ | ⟨hU, _⟩
        · rw [mem_leafSet] at hL; omega
        · rw [tr.uniqueRankSet_eq_isolatedSet_rankForest, mem_isolatedSet] at hU; omega
      have hcard1 : (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)).ncard = 1 := by
        rcases tr.expanded_mem_W2_or_W1_or_W0 i with h2 | h1 | h0
        · exact (hnotW2 h2).elim
        · exact h1.2.1
        · exact h0.2.1
      obtain ⟨y, hsing⟩ := Set.ncard_eq_one.mp hcard1
      have hy_out : y ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) := by
        rw [hsing]; exact Set.mem_singleton y
      have hya : y ≠ a := fun h ↦ hy_out.1 (h ▸ tr.root_mem_verts i.castSucc)
      have hpy : tr.parent y = x := (tr.parent_eq_expanded_of_mem_outside hy_out).trans hi
      have hrxy : tr.rank x < tr.rank y := by
        rw [tr.rank_of_mem_outside_not_W2 hy_out hnotW2, ← hi]
        have := tr.rank_le_maxRank (tr.expanded_mem_verts i)
        omega
      refine ⟨y, ⟨hya, hpy, hrxy⟩, fun z ⟨hza, hpz, _⟩ ↦ ?_⟩
      have hz_out : z ∈ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) :=
        tr.mem_outside_iff_parent.mpr ⟨hza, hpz.trans hi.symm⟩
      simpa [hsing] using hz_out
    let f : V → Sym2 V := fun x ↦
      if hx : x ∈ crossParents then s(x, (hchar x hx).choose) else s(a, a)
    have himg : f '' crossParents = tr.outputTree.edgeSet \ tr.rankForest.edgeSet := by
      ext e
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [f, hx, ↓reduceDIte]
        obtain ⟨hya, hpy, hrxy⟩ := (hchar x hx).choose_spec.1
        have hadj : tr.outputTree.Adj x (hchar x hx).choose :=
          (hpy ▸ tr.adj_parent hya).symm
        exact ⟨hadj, fun hF ↦ (ne_of_lt hrxy) hF.2⟩
      · intro ⟨heT, heNotF⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxyT : tr.outputTree.Adj x y := heT
          have hneq : tr.rank x ≠ tr.rank y := fun h ↦ heNotF ⟨hxyT, h⟩
          rcases tr.outputTree_adj_iff_parent.mp hxyT with ⟨hxa, hpx⟩ | ⟨hya, hpy⟩
          · have hryx : tr.rank y < tr.rank x :=
              lt_of_le_of_ne (hpx ▸ tr.rank_parent_le hxa) hneq.symm
            have hy_not_V2 : y ∉ internalSet tr.rankForest := fun h2 ↦
              not_lt.mpr (tr.lemma3_rank_ge_of_mem_V2 (tr.outputTree_le hxyT.symm) h2) hryx
            have hy_not_LT : y ∉ leafSet tr.outputTree := by
              obtain ⟨i, hi_exp, _⟩ := tr.expanded_of_parent hxa
              intro hL
              exact tr.mem_leafSet_outputTree_iff_not_expanded.mp hL i (hi_exp.trans hpx)
            have hy_cross : y ∈ crossParents := by
              rcases mem_isolated_or_leaf_or_internal tr.rankForest y with h0 | h1 | h2
              · exact Or.inr ⟨tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0, hy_not_LT⟩
              · exact Or.inl ⟨h1, hy_not_LT⟩
              · exact (hy_not_V2 h2).elim
            refine ⟨y, hy_cross, ?_⟩
            simp only [f, hy_cross, ↓reduceDIte]
            have hch : (hchar y hy_cross).choose = x :=
              ((hchar y hy_cross).choose_spec.2 x ⟨hxa, hpx, hryx⟩).symm
            rw [hch, Sym2.eq_swap]
          · have hrxy : tr.rank x < tr.rank y :=
              lt_of_le_of_ne (hpy ▸ tr.rank_parent_le hya) hneq
            have hx_not_V2 : x ∉ internalSet tr.rankForest := fun h2 ↦
              not_lt.mpr (tr.lemma3_rank_ge_of_mem_V2 (tr.outputTree_le hxyT) h2) hrxy
            have hx_not_LT : x ∉ leafSet tr.outputTree := by
              obtain ⟨i, hi_exp, _⟩ := tr.expanded_of_parent hya
              intro hL
              exact tr.mem_leafSet_outputTree_iff_not_expanded.mp hL i (hi_exp.trans hpy)
            have hx_cross : x ∈ crossParents := by
              rcases mem_isolated_or_leaf_or_internal tr.rankForest x with h0 | h1 | h2
              · exact Or.inr ⟨tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0, hx_not_LT⟩
              · exact Or.inl ⟨h1, hx_not_LT⟩
              · exact (hx_not_V2 h2).elim
            refine ⟨x, hx_cross, ?_⟩
            simp only [f, hx_cross, ↓reduceDIte]
            have hch : (hchar x hx_cross).choose = y :=
              ((hchar x hx_cross).choose_spec.2 y ⟨hya, hpy, hrxy⟩).symm
            rw [hch]
    rw [← himg]
    refine ncard_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
    simp only [f, hx₁, hx₂, ↓reduceDIte] at heq
    obtain ⟨_, _, hr₁⟩ := (hchar x₁ hx₁).choose_spec.1
    obtain ⟨_, _, hr₂⟩ := (hchar x₂ hx₂).choose_spec.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h1' := congrArg tr.rank h1
      have h2' := congrArg tr.rank h2
      omega
  have hdisj_cp : Disjoint (leafSet tr.rankForest \ leafSet tr.outputTree)
      (tr.uniqueRankSet \ leafSet tr.outputTree) := by
    rw [tr.uniqueRankSet_eq_isolatedSet_rankForest]
    exact (leafSet_disjoint_isolatedSet tr.rankForest).mono Set.sdiff_subset Set.sdiff_subset
  have hcp_card : crossParents.ncard =
      (leafSet tr.rankForest \ leafSet tr.outputTree).ncard +
      (tr.uniqueRankSet \ leafSet tr.outputTree).ncard :=
    Set.ncard_union_eq hdisj_cp (Set.toFinite _) (Set.toFinite _)
  have hLT_diff : leafSet tr.outputTree \ leafSet tr.rankForest =
      tr.uniqueRankSet ∩ leafSet tr.outputTree := by
    ext v
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro ⟨hvT, hvNotF⟩
      rcases mem_isolated_or_leaf_or_internal tr.rankForest v with h0 | h1 | h2
      · exact ⟨tr.uniqueRankSet_eq_isolatedSet_rankForest.symm ▸ h0, hvT⟩
      · exact (hvNotF h1).elim
      · exfalso
        have hsub : tr.rankForest.neighborSet v ⊆ tr.outputTree.neighborSet v := fun _ hw ↦ hw.1
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [mem_internalSet] at h2
        rw [mem_leafSet] at hvT
        omega
    · rintro ⟨hvU, hvT⟩
      refine ⟨hvT, fun hvF ↦ ?_⟩
      rw [tr.uniqueRankSet_eq_isolatedSet_rankForest] at hvU
      exact Set.disjoint_left.mp (leafSet_disjoint_isolatedSet tr.rankForest) hvF hvU
  have hLF_split := ncard_sdiff_add_ncard_inter (leafSet tr.rankForest) (leafSet tr.outputTree)
  have hLT_split := ncard_sdiff_add_ncard_inter (leafSet tr.outputTree) (leafSet tr.rankForest)
  have hU_split := ncard_sdiff_add_ncard_inter tr.uniqueRankSet (leafSet tr.outputTree)
  rw [Set.inter_comm (leafSet tr.outputTree) (leafSet tr.rankForest)] at hLT_split
  rw [hLT_diff] at hLT_split
  omega

/-- Each large component `F_i` (`|V(F_i)| ≥ 3`) satisfies `|V(F_i)| ≤ 2 |L(F_i)| - 1`
(`main.tex:396-397`). -/
theorem ncard_largeComp_le_two_mul_leaves (c : tr.rankForest.ConnectedComponent)
    (hc : 3 ≤ c.supp.ncard) :
    c.supp.ncard + 1 ≤ 2 * (c.supp ∩ leafSet tr.rankForest).ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v_rep, hv_eq⟩ := c.exists_rep
  have hv_eq' : tr.rankForest.connectedComponentMk v_rep = c := hv_eq
  let S := c.supp
  have hv_mem : v_rep ∈ S := hv_eq'
  have hS_eq : ∀ w : V, w ∈ S ↔ tr.rank w = tr.rank v_rep := by
    intro w
    change tr.rankForest.connectedComponentMk w = c ↔ tr.rank w = tr.rank v_rep
    rw [← hv_eq', ConnectedComponent.eq, tr.rankForest_reachable_iff_rank_eq]
  have hS_tree : (tr.rankForest.induce S).IsTree := by
    have : Nonempty S := ⟨⟨v_rep, hv_mem⟩⟩
    refine ⟨⟨fun x y ↦ ?_⟩, fun x p hp ↦ ?_⟩
    · have hxy : tr.rankForest.Reachable x.1 y.1 :=
        tr.rankForest_reachable_iff_rank_eq.mpr
          (((hS_eq x.1).mp x.2).trans ((hS_eq y.1).mp y.2).symm)
      obtain ⟨p⟩ := hxy
      have hlift : ∀ {a₁ b₁ : V} (q : tr.rankForest.Walk a₁ b₁),
          (ha : a₁ ∈ S) → (hb : b₁ ∈ S) →
          (tr.rankForest.induce S).Reachable ⟨a₁, ha⟩ ⟨b₁, hb⟩ := by
        intro a₁ b₁ q
        induction q with
        | nil => intro _ _; exact Reachable.rfl
        | @cons x₁ y₁ z₁ hxy q' ih =>
          intro hx hz
          have hy : y₁ ∈ S := (ConnectedComponent.sound hxy.symm.reachable).trans hx
          exact (show (tr.rankForest.induce S).Adj ⟨x₁, hx⟩ ⟨y₁, hy⟩ from hxy).reachable.trans
            (ih hy hz)
      exact hlift p x.2 y.2
    · exact tr.isAcyclic_rankForest (p.map (Embedding.induce S).toHom)
        (hp.map Subtype.val_injective)
  have hex_root : ∃ v₀ ∈ S, ∀ u ∈ S, u ≠ v₀ →
      (tr.rankForest.neighborSet u).ncard = 1 ∨ 3 ≤ (tr.rankForest.neighborSet u).ncard := by
    have hr_rep := tr.one_le_rank v_rep
    have hex_v0 : ∃ v₀ ∈ S, v₀ = a ∨ tr.rank (tr.parent v₀) < tr.rank v₀ := by
      by_cases h1 : tr.rank v_rep = 1
      · refine ⟨a, (hS_eq a).mpr (by rw [tr.rank_root, h1]), Or.inl rfl⟩
      · obtain ⟨i, hi_prev, hi_succ, _, _⟩ :=
          tr.exists_step_creating_rank (by omega : 1 < tr.rank v_rep) ⟨v_rep, le_rfl⟩
        obtain ⟨v₀, hv₀⟩ := tr.outsideNeighbors_expanded_nonempty i
        have hrv₀ : tr.rank v₀ = tr.rank v_rep :=
          (tr.rank_eq_maxRank_succ_of_mem_outside hv₀).trans hi_succ
        refine ⟨v₀, (hS_eq v₀).mpr hrv₀, Or.inr ?_⟩
        rw [tr.parent_eq_expanded_of_mem_outside hv₀]
        have := tr.rank_le_maxRank (tr.expanded_mem_verts i)
        omega
    obtain ⟨v₀, hv₀S, hv₀_cond⟩ := hex_v0
    refine ⟨v₀, hv₀S, fun u huS huv₀ ↦ ?_⟩
    have hua : u ≠ a := by
      intro hua_eq
      rcases hv₀_cond with hv₀a | hlt
      · exact huv₀ (hua_eq.trans hv₀a.symm)
      · have hru : tr.rank v₀ = 1 := by
          have h1 := (hS_eq v₀).mp hv₀S
          have h2 := (hS_eq a).mp (hua_eq ▸ huS)
          rw [tr.rank_root] at h2
          omega
        have := tr.one_le_rank (tr.parent v₀)
        omega
    have hpu_rank : tr.rank (tr.parent u) = tr.rank u := by
      by_contra hne
      have hlt : tr.rank (tr.parent u) < tr.rank u :=
        lt_of_le_of_ne (tr.rank_parent_le hua) hne
      obtain ⟨iu, hiu_exp, hiu_out⟩ := tr.expanded_of_parent hua
      have hiu_notW2 : tr.expanded iu ∉ W2 G (tr.tree iu.castSucc) := by
        rw [tr.mem_W2_iff_rank_eq hiu_out, hiu_exp]; omega
      have hr_eq : tr.rank v₀ = tr.rank u :=
        ((hS_eq v₀).mp hv₀S).trans ((hS_eq u).mp huS).symm
      rcases hv₀_cond with rfl | hv₀_lt
      · rw [tr.rank_root] at hr_eq
        have := tr.one_le_rank (tr.parent u)
        omega
      · have hv₀a : v₀ ≠ a := by
          intro h; rw [h, tr.parent_root] at hv₀_lt; omega
        obtain ⟨iv, hiv_exp, hiv_out⟩ := tr.expanded_of_parent hv₀a
        have hiv_notW2 : tr.expanded iv ∉ W2 G (tr.tree iv.castSucc) := by
          rw [tr.mem_W2_iff_rank_eq hiv_out, hiv_exp]; omega
        have hiuv : iu = iv := by
          by_contra hne_step
          rcases lt_or_gt_of_ne hne_step with h1 | h2
          · have hstep : tr.maxRank iu.succ + 1 ≤ tr.maxRank iv.succ := by
              have hmono := tr.maxRank_mono (show iu.succ ≤ iv.castSucc from h1)
              rw [tr.maxRank_succ_of_not_W2 hiv_notW2]
              omega
            rw [← tr.rank_eq_maxRank_succ_of_mem_outside hiu_out,
              ← tr.rank_eq_maxRank_succ_of_mem_outside hiv_out] at hstep
            omega
          · have hstep : tr.maxRank iv.succ + 1 ≤ tr.maxRank iu.succ := by
              have hmono := tr.maxRank_mono (show iv.succ ≤ iu.castSucc from h2)
              rw [tr.maxRank_succ_of_not_W2 hiu_notW2]
              omega
            rw [← tr.rank_eq_maxRank_succ_of_mem_outside hiu_out,
              ← tr.rank_eq_maxRank_succ_of_mem_outside hiv_out] at hstep
            omega
        subst hiuv
        have hcard1 : (outsideNeighbors G (tr.tree iu.castSucc) (tr.expanded iu)).ncard = 1 := by
          rcases tr.expanded_mem_W2_or_W1_or_W0 iu with h2 | h1 | h0
          · exact (hiu_notW2 h2).elim
          · exact h1.2.1
          · exact h0.2.1
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard1
        have huz : u = z := by simpa [hz] using hiu_out
        have hvz : v₀ = z := by simpa [hz] using hiv_out
        exact huv₀ (huz.trans hvz.symm)
    by_cases hW2_u : ∃ i : Fin tr.steps, tr.expanded i = u ∧
        tr.expanded i ∈ W2 G (tr.tree i.castSucc)
    · right
      obtain ⟨i, hi_exp, hi_W2⟩ := hW2_u
      have hsub : insert (tr.parent u) (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)) ⊆
          tr.rankForest.neighborSet u := by
        intro w hw
        rcases hw with rfl | hw_out
        · exact ⟨tr.adj_parent hua, hpu_rank.symm⟩
        · refine ⟨hi_exp ▸ tr.outputTree_adj_of_mem_outside hw_out, ?_⟩
          rw [tr.rank_of_mem_outside_W2 hw_out hi_W2, hi_exp]
      have hp_not_out : tr.parent u ∉ outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i) := by
        intro hp_out
        have hp_mem : tr.parent u ∈ (tr.tree i.castSucc).verts := by
          obtain ⟨j, hj_exp, hj_out⟩ := tr.expanded_of_parent hua
          have hj_lt : j < i := by
            by_contra hge
            exact hj_out.1 (tr.verts_mono (not_lt.mp hge) (hi_exp ▸ tr.expanded_mem_verts i))
          exact tr.verts_mono (le_of_lt hj_lt) (hj_exp ▸ tr.expanded_mem_verts j)
        exact hp_out.1 hp_mem
      calc 3 ≤ 1 + (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i)).ncard := by
            have := hi_W2.2; omega
        _ = (insert (tr.parent u)
            (outsideNeighbors G (tr.tree i.castSucc) (tr.expanded i))).ncard := by
            rw [Set.ncard_insert_of_notMem hp_not_out (Set.toFinite _)]; omega
        _ ≤ (tr.rankForest.neighborSet u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    · left
      have heq_p : tr.rankForest.neighborSet u = {tr.parent u} := by
        ext w
        simp only [mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · intro hw
          rcases tr.outputTree_adj_iff_parent.mp hw.1 with ⟨_, hpu⟩ | ⟨hwa, hpw⟩
          · exact hpu.symm
          · obtain ⟨i, hi_exp, hi_out⟩ := tr.expanded_of_parent hwa
            have hi_u : tr.expanded i = u := hi_exp.trans hpw
            have hi_W2 : tr.expanded i ∈ W2 G (tr.tree i.castSucc) :=
              (tr.mem_W2_iff_rank_eq hi_out).mpr (hi_u.symm ▸ hw.2)
            exact (hW2_u ⟨i, hi_u, hi_W2⟩).elim
        · rintro rfl
          exact ⟨tr.adj_parent hua, hpu_rank.symm⟩
      rw [heq_p, Set.ncard_singleton]
  obtain ⟨v₀, hv₀S, hv₀_deg⟩ := hex_root
  let H := tr.rankForest.induce S
  have hdeg_eq : ∀ x : S, H.degree x = (tr.rankForest.neighborSet x.1).ncard := by
    intro x
    rw [← ncard_neighborSet_eq_degree]
    have himg : Subtype.val '' H.neighborSet x = tr.rankForest.neighborSet x.1 := by
      ext w
      simp only [Set.mem_image, mem_neighborSet]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hw
        have hwS : w ∈ S := (ConnectedComponent.sound hw.symm.reachable).trans x.2
        exact ⟨⟨w, hwS⟩, hw, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hhand : ∑ x : S, H.degree x = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeFinset.card + 1 = Fintype.card S := hS_tree.card_edgeFinset
  have hcardS : Fintype.card S = S.ncard := (ncard_eq_fintype_card S).symm
  let L_S : Finset S := Finset.univ.filter fun x : S ↦ H.degree x = 1
  have hLS_card : L_S.card = (S ∩ leafSet tr.rankForest).ncard := by
    have himg : Subtype.val '' (L_S : Set S) = S ∩ leafSet tr.rankForest := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        L_S, Set.mem_inter_iff, mem_leafSet]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, by rwa [← hdeg_eq x]⟩
      · rintro ⟨hwS, hw1⟩
        exact ⟨⟨w, hwS⟩, by rwa [hdeg_eq], rfl⟩
    rw [← Set.ncard_coe_finset L_S, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdeg_pos : ∀ x : S, 1 ≤ H.degree x := by
    intro x
    have hcard2 : 2 ≤ Fintype.card S := by rw [hcardS]; exact le_trans (by omega) hc
    exact hS_tree.one_le_degree hcard2 x
  have hsum_lb : 3 * Fintype.card S ≤ (∑ x : S, H.degree x) + 2 * L_S.card + 1 := by
    have hpt : ∀ x : S, 3 ≤ H.degree x + (if x ∈ L_S then 2 else 0) +
        (if x = ⟨v₀, hv₀S⟩ then 1 else 0) := by
      intro x
      by_cases hxL : x ∈ L_S
      · have hd1 : H.degree x = 1 := (Finset.mem_filter.mp hxL).2
        simp only [hxL, ↓reduceIte]; omega
      · by_cases hxv : x = ⟨v₀, hv₀S⟩
        · subst hxv
          have hd1 : H.degree ⟨v₀, hv₀S⟩ ≠ 1 :=
            fun h ↦ hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hdp := hdeg_pos ⟨v₀, hv₀S⟩
          simp only [hxL, ↓reduceIte]; omega
        · have hne : x.1 ≠ v₀ := fun h ↦ hxv (Subtype.ext h)
          rcases hv₀_deg x.1 x.2 hne with h1 | h3
          · rw [← hdeg_eq x] at h1
            exact (hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)).elim
          · rw [← hdeg_eq x] at h3
            simp only [hxL, hxv, ↓reduceIte]; omega
    have hsum_pt := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset S)) ↦ hpt x
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hsum_pt
    omega
  change S.ncard + 1 ≤ 2 * (S ∩ leafSet tr.rankForest).ncard
  omega

/-- Combined upper bound from Section 3 (`main.tex:403-407`):
`n - |U| ≤ 2 |L(T)| + k - 2` (written subtraction-free in `ℕ`: `n + 2 ≤ 2|L(T)| + |U| + k`). -/
theorem card_verts_sub_U_bound :
    Nat.card V + 2 ≤ 2 * (leafSet tr.outputTree).ncard + tr.uniqueRankSet.ncard +
      tr.largeCompCount := by
  classical
  have := Fintype.ofFinite V
  have := finite_connectedComponent tr.rankForest
  have := Fintype.ofFinite tr.rankForest.ConnectedComponent
  let big : Finset tr.rankForest.ConnectedComponent :=
    Finset.univ.filter fun c ↦ 3 ≤ c.supp.ncard
  let small : Finset tr.rankForest.ConnectedComponent :=
    Finset.univ.filter fun c ↦ c.supp.ncard = 1
  have hdisj : Disjoint big small := by
    rw [Finset.disjoint_left]
    intro c h3 h1
    simp only [big, small, Finset.mem_filter, Finset.mem_univ, true_and] at h3 h1
    omega
  have hunion : big ∪ small = Finset.univ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, big, small, Finset.mem_filter,
      true_and]
    rcases tr.rankForest_comp_ncard_eq_one_or_ge_three c with ⟨h1, _⟩ | h3
    · exact Or.inr h1
    · exact Or.inl h3
  have hbig_card : big.card = tr.largeCompCount := by
    rw [tr.largeCompCount_eq_ncard, ← Set.ncard_coe_finset]
    congr 1; ext c; simp [big]
  have hsmall_card : small.card = tr.uniqueRankSet.ncard := by
    have htot := tr.card_rankForest_components
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← Nat.card_eq_fintype_card, hbig_card] at hsum
    omega
  have hsum_all : ∑ c : tr.rankForest.ConnectedComponent, c.supp.ncard = Nat.card V := by
    have h1 : ∑ c : tr.rankForest.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun p ↦ p.2.1
          invFun := fun v ↦ ⟨tr.rankForest.connectedComponentMk v, ⟨v, rfl⟩⟩
          left_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
            have hc : tr.rankForest.connectedComponentMk v = c := hv
            subst hc; rfl
          right_inv := fun _ ↦ rfl }
    rw [Nat.card_eq_fintype_card, ← h1]
    exact Finset.sum_congr rfl fun c _ ↦ ncard_eq_fintype_card c.supp
  have hpart : ∑ c : tr.rankForest.ConnectedComponent, c.supp.ncard =
      (∑ c ∈ big, c.supp.ncard) + (∑ c ∈ small, c.supp.ncard) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_small : ∑ c ∈ small, c.supp.ncard = tr.uniqueRankSet.ncard := by
    calc ∑ c ∈ small, c.supp.ncard = ∑ _c ∈ small, 1 :=
          Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ = small.card := by simp
      _ = tr.uniqueRankSet.ncard := hsmall_card
  have hsum_leaves : ∑ c ∈ big, (c.supp ∩ leafSet tr.rankForest).ncard =
      (leafSet tr.rankForest).ncard := by
    have hall : ∑ c : tr.rankForest.ConnectedComponent, (c.supp ∩ leafSet tr.rankForest).ncard =
        (leafSet tr.rankForest).ncard := by
      have h1 : ∑ c : tr.rankForest.ConnectedComponent,
          Fintype.card (c.supp ∩ leafSet tr.rankForest : Set V) =
          Fintype.card (leafSet tr.rankForest) := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
            invFun := fun v ↦ ⟨tr.rankForest.connectedComponentMk v.1, ⟨v.1, rfl, v.2⟩⟩
            left_inv := fun ⟨c, ⟨v, hv1, hv2⟩⟩ ↦ by
              have hc : tr.rankForest.connectedComponentMk v = c := hv1
              subst hc; rfl
            right_inv := fun _ ↦ rfl }
      rw [ncard_eq_fintype_card (leafSet tr.rankForest), ← h1]
      exact Finset.sum_congr rfl fun c _ ↦
        ncard_eq_fintype_card (c.supp ∩ leafSet tr.rankForest)
    rw [← hall]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    rcases tr.rankForest_comp_ncard_eq_one_or_ge_three c with ⟨_, u, huU, hsupp⟩ | h3
    · rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      intro w ⟨hwc, hwL⟩
      rw [hsupp, Set.mem_singleton_iff] at hwc
      subst hwc
      rw [tr.uniqueRankSet_eq_isolatedSet_rankForest] at huU
      exact Set.disjoint_left.mp (leafSet_disjoint_isolatedSet tr.rankForest) hwL huU
    · exact (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)).elim
  have hsum_big : (∑ c ∈ big, c.supp.ncard) + big.card ≤
      2 * (leafSet tr.rankForest).ncard := by
    have hle := Finset.sum_le_sum fun c (hc : c ∈ big) ↦
      tr.ncard_largeComp_le_two_mul_leaves c (Finset.mem_filter.mp hc).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
      hsum_leaves] at hle
    exact hle
  have hleaf_id := tr.ncard_leafSet_rankForest_add_one
  omega

end TreeAlgoTrace

end Papers.arxiv_2303_03125
