module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring
public import Papers.arxiv_2303_02611.Preparations
import PaperLib.Combinatorics.SimpleGraph.EdgeLabelingGlue
import Papers.arxiv_2303_02611.BasicSituations
import Papers.arxiv_2303_02611.Rearranging

/-!
# Even-Blue Reduction Cases for Theorem 1

Formalizes the even-`|B|` case reductions from the proof of Theorem 1 in Ralph Keusch,
*A Solution to the 1-2-3 Conjecture* (`arXiv:2303.02611`,
`123ConjectureRevisedVersion.tex`, lines 400–416), under standard
Lean axioms:

1. **Main reduction (`exists_edgeWeighting_of_even_blue`)**: given adjacent vertices `x, y` with
   `3 ≤ (G.neighborSet x).ncard`, `2 ≤ (G.neighborSet y).ncard`, a good `R`-`B`-partition `(R, B)`
   of `G[V \ {x, y}]` (with `Even B.ncard`), and a neighbor `z_x ∈ N(x) ∩ B`, the graph `G`
   admits a vertex-coloring `3`-edge-weighting, covering all six subcases:
   - `N(x) ∩ R ≠ ∅` and `N(y) ∩ R ≠ ∅` (add `x, y` to `B`, apply `BasicSituations`),
   - `N(x) ∩ R ≠ ∅` and `N(y) ∩ R = ∅` (add `y` to `R`, apply `remaining_vertex` at `x`),
   - `N(x) ∩ R = ∅` and `N(y) ∩ R = ∅` (add `y` to `R`, apply `rearranging` at `x`),
   - `N(x) ∩ R = ∅`, `N(y) ∩ R ≠ ∅`, `N(y) ∩ B ≠ ∅` (add `x` to `R`, `remaining_vertex` at `y`),
   - `N(x) ∩ R = ∅`, `N(y) ∩ B = ∅`, `Even deg(y)` (add `x` to `R`, `remaining_vertex` at `y`),
   - `N(x) ∩ R = ∅`, `N(y) ∩ B = ∅`, `Odd deg(y)` (auxiliary graph `Gtilde` replacing `{x, y}`
     and `{y, z_y}` by `{x, z_y}`, lifting the weighting and repairing at most one `x`-`y`
     conflict along an odd-weighted edge incident to `y`).
2. **Concrete `[Nontrivial]` witnesses**: explicit instantiations on `6`-vertex and `5`-vertex
   graphs exercising the auxiliary-graph switching subcase and the cycle-rearranging subcase.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Private Structural Helpers and Subcase Reductions -/

section Helpers

variable {V : Type*}

private lemma exists_neighbor_ne_singleton [Finite V] {G : SimpleGraph V} {v a : V}
    (hdeg : 2 ≤ (G.neighborSet v).ncard) : ∃ w : V, G.Adj v w ∧ w ≠ a := by
  have hnot : ¬ G.neighborSet v ⊆ {a} := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle; omega
  obtain ⟨w, hw, hwa⟩ := Set.not_subset.mp hnot
  exact ⟨w, hw, hwa⟩

private lemma exists_neighbor_ne_pair [Finite V] {G : SimpleGraph V} {v a b : V}
    (hdeg : 3 ≤ (G.neighborSet v).ncard) : ∃ w : V, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  have hnot : ¬ G.neighborSet v ⊆ {a, b} := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({a, b} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])
    omega
  obtain ⟨w, hw, hwab⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwab
  exact ⟨w, hw, hwab.1, hwab.2⟩

private lemma isGoodRBPartition_induce_insert_left [Finite V] {G : SimpleGraph V} {vDel vIns : V}
    (hne : vDel ≠ vIns) {R B : Set V}
    (hRB_sub : R ∪ B ⊆ ({vDel, vIns}ᶜ : Set V))
    (hRB : IsGoodRBPartition (G.induce ({vDel, vIns}ᶜ : Set V))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B))
    (hR_nadj : G.neighborSet vIns ∩ R = ∅)
    (hB_adj : (G.neighborSet vIns ∩ B).Nonempty) :
    R ∪ B ⊆ ({vDel}ᶜ : Set V) ∧
      insert vIns R ∪ B ⊆ ({vDel}ᶜ : Set V) ∧
      IsGoodRBPartition (G.induce ({vDel}ᶜ : Set V))
        (Subtype.val ⁻¹' insert vIns R) (Subtype.val ⁻¹' B) := by
  have hR_sub : R ⊆ ({vDel, vIns}ᶜ : Set V) := Set.subset_union_left.trans hRB_sub
  have hB_sub : B ⊆ ({vDel, vIns}ᶜ : Set V) := Set.subset_union_right.trans hRB_sub
  obtain ⟨hdisj, hunion, hR_ind, hconn, hBeven⟩ :=
    (isGoodRBPartition_induce_iff hR_sub hB_sub).mp hRB
  have hsub_compl : ({vDel, vIns}ᶜ : Set V) ⊆ ({vDel}ᶜ : Set V) := fun u hu h ↦
    hu (Or.inl (Set.mem_singleton_iff.mp h))
  have hRB_del : R ∪ B ⊆ ({vDel}ᶜ : Set V) := hRB_sub.trans hsub_compl
  have hR'_sub : insert vIns R ⊆ ({vDel}ᶜ : Set V) :=
    Set.insert_subset (fun h ↦ hne h.symm) (hR_sub.trans hsub_compl)
  have hB_del : B ⊆ ({vDel}ᶜ : Set V) := hB_sub.trans hsub_compl
  have hvIns_not_R : vIns ∉ R := fun h ↦ hR_sub h (by simp)
  have hvIns_not_B : vIns ∉ B := fun h ↦ hB_sub h (by simp)
  refine ⟨hRB_del, Set.union_subset hR'_sub hB_del,
    (isGoodRBPartition_induce_iff hR'_sub hB_del).mpr ⟨?_, ?_, ?_, ?_, hBeven⟩⟩
  · exact Set.disjoint_insert_left.mpr ⟨hvIns_not_B, hdisj⟩
  · ext u
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | huR) | huB)
      · exact hne.symm
      · exact hsub_compl (hR_sub huR)
      · exact hsub_compl (hB_sub huB)
    · intro hu
      by_cases huv : u = vIns
      · exact Or.inl (Or.inl huv)
      · have hu_pair : u ∈ ({vDel, vIns}ᶜ : Set V) := by simp [hu, huv]
        rw [← hunion] at hu_pair
        rcases hu_pair with huR | huB
        · exact Or.inl (Or.inr huR)
        · exact Or.inr huB
  · rw [isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hR_ind, fun r hr _ ↦ ?_⟩
    have hna : ¬ G.Adj vIns r := fun hadj ↦ by
      have hmem : r ∈ G.neighborSet vIns ∩ R := ⟨hadj, hr⟩
      rw [hR_nadj] at hmem
      exact hmem
    exact ⟨hna, fun hadj ↦ hna hadj.symm⟩
  · obtain ⟨b₀, hb₀N, hb₀B⟩ := hB_adj
    have hb₀_pair : b₀ ∈ ({vDel, vIns}ᶜ : Set V) := hB_sub hb₀B
    have hb₀_del : b₀ ∈ ({vDel}ᶜ : Set V) := hsub_compl hb₀_pair
    let H := (G.between (insert vIns R) B).induce ({vDel}ᶜ : Set V)
    let φ : (G.between R B).induce ({vDel, vIns}ᶜ : Set V) →g H :=
      ⟨fun u ↦ ⟨u.1, hsub_compl u.2⟩, fun {u v} huv ↦ by
        refine ⟨huv.1, ?_⟩
        rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
        · exact Or.inl ⟨Or.inr huR, hvB⟩
        · exact Or.inr ⟨huB, Or.inr hvR⟩⟩
    have hvIns_reach : H.Reachable ⟨vIns, fun h ↦ hne h.symm⟩ ⟨b₀, hb₀_del⟩ :=
      Adj.reachable ⟨hb₀N, Or.inl ⟨Or.inl rfl, hb₀B⟩⟩
    have hreach_b₀ : ∀ w : ({vDel}ᶜ : Set V), H.Reachable w ⟨b₀, hb₀_del⟩ := fun ⟨w, hw⟩ ↦ by
      by_cases hw_ins : w = vIns
      · subst hw_ins; exact hvIns_reach
      · have hw_pair : w ∈ ({vDel, vIns}ᶜ : Set V) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hw, hw_ins⟩
        obtain ⟨q⟩ := hconn ⟨w, hw_pair⟩ ⟨b₀, hb₀_pair⟩
        exact ⟨q.map φ⟩
    exact @Connected.mk _ H (fun u v ↦ (hreach_b₀ u).trans (hreach_b₀ v).symm)
      ⟨⟨b₀, hb₀_del⟩⟩

private lemma sym2_self_ne {a b u : V} (hab : a ≠ b) : s(u, u) ≠ s(a, b) :=
  fun h ↦ hab (by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)

private lemma partition_insert_pair [Finite V] {x y : V} (hxy : x ≠ y) {R B : Set V}
    (hdisj : Disjoint R B) (hunion : R ∪ B = ({x, y}ᶜ : Set V))
    (hR_sub : R ⊆ ({x, y}ᶜ : Set V)) (hB_sub : B ⊆ ({x, y}ᶜ : Set V)) (hBeven : Even B.ncard) :
    Disjoint R (insert x (insert y B)) ∧ R ∪ insert x (insert y B) = Set.univ ∧
      Even (insert x (insert y B)).ncard := by
  have hx_not_R : x ∉ R := fun h ↦ hR_sub h (by simp)
  have hy_not_R : y ∉ R := fun h ↦ hR_sub h (by simp)
  have hx_not_B : x ∉ B := fun h ↦ hB_sub h (by simp)
  have hy_not_B : y ∉ B := fun h ↦ hB_sub h (by simp)
  refine ⟨Set.disjoint_insert_right.mpr ⟨hx_not_R, Set.disjoint_insert_right.mpr ⟨hy_not_R,
      hdisj⟩⟩, ?_, ?_⟩
  · ext u; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
    by_cases hux : u = x
    · exact Or.inr (Or.inl hux)
    · by_cases huy : u = y
      · exact Or.inr (Or.inr (Or.inl huy))
      · have hu : u ∈ R ∪ B := hunion.symm ▸ (by simp [hux, huy] : u ∈ ({x, y}ᶜ : Set V))
        exact hu.imp_right fun h ↦ Or.inr (Or.inr h)
  · have hx_not : x ∉ insert y B := fun h ↦ h.elim hxy hx_not_B
    rw [Set.ncard_insert_of_notMem hx_not (Set.toFinite _),
      Set.ncard_insert_of_notMem hy_not_B (Set.toFinite _)]
    obtain ⟨k, hk⟩ := hBeven; exact ⟨k + 1, by omega⟩

private lemma even_blue_case_one_a [Finite V] {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {R B : Set V} (hRB_sub : R ∪ B ⊆ ({x, y}ᶜ : Set V))
    (hRB : IsGoodRBPartition (G.induce ({x, y}ᶜ : Set V))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B))
    (hxR : (G.neighborSet x ∩ R).Nonempty) (hyR : (G.neighborSet y ∩ R).Nonempty) :
    G.HasVertexColoringWeighting 3 := by
  have hR_sub : R ⊆ ({x, y}ᶜ : Set V) := Set.subset_union_left.trans hRB_sub
  have hB_sub : B ⊆ ({x, y}ᶜ : Set V) := Set.subset_union_right.trans hRB_sub
  obtain ⟨hdisj, hunion, hR_ind, hconn, hBeven⟩ :=
    (isGoodRBPartition_induce_iff hR_sub hB_sub).mp hRB
  let B' : Set V := insert x (insert y B)
  obtain ⟨hdisj', hunion', hBeven'⟩ :=
    partition_insert_pair hxy.ne hdisj hunion hR_sub hB_sub hBeven
  have hconn' : (G.between R B').Connected := by
    obtain ⟨rx, hrxN, hrxR⟩ := hxR
    obtain ⟨ry, hryN, hryR⟩ := hyR
    let φ : (G.between R B).induce ({x, y}ᶜ : Set V) →g G.between R B' :=
      ⟨Subtype.val, fun {u v} huv ↦ ⟨huv.1, huv.2.imp (fun h ↦ ⟨h.1, Or.inr (Or.inr h.2)⟩)
        (fun h ↦ ⟨Or.inr (Or.inr h.1), h.2⟩)⟩⟩
    have hx_reach : (G.between R B').Reachable x rx :=
      Adj.reachable ⟨hrxN, Or.inr ⟨Or.inl rfl, hrxR⟩⟩
    have hy_reach : (G.between R B').Reachable y rx := by
      obtain ⟨q⟩ := hconn ⟨ry, hR_sub hryR⟩ ⟨rx, hR_sub hrxR⟩
      have hy_ry : (G.between R B').Reachable y ry :=
        Adj.reachable ⟨hryN, Or.inr ⟨Or.inr (Or.inl rfl), hryR⟩⟩
      exact hy_ry.trans ⟨q.map φ⟩
    have hreach_rx : ∀ v : V, (G.between R B').Reachable v rx := fun v ↦ by
      by_cases hvx : v = x
      · exact hvx ▸ hx_reach
      · by_cases hvy : v = y
        · exact hvy ▸ hy_reach
        · obtain ⟨q⟩ := hconn ⟨v, by simp [hvx, hvy]⟩ ⟨rx, hR_sub hrxR⟩
          exact ⟨q.map φ⟩
    exact @Connected.mk _ (G.between R B')
      (fun u v ↦ (hreach_rx u).trans (hreach_rx v).symm) ⟨rx⟩
  exact hasVertexColoringWeighting_of_isGoodRBPartition (isGoodRBPartition_iff.mpr
    ⟨hdisj', hunion', hR_ind, hconn', hBeven'⟩)

private lemma even_blue_case_two_d [Finite V] {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (hdeg_y : 2 ≤ (G.neighborSet y).ncard)
    {R B : Set V} (hRB_sub : R ∪ B ⊆ ({x, y}ᶜ : Set V))
    (hRB : IsGoodRBPartition (G.induce ({x, y}ᶜ : Set V))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B))
    (hxR_empty : G.neighborSet x ∩ R = ∅) (hyB_empty : G.neighborSet y ∩ B = ∅)
    (hy_odd : Odd (G.neighborSet y).ncard) :
    G.HasVertexColoringWeighting 3 := by
  classical
  have hR_sub : R ⊆ ({x, y}ᶜ : Set V) := Set.subset_union_left.trans hRB_sub
  have hB_sub : B ⊆ ({x, y}ᶜ : Set V) := Set.subset_union_right.trans hRB_sub
  obtain ⟨hdisj, hunion, hR_ind, hconn, hBeven⟩ :=
    (isGoodRBPartition_induce_iff hR_sub hB_sub).mp hRB
  have hdeg_y3 : 3 ≤ (G.neighborSet y).ncard := by obtain ⟨k, hk⟩ := hy_odd; omega
  obtain ⟨z_y, hz_yN, hzy_x⟩ := exists_neighbor_ne_singleton (v := y) (a := x) hdeg_y
  have hzy_y : z_y ≠ y := (hz_yN.ne).symm
  have hzy_pair : z_y ∈ ({x, y}ᶜ : Set V) := by simp [hzy_x, hzy_y]
  have hzy_R : z_y ∈ R := (hunion.symm ▸ hzy_pair).resolve_right fun hB ↦ by
    have hinter : z_y ∈ G.neighborSet y ∩ B := ⟨hz_yN, hB⟩; rw [hyB_empty] at hinter; exact hinter
  have hxz_nadj : ¬ G.Adj x z_y := fun hadj ↦ by
    have hinter : z_y ∈ G.neighborSet x ∩ R := ⟨hadj, hzy_R⟩
    rw [hxR_empty] at hinter; exact hinter
  have hxz_ne : x ≠ z_y := fun h ↦ hR_sub (h ▸ hzy_R) (by simp)
  have hx_not_R : x ∉ R := fun h ↦ hR_sub h (by simp)
  have hy_not_R : y ∉ R := fun h ↦ hR_sub h (by simp)
  -- Decompose `G = G₀ ⊔ G_rem` and `Gtilde = G₀ ⊔ G_add`.
  let G₀ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(y, z_y)
      symm := ⟨fun {u v} h ↦ by simpa only [Sym2.eq_swap, G.adj_comm] using h⟩
      loopless := ⟨fun u h ↦ G.ne_of_adj h.1 rfl⟩ }
  let G_rem : SimpleGraph V :=
    { Adj := fun u v ↦ s(u, v) = s(x, y) ∨ s(u, v) = s(y, z_y)
      symm := ⟨fun {u v} h ↦ by simpa only [Sym2.eq_swap] using h⟩
      loopless := ⟨fun u h ↦ h.elim (sym2_self_ne hxy.ne) (sym2_self_ne hzy_y.symm)⟩ }
  let G_add : SimpleGraph V :=
    { Adj := fun u v ↦ s(u, v) = s(x, z_y)
      symm := ⟨fun {u v} h ↦ by simpa only [Sym2.eq_swap] using h⟩
      loopless := ⟨fun u ↦ sym2_self_ne hxz_ne⟩ }
  let Gtilde : SimpleGraph V := G₀ ⊔ G_add
  have hsup_G : G = G₀ ⊔ G_rem := by
    ext u v; simp only [sup_adj, G₀, G_rem]
    refine ⟨fun huv ↦ ?_, ?_⟩
    · by_cases h1 : s(u, v) = s(x, y)
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : s(u, v) = s(y, z_y)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨huv, h1, h2⟩
    · rintro (⟨huv, _⟩ | (heq | heq))
      · exact huv
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hz_yN; exact hz_yN.symm]
  have hdisj_G : Disjoint G₀.edgeSet G_rem.edgeSet := Set.disjoint_left.mpr fun e h0 hrem ↦ by
    induction e using Sym2.ind with
    | _ u v => rw [mem_edgeSet] at h0 hrem; exact hrem.elim h0.2.1 h0.2.2
  have hdisj_Gt : Disjoint G₀.edgeSet G_add.edgeSet := Set.disjoint_left.mpr fun e h0 hadd ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at h0 hadd
      rcases Sym2.eq_iff.mp hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hxz_nadj h0.1; exact hxz_nadj h0.1.symm]
  -- Verify `IsGoodRBPartition Gtilde R (insert x (insert y B))`.
  let Btilde : Set V := insert x (insert y B)
  obtain ⟨hdisj_tilde, hunion_tilde, hBeven_tilde⟩ :=
    partition_insert_pair hxy.ne hdisj hunion hR_sub hB_sub hBeven
  have hR_ind_tilde : Gtilde.IsIndepSet R := fun u hu v hv _ hadj ↦ by
    rcases hadj with ⟨hG, _⟩ | hadd
    · exact hR_ind hu hv (G.ne_of_adj hG) hG
    · rcases Sym2.eq_iff.mp hadd with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hx_not_R ‹_›
  have hconn_tilde : (Gtilde.between R Btilde).Connected := by
    let φ : (G.between R B).induce ({x, y}ᶜ : Set V) →g Gtilde.between R Btilde :=
      ⟨Subtype.val, fun {u v} huv ↦ by
        have hux : u.1 ≠ x := fun h ↦ u.2 (by simp [h])
        have huy : u.1 ≠ y := fun h ↦ u.2 (by simp [h])
        have hvx : v.1 ≠ x := fun h ↦ v.2 (by simp [h])
        have hvy : v.1 ≠ y := fun h ↦ v.2 (by simp [h])
        have hne_xy : s(u.1, v.1) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hux h1
          · exact huy h1
        have hne_yz : s(u.1, v.1) ≠ s(y, z_y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huy h1
          · exact hvy h2
        refine ⟨Or.inl ⟨huv.1, hne_xy, hne_yz⟩, ?_⟩
        exact huv.2.imp (fun h ↦ ⟨h.1, Or.inr (Or.inr h.2)⟩)
          (fun h ↦ ⟨Or.inr (Or.inr h.1), h.2⟩)⟩
    have hx_reach : (Gtilde.between R Btilde).Reachable x z_y :=
      Adj.reachable ⟨Or.inr rfl, Or.inr ⟨Or.inl rfl, hzy_R⟩⟩
    have hy_reach : (Gtilde.between R Btilde).Reachable y z_y := by
      obtain ⟨r', hr'N, hr'_x, hr'_zy⟩ :=
        exists_neighbor_ne_pair (v := y) (a := x) (b := z_y) hdeg_y3
      have hr'_y : r' ≠ y := (hr'N.ne).symm
      have hr'_pair : r' ∈ ({x, y}ᶜ : Set V) := by simp [hr'_x, hr'_y]
      have hr'_R : r' ∈ R := by
        have hmem : r' ∈ R ∪ B := hunion.symm ▸ hr'_pair
        refine hmem.resolve_right fun hB ↦ ?_
        have hinter : r' ∈ G.neighborSet y ∩ B := ⟨hr'N, hB⟩
        rw [hyB_empty] at hinter; exact hinter
      have hne_xy : s(y, r') ≠ s(x, y) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxy.ne h1.symm
        · exact hr'_x h2
      have hne_yz : s(y, r') ≠ s(y, z_y) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hr'_zy h2
        · exact hzy_y h1.symm
      have hyr' : (Gtilde.between R Btilde).Adj y r' :=
        ⟨Or.inl ⟨hr'N, hne_xy, hne_yz⟩, Or.inr ⟨Or.inr (Or.inl rfl), hr'_R⟩⟩
      obtain ⟨q⟩ := hconn ⟨r', hr'_pair⟩ ⟨z_y, hzy_pair⟩
      exact hyr'.reachable.trans ⟨q.map φ⟩
    have hreach_zy : ∀ v : V, (Gtilde.between R Btilde).Reachable v z_y := fun v ↦ by
      by_cases hvx : v = x
      · exact hvx ▸ hx_reach
      · by_cases hvy : v = y
        · exact hvy ▸ hy_reach
        · obtain ⟨q⟩ := hconn ⟨v, by simp [hvx, hvy]⟩ ⟨z_y, hzy_pair⟩
          exact ⟨q.map φ⟩
    exact @Connected.mk _ (Gtilde.between R Btilde)
      (fun u v ↦ (hreach_zy u).trans (hreach_zy v).symm) ⟨x⟩
  obtain ⟨ωtilde, hωt_bdd, hωt_col, hωt_par⟩ :=
    exists_edgeWeighting_of_isGoodRBPartition (isGoodRBPartition_iff.mpr
      ⟨hdisj_tilde, hunion_tilde, hR_ind_tilde, hconn_tilde, hBeven_tilde⟩)
  -- Extract an odd-weighted edge `e_tilde` of `Gtilde` incident to `y`.
  have hy_odd_wt : Odd (Gtilde.inducedWeight ωtilde y) :=
    Nat.not_even_iff_odd.mp (fun hev ↦ hy_not_R ((hωt_par y).mp hev))
  have hy_odd_ncard : Odd {e : Gtilde.edgeSet | y ∈ (e : Sym2 V) ∧ Odd (ωtilde e)}.ncard :=
    (odd_inducedWeight_iff_odd_ncard ωtilde y).mp hy_odd_wt
  have hy_ne_empty : {e : Gtilde.edgeSet | y ∈ (e : Sym2 V) ∧ Odd (ωtilde e)}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty] at hy_odd_ncard
    exact Nat.not_odd_zero hy_odd_ncard
  obtain ⟨e_tilde, hy_mem_et, het_odd⟩ := hy_ne_empty
  let r_e : V := Sym2.Mem.other hy_mem_et
  have het_eq : (e_tilde : Sym2 V) = s(y, r_e) := (Sym2.other_spec hy_mem_et).symm
  have hGt_y_re : Gtilde.Adj y r_e := Gtilde.mem_edgeSet.mp (het_eq ▸ e_tilde.2)
  have hre_props : G.Adj y r_e ∧ r_e ≠ x ∧ r_e ≠ z_y ∧ r_e ≠ y ∧ r_e ∈ R := by
    rcases hGt_y_re with ⟨hG, hne1, hne2⟩ | hadd
    · have hrex : r_e ≠ x := fun h ↦ hne1 (by rw [h, Sym2.eq_swap])
      have hrez : r_e ≠ z_y := fun h ↦ hne2 (by rw [h])
      have hrey : r_e ≠ y := (hG.ne).symm
      have hre_pair : r_e ∈ ({x, y}ᶜ : Set V) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hrex, hrey⟩
      have hre_R : r_e ∈ R := by
        have hmem : r_e ∈ R ∪ B := hunion.symm ▸ hre_pair
        refine hmem.resolve_right fun hB ↦ ?_
        have hinter : r_e ∈ G.neighborSet y ∩ B := ⟨hG, hB⟩
        rw [hyB_empty] at hinter; exact hinter
      exact ⟨hG, hrex, hrez, hrey, hre_R⟩
    · exfalso
      rcases Sym2.eq_iff.mp hadd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hxy.ne h1.symm
      · exact hzy_y h2.symm
  obtain ⟨hG_y_re, hre_x, hre_zy, hre_y, hre_R⟩ := hre_props
  -- Transfer `ωtilde` from `Gtilde = G₀ ⊔ G_add` to `ω₀` on `G = G₀ ⊔ G_rem`.
  let e_add : G_add.edgeSet := ⟨s(x, z_y), G_add.mem_edgeSet.mpr rfl⟩
  let e_xz_tilde : Gtilde.edgeSet :=
    ((Hom.ofLE (le_sup_right : G_add ≤ Gtilde)).mapEdgeSet e_add)
  let μ : ℕ := ωtilde e_xz_tilde
  have hμ_bdd : 1 ≤ μ ∧ μ ≤ 3 := ⟨hωt_bdd.one_le e_xz_tilde, hωt_bdd.le e_xz_tilde⟩
  let ω_G₀ : G₀.EdgeLabeling ℕ := ωtilde.pullback (Hom.ofLE (le_sup_left : G₀ ≤ Gtilde))
  let ω_add : G_add.EdgeLabeling ℕ := ωtilde.pullback (Hom.ofLE (le_sup_right : G_add ≤ Gtilde))
  let ω_rem : G_rem.EdgeLabeling ℕ := fun _ ↦ μ
  let ω₀ : G.EdgeLabeling ℕ := EdgeLabeling.glue hsup_G hdisj_G ω_G₀ ω_rem
  have hω₀_bdd : ω₀.IsKWeighting 3 := by
    rw [EdgeLabeling.isKWeighting_glue_iff]
    refine ⟨EdgeLabeling.isKWeighting_iff.mpr fun e ↦ (EdgeLabeling.isKWeighting_iff.mp hωt_bdd) _,
      EdgeLabeling.isKWeighting_const hμ_bdd.1 hμ_bdd.2⟩
  have hmem_add : ∀ e : G_add.edgeSet, e = e_add := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u w => exact Subtype.ext (G_add.mem_edgeSet.mp he)
  have hadd_wt : ∀ v : V, G_add.inducedWeight ω_add v = if v = x ∨ v = z_y then μ else 0 := by
    intro v
    by_cases hv : v = x ∨ v = z_y
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
      have hfin : (Set.toFinite {e : G_add.edgeSet | e.1 ∈ G_add.incidenceSet v}).toFinset =
          {e_add} := by
        ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
          G_add.edge_mem_incidenceSet_iff]
        exact ⟨fun _ ↦ hmem_add e, by rintro rfl; rcases hv with rfl | rfl <;> simp [e_add]⟩
      rw [inducedWeight_def, hfin]; exact (Finset.sum_singleton (fun e ↦ ω_add e) e_add).trans rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      refine inducedWeight_eq_zero_of_forall_not_adj ω_add fun w hw ↦ hv ?_
      rcases Sym2.eq_iff.mp hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hrem_wt : ∀ v : V, G_rem.inducedWeight ω_rem v =
      if v = y then 2 * μ else if v = x ∨ v = z_y then μ else 0 := by
    intro v
    let e₁ : G_rem.edgeSet := ⟨s(x, y), G_rem.mem_edgeSet.mpr (Or.inl rfl)⟩
    let e₂ : G_rem.edgeSet := ⟨s(y, z_y), G_rem.mem_edgeSet.mpr (Or.inr rfl)⟩
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ hxz_ne <| by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hxy.ne
      · exact h1
    have hmem_rem : ∀ e : G_rem.edgeSet, e = e₁ ∨ e = e₂ := fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u w => exact (G_rem.mem_edgeSet.mp he).imp Subtype.ext Subtype.ext
    by_cases hvy : v = y
    · rw [hvy, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hfin : (Set.toFinite {e : G_rem.edgeSet | e.1 ∈ G_rem.incidenceSet y}).toFinset =
          {e₁, e₂} := by
        ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
          Finset.mem_singleton, G_rem.edge_mem_incidenceSet_iff]
        exact ⟨fun _ ↦ hmem_rem e, by rintro (rfl | rfl) <;> simp [e₁, e₂]⟩
      rw [inducedWeight_def, hfin, Finset.sum_pair he₁₂]; change μ + μ = 2 * μ; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvy]
      by_cases hvx : v = x
      · rw [hvx, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
        have hfin : (Set.toFinite {e : G_rem.edgeSet | e.1 ∈ G_rem.incidenceSet x}).toFinset =
            {e₁} := by
          ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
            G_rem.edge_mem_incidenceSet_iff]
          refine ⟨fun hx ↦ (hmem_rem e).resolve_right ?_, by rintro rfl; simp [e₁]⟩
          rintro rfl
          rcases Sym2.mem_iff.mp hx with h1 | h1 <;> [exact hxy.ne h1; exact hxz_ne h1]
        rw [inducedWeight_def, hfin, Finset.sum_singleton]
      · by_cases hvz : v = z_y
        · rw [hvz, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]
          have hfin : (Set.toFinite
              {e : G_rem.edgeSet | e.1 ∈ G_rem.incidenceSet z_y}).toFinset = {e₂} := by
            ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
              G_rem.edge_mem_incidenceSet_iff]
            refine ⟨fun hz ↦ (hmem_rem e).resolve_left ?_, by rintro rfl; simp [e₂]⟩
            rintro rfl
            rcases Sym2.mem_iff.mp hz with h1 | h1 <;> [exact hxz_ne h1.symm; exact hzy_y h1]
          rw [inducedWeight_def, hfin, Finset.sum_singleton]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hvx hvz)]
          refine inducedWeight_eq_zero_of_forall_not_adj ω_rem fun w hw ↦ ?_
          rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
            first | exact hvx h3 | exact hvy h3 | exact hvz h3
  have hwt_eq : ∀ v : V, v ≠ y → G.inducedWeight ω₀ v = Gtilde.inducedWeight ωtilde v :=
    fun v hvy ↦ by
      rw [inducedWeight_glue hsup_G hdisj_G, inducedWeight_sup_pullback rfl hdisj_Gt ωtilde v,
        hadd_wt v, hrem_wt v, ite_eq_right_iff.mpr fun h ↦ absurd h hvy]
  have hwt_y : G.inducedWeight ω₀ y = Gtilde.inducedWeight ωtilde y + 2 * μ := by
    rw [inducedWeight_glue hsup_G hdisj_G, inducedWeight_sup_pullback rfl hdisj_Gt ωtilde y,
      hadd_wt y, hrem_wt y]
    simp only [hxy.ne.symm, hzy_y.symm, or_self, ↓reduceIte, add_zero]
    rfl
  have hω₀_par : ∀ v : V, Even (G.inducedWeight ω₀ v) ↔ v ∈ R := fun v ↦ by
    by_cases hvy : v = y
    · rw [hvy, hwt_y, Nat.even_add]
      have hev2 : Even (2 * μ) := even_two_mul μ
      simp only [hev2, iff_true, hωt_par y]
    · rw [hwt_eq v hvy, hωt_par v]
  have hno_other_conflict : ∀ u v : V, G.Adj u v → u ≠ y → v ≠ y →
      G.inducedWeight ω₀ u ≠ G.inducedWeight ω₀ v := fun u v huv huy hvy ↦ by
    have hne1 : s(u, v) ≠ s(x, y) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hvy h2; exact huy h1]
    have hne2 : s(u, v) ≠ s(y, z_y) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huy h1; exact hvy h2]
    rw [hwt_eq u huy, hwt_eq v hvy]
    exact hωt_col (Or.inl ⟨huv, hne1, hne2⟩)
  have hfinish : ∀ ω' : G.EdgeLabeling ℕ, ω'.IsKWeighting 3 →
      (∀ v : V, Even (G.inducedWeight ω' v) ↔ v ∈ R) →
      (∀ u v : V, G.Adj u v → u ∉ R → v ∉ R → u ≠ y → v ≠ y →
        G.inducedWeight ω' u ≠ G.inducedWeight ω' v) →
      G.inducedWeight ω' y ≠ G.inducedWeight ω' x →
      G.HasVertexColoringWeighting 3 := by
    intro ω' hbdd hpar hother hyx
    refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω', hbdd, fun u v huv heq ↦ ?_⟩
    by_cases huR : u ∈ R
    · by_cases hvR : v ∈ R
      · exact hR_ind huR hvR huv.ne huv
      · exact hvR ((hpar v).mp (heq ▸ (hpar u).mpr huR))
    · by_cases hvR : v ∈ R
      · exact huR ((hpar u).mp (heq.symm ▸ (hpar v).mpr hvR))
      · by_cases huy : u = y
        · have hvx : v = x := by
            by_contra hvx
            have hv_pair : v ∈ ({x, y}ᶜ : Set V) := by simp [hvx, huy ▸ huv.ne.symm]
            have hvB : v ∈ B := (hunion.symm ▸ hv_pair).resolve_left hvR
            have hinter : v ∈ G.neighborSet y ∩ B := ⟨huy ▸ huv, hvB⟩
            rw [hyB_empty] at hinter; exact hinter
          exact hyx (by rw [← huy, ← hvx, heq])
        · by_cases hvy : v = y
          · have hux : u = x := by
              by_contra hux
              have hu_pair : u ∈ ({x, y}ᶜ : Set V) := by simp [hux, hvy ▸ huv.ne]
              have huB : u ∈ B := (hunion.symm ▸ hu_pair).resolve_left huR
              have hinter : u ∈ G.neighborSet y ∩ B := ⟨hvy ▸ huv.symm, huB⟩
              rw [hyB_empty] at hinter; exact hinter
            exact hyx (by rw [← hvy, ← hux, heq])
          · exact hother u v huv huR hvR huy hvy heq
  by_cases hconf : G.inducedWeight ω₀ x = G.inducedWeight ω₀ y
  · have hG₀_yre : G₀.Adj y r_e := by
      refine ⟨hG_y_re, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxy.ne h1.symm
        · exact hre_x h2
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hre_zy h2
        · exact hzy_y h1.symm
    let e_G₀_yre : G₀.edgeSet := ⟨s(y, r_e), G₀.mem_edgeSet.mpr hG₀_yre⟩
    let e_G_yre : G.edgeSet :=
      (Hom.ofLE (hsup_G ▸ le_sup_left : G₀ ≤ G)).mapEdgeSet e_G₀_yre
    have hω₀_yre : ω₀ e_G_yre = ωtilde e_tilde := by
      change EdgeLabeling.glue hsup_G hdisj_G ω_G₀ ω_rem
        ((Hom.ofLE (hsup_G ▸ le_sup_left : G₀ ≤ G)).mapEdgeSet e_G₀_yre) = ωtilde e_tilde
      rw [EdgeLabeling.glue_apply_left]
      have heq_t : (Hom.ofLE (le_sup_left : G₀ ≤ Gtilde)).mapEdgeSet e_G₀_yre = e_tilde :=
        Subtype.ext het_eq.symm
      change ωtilde ((Hom.ofLE (le_sup_left : G₀ ≤ Gtilde)).mapEdgeSet e_G₀_yre) = ωtilde e_tilde
      rw [heq_t]
    have hω₀_yre_13 : ω₀ e_G_yre = 1 ∨ ω₀ e_G_yre = 3 := by
      have hbd := hω₀_bdd.le e_G_yre
      have h1 := hω₀_bdd.one_le e_G_yre
      have hodd : Odd (ω₀ e_G_yre) := hω₀_yre ▸ het_odd
      obtain ⟨k, hk⟩ := hodd; omega
    let c : ℕ := if ω₀ e_G_yre = 1 then 3 else 1
    have hc_13 : (ω₀ e_G_yre = 1 ∧ c = 3) ∨ (ω₀ e_G_yre = 3 ∧ c = 1) := by
      dsimp only [c]; rcases hω₀_yre_13 with h1 | h3 <;> [simp [h1]; simp [h3]]
    let ω : G.EdgeLabeling ℕ := ω₀.update e_G_yre c
    have hω_bdd : ω.IsKWeighting 3 :=
      hω₀_bdd.update e_G_yre (by rcases hc_13 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
        (by rcases hc_13 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    have hω_y_add : G.inducedWeight ω y + ω₀ e_G_yre = G.inducedWeight ω₀ y + c :=
      inducedWeight_update_add_of_mem ω₀ e_G_yre c (by simp [e_G_yre, e_G₀_yre])
    have hω_re_add : G.inducedWeight ω r_e + ω₀ e_G_yre = G.inducedWeight ω₀ r_e + c :=
      inducedWeight_update_add_of_mem ω₀ e_G_yre c (by simp [e_G_yre, e_G₀_yre])
    have hω_not_mem : ∀ v : V, v ≠ y → v ≠ r_e → G.inducedWeight ω v = G.inducedWeight ω₀ v :=
      fun v hvy hvre ↦ inducedWeight_update_of_notMem ω₀ e_G_yre c
        (by simp [e_G_yre, e_G₀_yre, hvy, hvre])
    have hω_par : ∀ v : V, Even (G.inducedWeight ω v) ↔ v ∈ R := fun v ↦ by
      by_cases hvy : v = y
      · rw [hvy]
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp fun hev ↦ hy_not_R ((hω₀_par y).mp hev)
        have hnot_ev : ¬ Even (G.inducedWeight ω y) := by
          rw [Nat.even_iff]; rcases hc_13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        exact ⟨fun hev ↦ False.elim (hnot_ev hev), fun hR ↦ False.elim (hy_not_R hR)⟩
      · by_cases hvre : v = r_e
        · rw [hvre]
          obtain ⟨k, hk⟩ := (hω₀_par r_e).mpr hre_R
          have hev : Even (G.inducedWeight ω r_e) := by
            rw [Nat.even_iff]; rcases hc_13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          exact ⟨fun _ ↦ hre_R, fun _ ↦ hev⟩
        · rw [hω_not_mem v hvy hvre, hω₀_par v]
    refine hfinish ω hω_bdd hω_par (fun u v huv huR hvR huy hvy ↦ ?_) ?_
    · rw [hω_not_mem u huy (fun h ↦ huR (h ▸ hre_R)),
        hω_not_mem v hvy (fun h ↦ hvR (h ▸ hre_R))]
      exact hno_other_conflict u v huv huy hvy
    · rw [hω_not_mem x hxy.ne hre_x.symm, hconf]
      rcases hc_13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · exact hfinish ω₀ hω₀_bdd hω₀_par (fun u v huv _ _ huy hvy ↦
      hno_other_conflict u v huv huy hvy) (Ne.symm hconf)

end Helpers

/-! ### 2. Main Even-Blue Theorem -/

section EvenBlueTheorem

/-- **Even-blue case reductions for Theorem 1 (`arXiv:2303.02611`, lines 400–416).**
Given a finite simple graph `G` with adjacent vertices `x, y` satisfying `deg(x) ≥ 3` and
`deg(y) ≥ 2`, a good `R`-`B`-partition `(R, B)` of `G[V \ {x, y}]` (hence `Even B.ncard`), and a
neighbor `z_x ∈ N(x) ∩ B`, the graph `G` admits a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_even_blue {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (hdeg_x : 3 ≤ (G.neighborSet x).ncard) (hdeg_y : 2 ≤ (G.neighborSet y).ncard)
    {R B : Set V} (hRB_sub : R ∪ B ⊆ ({x, y}ᶜ : Set V))
    (hRB : IsGoodRBPartition (G.induce ({x, y}ᶜ : Set V))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B))
    {z_x : V} (hz_x : z_x ∈ G.neighborSet x ∩ B) :
    G.HasVertexColoringWeighting 3 := by
  classical
  have hR_sub : R ⊆ ({x, y}ᶜ : Set V) := Set.subset_union_left.trans hRB_sub
  have hB_sub : B ⊆ ({x, y}ᶜ : Set V) := Set.subset_union_right.trans hRB_sub
  obtain ⟨_, hunion, _, hconn, _⟩ := (isGoodRBPartition_induce_iff hR_sub hB_sub).mp hRB
  have hy_insert : G.neighborSet y ∩ R = ∅ → R ∪ B ⊆ ({x}ᶜ : Set V) ∧
      insert y R ∪ B ⊆ ({x}ᶜ : Set V) ∧ IsGoodRBPartition (G.induce ({x}ᶜ : Set V))
        (Subtype.val ⁻¹' insert y R) (Subtype.val ⁻¹' B) := fun hyR_empty ↦ by
    obtain ⟨w, hwN, hwx⟩ := exists_neighbor_ne_singleton (v := y) (a := x) hdeg_y
    have hwB : w ∈ B := (hunion.symm ▸ (by simp [hwx, (hwN.ne).symm] :
        w ∈ ({x, y}ᶜ : Set V))).resolve_left fun hwR ↦ by
      have hinter : w ∈ G.neighborSet y ∩ R := ⟨hwN, hwR⟩; rw [hyR_empty] at hinter; exact hinter
    exact isGoodRBPartition_induce_insert_left hxy.ne hRB_sub hRB hyR_empty ⟨w, hwN, hwB⟩
  by_cases hxR : (G.neighborSet x ∩ R).Nonempty
  · by_cases hyR : (G.neighborSet y ∩ R).Nonempty
    · exact even_blue_case_one_a hxy hRB_sub hRB hxR hyR
    · obtain ⟨_, hRB'_sub, hRB'⟩ := hy_insert (Set.not_nonempty_iff_eq_empty.mp hyR)
      have hx_inter : G.neighborSet x ∩ insert y R = insert y (G.neighborSet x ∩ R) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨huN, hu⟩ ↦ hu.elim Or.inl fun huR ↦ Or.inr ⟨huN, huR⟩,
          fun h ↦ h.elim (fun hu ↦ ⟨hu ▸ hxy, Or.inl hu⟩) fun ⟨huN, huR⟩ ↦ ⟨huN, Or.inr huR⟩⟩
      have hy_not_mem : y ∉ G.neighborSet x ∩ R := fun h ↦ hR_sub h.2 (by simp)
      have hdegR : 2 ≤ (G.neighborSet x ∩ insert y R).ncard := by
        rw [hx_inter, Set.ncard_insert_of_notMem hy_not_mem (Set.toFinite _)]
        have hpos : 0 < (G.neighborSet x ∩ R).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hxR
        omega
      exact exists_edgeWeighting_of_remaining_vertex hRB'_sub hRB' hdegR
        (Or.inr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨z_x, hz_x⟩))
  · have hxR_empty : G.neighborSet x ∩ R = ∅ := Set.not_nonempty_iff_eq_empty.mp hxR
    by_cases hyR : (G.neighborSet y ∩ R).Nonempty
    · have hRB_sub' : R ∪ B ⊆ ({y, x}ᶜ : Set V) := by rwa [Set.pair_comm]
      have hRB' : IsGoodRBPartition (G.induce ({y, x}ᶜ : Set V))
          (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) := by rwa [Set.pair_comm]
      obtain ⟨_, hRB''_sub, hRB''⟩ := isGoodRBPartition_induce_insert_left hxy.ne.symm
        hRB_sub' hRB' hxR_empty ⟨z_x, hz_x⟩
      have hy_inter : G.neighborSet y ∩ insert x R = insert x (G.neighborSet y ∩ R) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨huN, hu⟩ ↦ hu.elim Or.inl fun huR ↦ Or.inr ⟨huN, huR⟩,
          fun h ↦ h.elim (fun hu ↦ ⟨hu ▸ hxy.symm, Or.inl hu⟩)
            fun ⟨huN, huR⟩ ↦ ⟨huN, Or.inr huR⟩⟩
      have hx_not_mem : x ∉ G.neighborSet y ∩ R := fun h ↦ hR_sub h.2 (by simp)
      have hdegR : 2 ≤ (G.neighborSet y ∩ insert x R).ncard := by
        rw [hy_inter, Set.ncard_insert_of_notMem hx_not_mem (Set.toFinite _)]
        have hpos : 0 < (G.neighborSet y ∩ R).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hyR
        omega
      by_cases hyB : (G.neighborSet y ∩ B).Nonempty
      · exact exists_edgeWeighting_of_remaining_vertex hRB''_sub hRB'' hdegR
          (Or.inr ((Set.ncard_pos (Set.toFinite _)).mpr hyB))
      · have hyB_empty : G.neighborSet y ∩ B = ∅ := Set.not_nonempty_iff_eq_empty.mp hyB
        by_cases hy_even : Even (G.neighborSet y).ncard
        · have hy_eq : G.neighborSet y ∩ insert x R = G.neighborSet y := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff, and_iff_left_iff_imp]
            intro huN; by_cases hux : u = x
            · exact Or.inl hux
            · exact Or.inr ((hunion.symm ▸ (by simp [hux, (huN.ne).symm] :
                  u ∈ ({x, y}ᶜ : Set V))).resolve_right fun huB ↦ by
                have hinter : u ∈ G.neighborSet y ∩ B := ⟨huN, huB⟩
                rw [hyB_empty] at hinter; exact hinter)
          exact exists_edgeWeighting_of_remaining_vertex hRB''_sub hRB'' hdegR
            (Or.inl (by rwa [hy_eq]))
        · exact even_blue_case_two_d hxy hdeg_y hRB_sub hRB hxR_empty hyB_empty
            (Nat.not_even_iff_odd.mp hy_even)
    · obtain ⟨_, hRB'_sub, hRB'⟩ := hy_insert (Set.not_nonempty_iff_eq_empty.mp hyR)
      obtain ⟨z_x', hz_x'N, hzx'_y, hzx'_zx⟩ :=
        exists_neighbor_ne_pair (v := x) (a := y) (b := z_x) hdeg_x
      have hzx'_pair : z_x' ∈ ({x, y}ᶜ : Set V) := by simp [(hz_x'N.ne).symm, hzx'_y]
      have hz_x'B : z_x' ∈ B := (hunion.symm ▸ hzx'_pair).resolve_left fun hR ↦ by
        have hinter : z_x' ∈ G.neighborSet x ∩ R := ⟨hz_x'N, hR⟩
        rw [hxR_empty] at hinter; exact hinter
      obtain ⟨q₀⟩ := hconn ⟨z_x, hB_sub hz_x.2⟩ ⟨z_x', hzx'_pair⟩
      let q := q₀.toPath
      let φ : (G.between R B).induce ({x, y}ᶜ : Set V) →g G.between (insert y R) B :=
        ⟨Subtype.val, fun {u v} huv ↦ ⟨huv.1, huv.2.imp (fun h ↦ ⟨Or.inr h.1, h.2⟩)
          (fun h ↦ ⟨h.1, Or.inr h.2⟩)⟩⟩
      let p : (G.between (insert y R) B).Walk z_x z_x' := q.1.map φ
      have hsupp_map : p.support = q.1.support.map Subtype.val := Walk.support_map φ q.1
      have hp : p.IsPath := by
        rw [Walk.isPath_def, hsupp_map]; exact q.2.support_nodup.map Subtype.val_injective
      have hy_not_p : y ∉ p.support := fun hmem ↦ by
        rw [hsupp_map, List.mem_map] at hmem
        obtain ⟨u, _, hu⟩ := hmem; exact u.2 (by simp [hu])
      have hu₀ : G.neighborSet x ∩ insert y R = {y} := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨huN, hu⟩ ↦ hu.resolve_right fun huR ↦ ?_, fun h ↦ ⟨h ▸ hxy, Or.inl h⟩⟩
        have hinter : u ∈ G.neighborSet x ∩ R := ⟨huN, huR⟩
        rw [hxR_empty] at hinter; exact hinter
      exact exists_edgeWeighting_of_rearranging hRB'_sub hRB' hu₀ hz_x ⟨hz_x'N, hz_x'B⟩
        p hp (Walk.not_nil_of_ne (Ne.symm hzx'_zx)) hy_not_p

end EvenBlueTheorem

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_even_blue` exercising the
auxiliary-graph switching subcase (`N(x) ∩ R = ∅`, `N(y) ∩ B = ∅`, `Odd deg(y)`) on a `6`-vertex
graph with `x = 0`, `y = 1`, `B = {2, 3}`, `R = {4, 5}`, and `z_x = 2`. -/
theorem exists_edgeWeighting_even_blue_witness_fin6 :
    (SimpleGraph.fromRel fun a b : Fin 6 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 4 ∨ b = 5)) ∨
      ((a = 2 ∨ a = 3) ∧ b = 4) ∨ (a = 3 ∧ b = 5)).HasVertexColoringWeighting 3 := by
  let G : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b : Fin 6 ↦
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 4 ∨ b = 5)) ∨
    ((a = 2 ∨ a = 3) ∧ b = 4) ∨ (a = 3 ∧ b = 5)
  have hadj : ∀ a b : Fin 6, G.Adj a b ↔ a ≠ b ∧
      (((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 4 ∨ b = 5)) ∨
        ((a = 2 ∨ a = 3) ∧ b = 4) ∨ (a = 3 ∧ b = 5)) ∨
       ((b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨ (b = 1 ∧ (a = 4 ∨ a = 5)) ∨
        ((b = 2 ∨ b = 3) ∧ a = 4) ∨ (b = 3 ∧ a = 5))) := fun a b ↦ by simp [G, fromRel_adj]
  let R : Set (Fin 6) := {4, 5}; let B : Set (Fin 6) := {2, 3}
  have hRB_sub : R ∪ B ⊆ ({(0 : Fin 6), 1}ᶜ : Set (Fin 6)) := by
    rintro z ((rfl | rfl) | (rfl | rfl)) <;> decide
  have hRB : IsGoodRBPartition (G.induce ({(0 : Fin 6), 1}ᶜ : Set (Fin 6)))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) := by
    rw [isGoodRBPartition_induce_iff (Set.subset_union_left.trans hRB_sub)
      (Set.subset_union_right.trans hRB_sub)]
    refine ⟨Set.disjoint_left.mpr (by rintro z (rfl | rfl) (h | h) <;> cases h),
      by ext z; simp only [R, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff]; fin_cases z <;> decide,
      fun x hx y hy hxy hxy_adj ↦ ?_, @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨4, by decide⟩⟩,
      by
        rw [show B = {2, 3} from rfl, Set.ncard_pair (by decide : (2 : Fin 6) ≠ 3)]
        exact ⟨1, rfl⟩⟩
    · simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy; rw [hadj] at hxy_adj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · have h24 : ((G.between R B).induce ({(0 : Fin 6), 1}ᶜ : Set (Fin 6))).Adj
          ⟨2, by decide⟩ ⟨4, by decide⟩ :=
        ⟨(hadj 2 4).mpr (by decide), Or.inr ⟨Or.inl rfl, Or.inl rfl⟩⟩
      have h34 : ((G.between R B).induce ({(0 : Fin 6), 1}ᶜ : Set (Fin 6))).Adj
          ⟨3, by decide⟩ ⟨4, by decide⟩ :=
        ⟨(hadj 3 4).mpr (by decide), Or.inr ⟨Or.inr rfl, Or.inl rfl⟩⟩
      have h35 : ((G.between R B).induce ({(0 : Fin 6), 1}ᶜ : Set (Fin 6))).Adj
          ⟨3, by decide⟩ ⟨5, by decide⟩ :=
        ⟨(hadj 3 5).mpr (by decide), Or.inr ⟨Or.inr rfl, Or.inr rfl⟩⟩
      have hto4 : ∀ z : ({(0 : Fin 6), 1}ᶜ : Set (Fin 6)),
          ((G.between R B).induce ({(0 : Fin 6), 1}ᶜ : Set (Fin 6))).Reachable
            z ⟨4, by decide⟩ := fun ⟨z, hz⟩ ↦ by
        fin_cases z <;> first | exact False.elim (hz (by decide)) | exact Reachable.refl _ |
          exact h24.reachable | exact h34.reachable | exact h35.symm.reachable.trans h34.reachable
      exact (hto4 x).trans (hto4 y).symm
  have hN0 : G.neighborSet 0 = {1, 2, 3} := by
    ext z; simp only [mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases z <;> decide
  have hN1 : G.neighborSet 1 = {0, 4, 5} := by
    ext z; simp only [mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases z <;> decide
  have hdeg0 : 3 ≤ (G.neighborSet 0).ncard := by
    rw [hN0, Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_pair (by decide : (2 : Fin 6) ≠ 3)]
  have hdeg1 : 2 ≤ (G.neighborSet 1).ncard := by
    rw [hN1, Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_pair (by decide : (4 : Fin 6) ≠ 5)]; omega
  exact exists_edgeWeighting_of_even_blue ((hadj 0 1).mpr (by decide)) hdeg0 hdeg1 hRB_sub hRB
    ⟨(hadj 0 2).mpr (by decide), Or.inl rfl⟩

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_even_blue` exercising the
cycle-rearranging subcase (`N(x) ∩ R = ∅`, `N(y) ∩ R = ∅`) on a `5`-vertex graph with `x = 0`,
`y = 1`, `B = {2, 3}`, `R = {4}`, and `z_x = 2`. -/
theorem exists_edgeWeighting_even_blue_witness_fin5 :
    (SimpleGraph.fromRel fun a b : Fin 5 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ b = 2) ∨
      ((a = 2 ∨ a = 3) ∧ b = 4)).HasVertexColoringWeighting 3 := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ b = 2) ∨ ((a = 2 ∨ a = 3) ∧ b = 4)
  have hadj : ∀ a b : Fin 5, G.Adj a b ↔ a ≠ b ∧
      (((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ b = 2) ∨ ((a = 2 ∨ a = 3) ∧ b = 4)) ∨
       ((b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨ (b = 1 ∧ a = 2) ∨ ((b = 2 ∨ b = 3) ∧ a = 4))) :=
    fun a b ↦ by simp [G, fromRel_adj]
  let R : Set (Fin 5) := {4}; let B : Set (Fin 5) := {2, 3}
  have hRB_sub : R ∪ B ⊆ ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)) := by
    rintro z (rfl | (rfl | rfl)) <;> decide
  have hRB : IsGoodRBPartition (G.induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) := by
    rw [isGoodRBPartition_induce_iff (Set.subset_union_left.trans hRB_sub)
      (Set.subset_union_right.trans hRB_sub)]
    refine ⟨Set.disjoint_left.mpr (by rintro z rfl (h | h) <;> cases h),
      by ext z; simp only [R, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff]; fin_cases z <;> decide,
      fun x hx y hy hxy _ ↦ by
        simp only [R, Set.mem_singleton_iff] at hx hy; exact hxy (hx.trans hy.symm),
      @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨4, by decide⟩⟩,
      by
        rw [show B = {2, 3} from rfl, Set.ncard_pair (by decide : (2 : Fin 5) ≠ 3)]
        exact ⟨1, rfl⟩⟩
    have h24 : ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Adj
        ⟨2, by decide⟩ ⟨4, by decide⟩ :=
      ⟨(hadj 2 4).mpr (by decide), Or.inr ⟨Or.inl rfl, rfl⟩⟩
    have h34 : ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Adj
        ⟨3, by decide⟩ ⟨4, by decide⟩ :=
      ⟨(hadj 3 4).mpr (by decide), Or.inr ⟨Or.inr rfl, rfl⟩⟩
    have hto4 : ∀ z : ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)),
        ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Reachable
          z ⟨4, by decide⟩ := fun ⟨z, hz⟩ ↦ by
      fin_cases z <;> first | exact False.elim (hz (by decide)) | exact Reachable.refl _ |
        exact h24.reachable | exact h34.reachable
    exact (hto4 x).trans (hto4 y).symm
  have hN0 : G.neighborSet 0 = {1, 2, 3} := by
    ext z; simp only [mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases z <;> decide
  have hN1 : G.neighborSet 1 = {0, 2} := by
    ext z; simp only [mem_neighborSet, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases z <;> decide
  have hdeg0 : 3 ≤ (G.neighborSet 0).ncard := by
    rw [hN0, Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_pair (by decide : (2 : Fin 5) ≠ 3)]
  have hdeg1 : 2 ≤ (G.neighborSet 1).ncard := by
    rw [hN1, Set.ncard_pair (by decide : (0 : Fin 5) ≠ 2)]
  exact exists_edgeWeighting_of_even_blue ((hadj 0 1).mpr (by decide)) hdeg0 hdeg1 hRB_sub hRB
    ⟨(hadj 0 2).mpr (by decide), Or.inl rfl⟩

end Witnesses

end Papers.arxiv_2303_02611
