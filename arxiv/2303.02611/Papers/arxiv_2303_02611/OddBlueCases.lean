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
import PaperLib.Combinatorics.SimpleGraph.TreeParityJoin
import Papers.arxiv_2303_02611.BasicSituations
import Papers.arxiv_2303_02611.Rearranging

/-!
# Odd-Blue Cases of the 1-2-3 Conjecture Main Proof

Formalizes the odd-`|B|` case analysis from Ralph Keusch, *A Solution to the 1-2-3 Conjecture*
(`arXiv:2303.02611`), Section 3 (Proof of Theorem 1), under standard Lean axioms:

1. **Main theorem (`exists_edgeWeighting_of_odd_blue`)**: given an adjacent pair `{x, y}` in a
   finite simple graph `G`, a partition `R ⊔ B = {x, y}ᶜ` with `R` independent,
   `((G.between R B).induce {x, y}ᶜ).Connected`, `Odd B.ncard`, neighbors `z_x ∈ N(x) ∩ B` and
   `z_y ∈ N(y) ∩ {x, y}ᶜ`, and a simple path `p` from `z_x` to `z_y` in `G[V \ {x, y}](R, B)`
   whose internal vertices are adjacent to neither `x` nor `y`, `G` admits a vertex-coloring
   `3`-edge-weighting. Neither `3 ≤ deg(x)`/`2 ≤ deg(y)` nor endpoint non-adjacency hypotheses
   are needed once `z_x`, `z_y`, and `p` are supplied.
   - Subcase 1 (`deg_R(x) = 0` or `deg_R(y) = 0`): resolved directly via
     `hasVertexColoringWeighting_of_isGoodRBPartition`.
   - Subcase 2 (`deg_R(x) ≥ 1`, `deg_R(y) ≥ 1`, and `deg_R(x) ≥ 2 ∨ deg_R(y) ≥ 2`): resolved via
     `exists_edgeWeighting_of_remaining_vertex`.
   - Subcase 3 (`deg_R(x) = deg_R(y) = 1` with a joint red neighbor `q`): solved by attaching a
     pendant vertex in `Option V` to `y` while deleting `{x, y}` and `{x, q}`, applying
     `exists_edgeWeighting_of_isGoodRBPartition`, and resolving a potential `{x, q}` conflict on
     the triangle `{x, y, q}`.
   - Subcase 4 (`deg_R(x) = deg_R(y) = 1` with distinct red neighbors): resolved via
     `exists_edgeWeighting_of_rearranging` directly when `z_y ∈ R`, and via spanning-tree
     four-point geodesic avoidance (`IsTree.notMem_uniquePath_or_notMem_uniquePath`)
     when `z_y ∈ B`.
2. **Concrete `[Nontrivial]` witnesses**: explicit instantiations on `⊤ : SimpleGraph (Fin 4)`
   (exercising Subcase 3) and a `5`-vertex graph on `Fin 5` (exercising Subcase 4b).
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Partition and Path-Extension Helpers -/

section Helpers

private lemma between_induce_compl_insert_right_connected {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) {R B : Set V} (hRB_union : R ∪ B = ({x, y}ᶜ : Set V))
    (hRB_conn : ((G.between R B).induce ({x, y}ᶜ : Set V)).Connected)
    {q : V} (hq : q ∈ G.neighborSet y ∩ R) :
    ((G.between R (insert y B)).induce ({x}ᶜ : Set V)).Connected := by
  let H : SimpleGraph ({x}ᶜ : Set V) := (G.between R (insert y B)).induce ({x}ᶜ : Set V)
  have hqV : q ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_left B hq.2
  have hqx : q ∈ ({x}ᶜ : Set V) := fun h ↦ hqV (Or.inl h)
  have hyx : y ∈ ({x}ᶜ : Set V) := hxy.symm
  let φ : (G.between R B).induce ({x, y}ᶜ : Set V) →g H :=
    { toFun := fun v ↦ ⟨v.1, fun h ↦ v.2 (Or.inl h)⟩
      map_rel' := fun {a b} hab ↦ ⟨hab.1, hab.2.imp
        (fun ⟨haR, hbB⟩ ↦ ⟨haR, Set.mem_insert_of_mem y hbB⟩)
        (fun ⟨haB, hbR⟩ ↦ ⟨Set.mem_insert_of_mem y haB, hbR⟩)⟩ }
  have hyq_adj : H.Adj ⟨y, hyx⟩ ⟨q, hqx⟩ := ⟨hq.1, Or.inr ⟨Set.mem_insert y B, hq.2⟩⟩
  have hreach : ∀ u : ({x}ᶜ : Set V), H.Reachable ⟨y, hyx⟩ u := by
    rintro ⟨u, hu⟩
    by_cases huy : u = y
    · subst huy; exact Reachable.refl _
    · have huV : u ∈ ({x, y}ᶜ : Set V) := fun h ↦ h.elim hu huy
      obtain ⟨w⟩ := hRB_conn ⟨q, hqV⟩ ⟨u, huV⟩
      exact hyq_adj.reachable.trans ⟨w.map φ⟩
  exact @Connected.mk _ H (fun a b ↦ (hreach a).symm.trans (hreach b)) ⟨⟨y, hyx⟩⟩

private lemma isGoodRBPartition_insert_blue {V : Type*} [Finite V] {G : SimpleGraph V}
    {v₀ v_other : V} (hne : v₀ ≠ v_other) {R B : Set V}
    (hRB_disj : Disjoint R B) (hRB_union : R ∪ B = ({v₀, v_other}ᶜ : Set V))
    (hR_indep : G.IsIndepSet R)
    (hRB_conn : ((G.between R B).induce ({v₀, v_other}ᶜ : Set V)).Connected)
    (hB_odd : Odd B.ncard) {q : V} (hq : q ∈ G.neighborSet v_other ∩ R) :
    R ∪ insert v_other B ⊆ ({v₀}ᶜ : Set V) ∧
      IsGoodRBPartition (G.induce ({v₀}ᶜ : Set V))
        (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' insert v_other B) := by
  have hRW : R ⊆ ({v₀}ᶜ : Set V) := fun z hz hzv₀ ↦
    (hRB_union ▸ Set.mem_union_left B hz) (Or.inl hzv₀)
  have hBW : insert v_other B ⊆ ({v₀}ᶜ : Set V) := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hzB
    · exact hne.symm
    · exact fun hzv₀ ↦ (hRB_union ▸ Set.mem_union_right R hzB) (Or.inl hzv₀)
  refine ⟨Set.union_subset hRW hBW,
    (isGoodRBPartition_induce_iff hRW hBW).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine Set.disjoint_insert_right.mpr ⟨fun hvR ↦ ?_, hRB_disj⟩
    exact (hRB_union ▸ Set.mem_union_left B hvR) (Or.inr rfl)
  · ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hzR | rfl | hzB)
      · exact fun h ↦ (hRB_union ▸ Set.mem_union_left B hzR) (Or.inl h)
      · exact hne.symm
      · exact fun h ↦ (hRB_union ▸ Set.mem_union_right R hzB) (Or.inl h)
    · intro hzv₀
      by_cases hzv : z = v_other
      · exact Or.inr (Or.inl hzv)
      · have hzV : z ∈ ({v₀, v_other}ᶜ : Set V) := fun h ↦ h.elim hzv₀ hzv
        rw [← hRB_union, Set.mem_union] at hzV
        exact hzV.elim Or.inl (fun hzB ↦ Or.inr (Or.inr hzB))
  · exact hR_indep
  · exact between_induce_compl_insert_right_connected hne hRB_union hRB_conn hq
  · have hv_notB : v_other ∉ B := fun hvB ↦
      (hRB_union ▸ Set.mem_union_right R hvB) (Or.inr rfl)
    rw [Set.ncard_insert_of_notMem hv_notB (Set.toFinite B)]
    exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hB_odd)

private lemma isGoodRBPartition_insert_red_blue {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) {R B : Set V}
    (hRB_disj : Disjoint R B) (hRB_union : R ∪ B = ({x, y}ᶜ : Set V))
    (hR_indep : G.IsIndepSet R)
    (hRB_conn : ((G.between R B).induce ({x, y}ᶜ : Set V)).Connected)
    (hB_odd : Odd B.ncard) (hx_red : G.neighborSet x ∩ R = ∅)
    (hcon : (∃ z ∈ B, G.Adj x z) ∨ (∃ q ∈ R, G.Adj y q)) :
    IsGoodRBPartition G (insert x R) (insert y B) := by
  have hx_not_V : x ∉ ({x, y}ᶜ : Set V) := fun h ↦ h (Or.inl rfl)
  have hy_not_V : y ∉ ({x, y}ᶜ : Set V) := fun h ↦ h (Or.inr rfl)
  have hx_notB : x ∉ B := fun h ↦ hx_not_V (hRB_union ▸ Set.mem_union_right R h)
  have hy_notR : y ∉ R := fun h ↦ hy_not_V (hRB_union ▸ Set.mem_union_left B h)
  have hy_notB : y ∉ B := fun h ↦ hy_not_V (hRB_union ▸ Set.mem_union_right R h)
  rw [isGoodRBPartition_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_insert_left, Set.mem_insert_iff]
    exact ⟨not_or.mpr ⟨hxy.ne, hx_notB⟩, Set.disjoint_insert_right.mpr ⟨hy_notR, hRB_disj⟩⟩
  · ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
    by_cases hvx : v = x
    · exact Or.inl (Or.inl hvx)
    · by_cases hvy : v = y
      · exact Or.inr (Or.inl hvy)
      · have hvV : v ∈ ({x, y}ᶜ : Set V) := fun h ↦ h.elim hvx hvy
        rw [← hRB_union, Set.mem_union] at hvV
        exact hvV.elim (fun h ↦ Or.inl (Or.inr h)) (fun h ↦ Or.inr (Or.inr h))
  · rw [isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hR_indep, fun r hr _ ↦ ?_⟩
    have hna : ¬ G.Adj x r := fun hadj ↦ by
      have hmem : r ∈ G.neighborSet x ∩ R := ⟨hadj, hr⟩
      rw [hx_red] at hmem; exact hmem
    exact ⟨hna, fun hadj ↦ hna hadj.symm⟩
  · let H := G.between (insert x R) (insert y B)
    let φ : (G.between R B).induce ({x, y}ᶜ : Set V) →g H :=
      { toFun := Subtype.val
        map_rel' := fun hab ↦ ⟨hab.1, hab.2.imp
          (fun ⟨haR, hbB⟩ ↦ ⟨Set.mem_insert_of_mem x haR, Set.mem_insert_of_mem y hbB⟩)
          (fun ⟨haB, hbR⟩ ↦ ⟨Set.mem_insert_of_mem y haB, Set.mem_insert_of_mem x hbR⟩)⟩ }
    have hxyH : H.Adj x y := ⟨hxy, Or.inl ⟨Set.mem_insert x R, Set.mem_insert y B⟩⟩
    have hreach_x : ∀ v : V, H.Reachable x v := by
      have hcomp : ∀ (w : V) (hw : w ∈ ({x, y}ᶜ : Set V)), H.Reachable x w →
          ∀ v : V, H.Reachable x v := by
        intro w hw hxw v
        by_cases hvx : v = x
        · subst hvx; exact Reachable.refl _
        · by_cases hvy : v = y
          · subst hvy; exact hxyH.reachable
          · have hvV : v ∈ ({x, y}ᶜ : Set V) := fun h ↦ h.elim hvx hvy
            obtain ⟨q⟩ := hRB_conn ⟨w, hw⟩ ⟨v, hvV⟩
            exact hxw.trans ⟨q.map φ⟩
      rcases hcon with ⟨z, hzB, hxz⟩ | ⟨q, hqR, hyq⟩
      · have hzV : z ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_right R hzB
        have hxzH : H.Adj x z := ⟨hxz, Or.inl ⟨Set.mem_insert x R, Set.mem_insert_of_mem y hzB⟩⟩
        exact hcomp z hzV hxzH.reachable
      · have hqV : q ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_left B hqR
        have hyqH : H.Adj y q := ⟨hyq, Or.inr ⟨Set.mem_insert y B, Set.mem_insert_of_mem x hqR⟩⟩
        exact hcomp q hqV (hxyH.reachable.trans hyqH.reachable)
    exact @Connected.mk _ H (fun a b ↦ (hreach_x a).symm.trans (hreach_x b)) ⟨x⟩
  · rw [Set.ncard_insert_of_notMem hy_notB (Set.toFinite B)]
    exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hB_odd)

private lemma exists_edgeWeighting_of_rearranging_extend {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₀ v_other : V} (hv_adj : G.Adj v₀ v_other)
    {R B : Set V} (hRB_disj : Disjoint R B) (hRB_union : R ∪ B = ({v₀, v_other}ᶜ : Set V))
    (hR_indep : G.IsIndepSet R)
    (hRB_conn : ((G.between R B).induce ({v₀, v_other}ᶜ : Set V)).Connected)
    (hB_odd : Odd B.ncard) {u₀ b_end r_end : V}
    (hu₀ : G.neighborSet v₀ ∩ R = {u₀})
    (hb_end : b_end ∈ G.neighborSet v₀ ∩ B)
    (hr_end : r_end ∈ G.neighborSet v_other ∩ R)
    (q : ((G.induce ({v₀, v_other}ᶜ : Set V)).between
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)).Walk
      ⟨b_end, hRB_union ▸ Set.mem_union_right R hb_end.2⟩
      ⟨r_end, hRB_union ▸ Set.mem_union_left B hr_end.2⟩)
    (hq_path : q.IsPath)
    (hu₀_notMem : ⟨u₀, hRB_union ▸ Set.mem_union_left B (by
      have h : u₀ ∈ G.neighborSet v₀ ∩ R := by rw [hu₀]; rfl
      exact h.2)⟩ ∉ q.support) :
    G.HasVertexColoringWeighting 3 := by
  let W : Set V := ({v₀, v_other}ᶜ : Set V)
  let B' : Set V := insert v_other B
  obtain ⟨hRB'_sub, hRB'⟩ := isGoodRBPartition_insert_blue hv_adj.ne hRB_disj hRB_union
    hR_indep hRB_conn hB_odd hr_end
  let φ : (G.induce W).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) →g G.between R B' :=
    { toFun := Subtype.val
      map_rel' := fun hab ↦ ⟨hab.1, hab.2.imp
        (fun ⟨haR, hbB⟩ ↦ ⟨haR, Set.mem_insert_of_mem v_other hbB⟩)
        (fun ⟨haB, hbR⟩ ↦ ⟨Set.mem_insert_of_mem v_other haB, hbR⟩)⟩ }
  let q_V : (G.between R B').Walk b_end r_end := q.map φ
  have hsupp_qV : q_V.support = q.support.map Subtype.val := by rw [Walk.support_map]; rfl
  have hqV_path : q_V.IsPath := by
    rw [Walk.isPath_def, hsupp_qV]
    exact List.Nodup.map Subtype.val_injective hq_path.support_nodup
  have hv_other_notMem : v_other ∉ q_V.support := by
    rw [hsupp_qV, List.mem_map]; rintro ⟨w, -, hw⟩; exact w.2 (Or.inr hw)
  have hu₀_notMem_V : u₀ ∉ q_V.support := by
    rw [hsupp_qV, List.mem_map]; rintro ⟨w, hw, hwu⟩
    have hweq : w = ⟨u₀, hRB_union ▸ Set.mem_union_left B (by
        have h : u₀ ∈ G.neighborSet v₀ ∩ R := by rw [hu₀]; rfl
        exact h.2)⟩ := Subtype.ext hwu
    exact hu₀_notMem (hweq ▸ hw)
  have hadj_end : (G.between R B').Adj r_end v_other :=
    ⟨hr_end.1.symm, Or.inl ⟨hr_end.2, Set.mem_insert v_other B⟩⟩
  let q' : (G.between R B').Walk b_end v_other := q_V.concat hadj_end
  have hq'_path : q'.IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    exact ⟨hqV_path.support_nodup, List.nodup_singleton _, fun a ha b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact fun heq ↦ hv_other_notMem (heq ▸ ha)⟩
  have hq'_nn : ¬ q'.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_concat]; omega
  have hu₀_notMem' : u₀ ∉ q'.support := by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hu₀_notMem_V h
    · have hu₀_mem : u₀ ∈ G.neighborSet v₀ ∩ R := by rw [hu₀]; rfl
      exact (hRB_union ▸ Set.mem_union_left B hu₀_mem.2) (Or.inr h)
  exact exists_edgeWeighting_of_rearranging hRB'_sub hRB' hu₀
    ⟨hb_end.1, Set.mem_insert_of_mem v_other hb_end.2⟩
    ⟨hv_adj, Set.mem_insert v_other B⟩ q' hq'_path hq'_nn hu₀_notMem'

end Helpers

/-! ### 2. Subcase 3: Common Red Neighbor -/

section CommonRedNeighbor

private lemma exists_edgeWeighting_of_common_red_neighbor {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y q z_x : V} (hxy : G.Adj x y)
    {R B : Set V} (hRB_disj : Disjoint R B) (hRB_union : R ∪ B = ({x, y}ᶜ : Set V))
    (hR_indep : G.IsIndepSet R)
    (hRB_conn : ((G.between R B).induce ({x, y}ᶜ : Set V)).Connected)
    (hB_odd : Odd B.ncard) (hz_x : z_x ∈ G.neighborSet x ∩ B)
    (hq_mem : q ∈ G.neighborSet x ∩ G.neighborSet y ∩ R)
    (hx_red : G.neighborSet x ∩ R = {q}) :
    G.HasVertexColoringWeighting 3 := by
  classical
  have hxq : G.Adj x q := hq_mem.1.1
  have hyq : G.Adj y q := hq_mem.1.2
  have hqR : q ∈ R := hq_mem.2
  have hqV : q ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_left B hqR
  have hqx : q ≠ x := fun h ↦ hqV (Or.inl h)
  have hqy : q ≠ y := fun h ↦ hqV (Or.inr h)
  have hz_xV : z_x ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_right R hz_x.2
  have hzx_ne_y : z_x ≠ y := fun h ↦ hz_xV (Or.inr h)
  have hzx_ne_q : z_x ≠ q := fun h ↦ Set.disjoint_left.mp hRB_disj hqR (h ▸ hz_x.2)
  have hyR : y ∉ R := fun h ↦ (hRB_union ▸ Set.mem_union_left B h) (Or.inr rfl)
  have hyB : y ∉ B := fun h ↦ (hRB_union ▸ Set.mem_union_right R h) (Or.inr rfl)
  have hxB : x ∉ B := fun h ↦ (hRB_union ▸ Set.mem_union_right R h) (Or.inl rfl)
  let Gtilde : SimpleGraph (Option V) :=
    { Adj := fun a b ↦ match a, b with
        | none, some v => v = y
        | some u, none => u = y
        | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(x, q)
        | none, none => False
      symm := ⟨by
        rintro (_ | u) (_ | v) h <;> first | exact h |
          exact ⟨h.1.symm, fun heq ↦ h.2.1 (Sym2.eq_swap.trans heq),
            fun heq ↦ h.2.2 (Sym2.eq_swap.trans heq)⟩⟩
      loopless := ⟨by
        rintro (_ | u) h
        · exact h
        · exact G.loopless.irrefl u h.1⟩ }
  let Rtilde : Set (Option V) := insert none (insert (some x) (Option.some '' R))
  let Btilde : Set (Option V) := insert (some y) (Option.some '' B)
  have hRBtilde : IsGoodRBPartition Gtilde Rtilde Btilde := by
    rw [isGoodRBPartition_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_insert_left]
      refine ⟨?_, Set.disjoint_insert_left.mpr ⟨?_, ?_⟩⟩
      · rintro (h | ⟨b, -, hb⟩)
        · cases h
        · cases hb
      · rintro (h | ⟨b, hbB, hb⟩)
        · exact hxy.ne (Option.some.inj h)
        · exact hxB (Option.some.inj hb ▸ hbB)
      · rw [Set.disjoint_insert_right]
        refine ⟨fun ⟨r, hrR, hr⟩ ↦ hyR (Option.some.inj hr ▸ hrR),
          Set.disjoint_left.mpr fun _ ⟨r, hr, hrx⟩ ⟨b, hb, hbx⟩ ↦
            Set.disjoint_left.mp hRB_disj hr (Option.some.inj (hbx.trans hrx.symm) ▸ hb)⟩
    · ext (_ | v)
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (Set.mem_insert none _)⟩
      · simp only [Set.mem_union, Rtilde, Btilde, Set.mem_insert_iff, Set.mem_image,
          Option.some.injEq, Set.mem_univ, iff_true]
        by_cases hvx : v = x
        · exact Or.inl (Or.inr (Or.inl hvx))
        · by_cases hvy : v = y
          · exact Or.inr (Or.inl hvy)
          · have hvV : v ∈ ({x, y}ᶜ : Set V) := fun h ↦ h.elim hvx hvy
            rw [← hRB_union, Set.mem_union] at hvV
            exact hvV.elim (fun h ↦ Or.inl (Or.inr (Or.inr ⟨v, h, rfl⟩)))
              (fun h ↦ Or.inr (Or.inr ⟨v, h, rfl⟩))
    · rw [isIndepSet_iff, Set.pairwise_insert]
      refine ⟨?_, fun b hb _ ↦ ?_⟩
      · rw [Set.pairwise_insert]
        refine ⟨?_, fun b hb _ ↦ ?_⟩
        · rintro a ⟨r, hrR, rfl⟩ b ⟨r', hr'R, rfl⟩ hab hadj
          exact hR_indep hrR hr'R (fun h ↦ hab (congrArg Option.some h)) hadj.1
        · rcases hb with ⟨r, hrR, rfl⟩
          have hrq : ∀ hadj : G.Adj x r, r = q := fun hadj ↦ by
            have hmem : r ∈ G.neighborSet x ∩ R := ⟨hadj, hrR⟩
            rw [hx_red, Set.mem_singleton_iff] at hmem; exact hmem
          exact ⟨fun hadj ↦ hadj.2.2 (by rw [hrq hadj.1]),
            fun hadj ↦ hadj.2.2 (by rw [hrq hadj.1.symm, Sym2.eq_swap])⟩
      · rcases hb with rfl | ⟨r, hrR, rfl⟩
        · exact ⟨fun h ↦ hxy.ne h, fun h ↦ hxy.ne h⟩
        · exact ⟨fun h ↦ hyR (h ▸ hrR), fun h ↦ hyR (h ▸ hrR)⟩
    · let H := Gtilde.between Rtilde Btilde
      let φ : (G.between R B).induce ({x, y}ᶜ : Set V) →g H :=
        { toFun := fun v ↦ some v.1
          map_rel' := fun {a b} hab ↦ by
            have ha_ne_x : a.1 ≠ x := fun h ↦ a.2 (Or.inl h)
            have hb_ne_x : b.1 ≠ x := fun h ↦ b.2 (Or.inl h)
            have hne_xy : s(a.1, b.1) ≠ s(x, y) := fun h ↦
              (Sym2.eq_iff.mp h).elim (fun h1 ↦ ha_ne_x h1.1) (fun h1 ↦ hb_ne_x h1.2)
            have hne_xq : s(a.1, b.1) ≠ s(x, q) := fun h ↦
              (Sym2.eq_iff.mp h).elim (fun h1 ↦ ha_ne_x h1.1) (fun h1 ↦ hb_ne_x h1.2)
            refine ⟨⟨hab.1, hne_xy, hne_xq⟩, hab.2.imp
              (fun ⟨haR, hbB⟩ ↦ ⟨Or.inr (Or.inr ⟨a.1, haR, rfl⟩), Or.inr ⟨b.1, hbB, rfl⟩⟩)
              (fun ⟨haB, hbR⟩ ↦ ⟨Or.inr ⟨a.1, haB, rfl⟩, Or.inr (Or.inr ⟨b.1, hbR, rfl⟩)⟩)⟩ }
      have hnone_y : H.Adj none (some y) :=
        ⟨rfl, Or.inl ⟨Set.mem_insert none _, Set.mem_insert (some y) _⟩⟩
      have hy_q : H.Adj (some y) (some q) := by
        have hne_xy : s(y, q) ≠ s(x, y) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h1 ↦ hxy.ne h1.1.symm) (fun h1 ↦ hqx h1.2)
        have hne_xq : s(y, q) ≠ s(x, q) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h1 ↦ hxy.ne h1.1.symm) (fun h1 ↦ hqy h1.1.symm)
        exact ⟨⟨hyq, hne_xy, hne_xq⟩,
          Or.inr ⟨Set.mem_insert (some y) _, Set.mem_insert_of_mem none
            (Set.mem_insert_of_mem (some x) ⟨q, hqR, rfl⟩)⟩⟩
      have hx_zx : H.Adj (some x) (some z_x) := by
        have hne_xy : s(x, z_x) ≠ s(x, y) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h1 ↦ hzx_ne_y h1.2) (fun h1 ↦ hxy.ne h1.1)
        have hne_xq : s(x, z_x) ≠ s(x, q) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h1 ↦ hzx_ne_q h1.2) (fun h1 ↦ hqx h1.1.symm)
        exact ⟨⟨hz_x.1, hne_xy, hne_xq⟩,
          Or.inl ⟨Set.mem_insert_of_mem none (Set.mem_insert (some x) _),
            Set.mem_insert_of_mem (some y) ⟨z_x, hz_x.2, rfl⟩⟩⟩
      have hreach_q : ∀ v : Option V, H.Reachable (some q) v := by
        rintro (_ | v)
        · exact hy_q.symm.reachable.trans hnone_y.symm.reachable
        · by_cases hvx : v = x
          · subst hvx
            obtain ⟨w⟩ := hRB_conn ⟨q, hqV⟩ ⟨z_x, hz_xV⟩
            exact Reachable.trans ⟨w.map φ⟩ hx_zx.symm.reachable
          · by_cases hvy : v = y
            · subst hvy; exact hy_q.symm.reachable
            · have hvV : v ∈ ({x, y}ᶜ : Set V) := fun h ↦ h.elim hvx hvy
              obtain ⟨w⟩ := hRB_conn ⟨q, hqV⟩ ⟨v, hvV⟩; exact ⟨w.map φ⟩
      exact @Connected.mk _ H (fun a b ↦ (hreach_q a).symm.trans (hreach_q b)) ⟨none⟩
    · have hnot : some y ∉ Option.some '' B := fun ⟨b, hbB, hb⟩ ↦ hyB (Option.some.inj hb ▸ hbB)
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_image_of_injective B (Option.some_injective (α := V))]
      exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hB_odd)
  obtain ⟨ωtilde, hωtilde_bd, hωtilde_col, hωtilde_par⟩ :=
    exists_edgeWeighting_of_isGoodRBPartition hRBtilde
  have he_wy_adj : Gtilde.Adj none (some y) := rfl
  let e_wy : Gtilde.edgeSet := ⟨s(none, some y), Gtilde.mem_edgeSet.mpr he_wy_adj⟩
  have hleaf_none : Gtilde.IsLeaf none := ⟨some y, he_wy_adj, fun b hb ↦ by
    cases b with
    | none => exact False.elim hb
    | some v => exact congrArg some hb⟩
  have hωtilde_wy : ωtilde e_wy = 2 := by
    have hwt : Gtilde.inducedWeight ωtilde none = ωtilde e_wy :=
      inducedWeight_of_isLeaf ωtilde hleaf_none he_wy_adj
    have hev : Even (ωtilde e_wy) := by
      rw [← hwt]; exact (hωtilde_par none).mpr (Set.mem_insert none _)
    have hbd := EdgeLabeling.isKWeighting_iff.mp hωtilde_bd e_wy
    obtain ⟨k, hk⟩ := hev; omega
  let G₀ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(x, q)
      symm := ⟨fun u v h ↦ ⟨h.1.symm, fun he ↦ h.2.1 (Sym2.eq_swap.trans he),
        fun he ↦ h.2.2 (Sym2.eq_swap.trans he)⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  let G_pair : SimpleGraph V :=
    { Adj := fun u v ↦ s(u, v) = s(x, y) ∨ s(u, v) = s(x, q)
      symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap]; exact h⟩
      loopless := ⟨fun u h ↦ by
        rcases h with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact hxy.ne (h2.symm.trans h3)
        · exact hxy.ne (h3.symm.trans h2)
        · exact hqx.symm (h2.symm.trans h3)
        · exact hqx.symm (h3.symm.trans h2)⟩ }
  have hsup : G = G₀ ⊔ G_pair := by
    ext u v; simp only [sup_adj, G₀, G_pair]
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · by_cases hpair : s(u, v) = s(x, y) ∨ s(u, v) = s(x, q)
      · exact Or.inr hpair
      · push Not at hpair; exact Or.inl ⟨huv, hpair.1, hpair.2⟩
    · rcases h with h0 | (h1 | h1)
      · exact h0.1
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxq; exact hxq.symm]
  have hdisj : Disjoint G₀.edgeSet G_pair.edgeSet := by
    rw [Set.disjoint_left]; intro e he₀ hep
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he₀ hep
      rcases hep with h | h <;> [exact he₀.2.1 h; exact he₀.2.2 h]
  let someHom : G₀ →g Gtilde := ⟨Option.some, fun h ↦ h⟩
  let ω₀_G₀ : G₀.EdgeLabeling ℕ := ωtilde.pullback someHom
  let ω_pair : G_pair.EdgeLabeling ℕ := fun _ ↦ 2
  let ω₀ : G.EdgeLabeling ℕ := EdgeLabeling.glue hsup hdisj ω₀_G₀ ω_pair
  have hω₀_bd : ω₀.IsKWeighting 3 := by
    rw [EdgeLabeling.isKWeighting_glue_iff]
    exact ⟨EdgeLabeling.isKWeighting_iff.mpr fun e ↦
        EdgeLabeling.isKWeighting_iff.mp hωtilde_bd (someHom.mapEdgeSet e),
      EdgeLabeling.isKWeighting_const (by omega) (by omega)⟩
  have hG₀_weight_ne : ∀ v : V, v ≠ y →
      G₀.inducedWeight ω₀_G₀ v = Gtilde.inducedWeight ωtilde (some v) := by
    intro v hvy; rw [inducedWeight_def, inducedWeight_def]
    refine Finset.sum_bij (fun e _ ↦ someHom.mapEdgeSet e)
      (fun e he ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
        exact ⟨(someHom.mapEdgeSet e).2, Sym2.mem_map.mpr ⟨v, he.2, rfl⟩⟩)
      (fun _ _ _ _ h ↦ Hom.mapEdgeSet.injective someHom (fun _ _ h ↦ Option.some.inj h) h)
      (fun e he ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
        obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp he.2
        have hadj : Gtilde.Adj (some v) b := Gtilde.mem_edgeSet.mp (hb ▸ e.2)
        cases b with
        | none => exact False.elim (hvy hadj)
        | some w =>
          refine ⟨⟨s(v, w), G₀.mem_edgeSet.mpr hadj⟩, ?_, Subtype.ext (by simp [someHom, hb])⟩
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨G₀.mem_edgeSet.mpr hadj, Sym2.mem_mk_left v w⟩)
      (fun _ _ ↦ rfl)
  have hG₀_weight_y :
      G₀.inducedWeight ω₀_G₀ y + 2 = Gtilde.inducedWeight ωtilde (some y) := by
    let S₀ := (Set.toFinite {e : G₀.edgeSet | e.1 ∈ G₀.incidenceSet y}).toFinset
    let S₁ := (Set.toFinite {e : Gtilde.edgeSet | e.1 ∈ Gtilde.incidenceSet (some y)}).toFinset
    have he_wy_mem : e_wy ∈ S₁ := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨e_wy.2, Sym2.mem_mk_right none (some y)⟩
    have hbij : ∑ e ∈ S₀, ω₀_G₀ e = ∑ e ∈ S₁.erase e_wy, ωtilde e := by
      refine Finset.sum_bij (fun e _ ↦ someHom.mapEdgeSet e)
        (fun e he ↦ by
          rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
          refine ⟨fun heq ↦ ?_, ⟨(someHom.mapEdgeSet e).2, Sym2.mem_map.mpr ⟨y, he.2, rfl⟩⟩⟩
          have hmem : (none : Option V) ∈ (someHom.mapEdgeSet e).1 := by
            rw [heq]; exact Sym2.mem_mk_left none (some y)
          rcases Sym2.mem_map.mp hmem with ⟨_, _, hcon⟩; cases hcon)
        (fun _ _ _ _ h ↦ Hom.mapEdgeSet.injective someHom (fun _ _ h ↦ Option.some.inj h) h)
        (fun e he ↦ by
          rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
          obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp he.2.2
          have hadj : Gtilde.Adj (some y) b := Gtilde.mem_edgeSet.mp (hb ▸ e.2)
          cases b with
          | none => exact False.elim (he.1 (Subtype.ext (by rw [hb, Sym2.eq_swap])))
          | some w =>
            refine ⟨⟨s(y, w), G₀.mem_edgeSet.mpr hadj⟩, ?_, Subtype.ext (by simp [someHom, hb])⟩
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨G₀.mem_edgeSet.mpr hadj, Sym2.mem_mk_left y w⟩)
        (fun _ _ ↦ rfl)
    rw [inducedWeight_def, inducedWeight_def]
    change ∑ e ∈ S₀, ω₀_G₀ e + 2 = ∑ e ∈ S₁, ωtilde e
    rw [hbij, ← hωtilde_wy, add_comm,
      Finset.add_sum_erase S₁ (ωtilde : Gtilde.edgeSet → ℕ) he_wy_mem]
  let ep_xy : G_pair.edgeSet := ⟨s(x, y), G_pair.mem_edgeSet.mpr (Or.inl rfl)⟩
  let ep_xq : G_pair.edgeSet := ⟨s(x, q), G_pair.mem_edgeSet.mpr (Or.inr rfl)⟩
  have hep_ne : ep_xy ≠ ep_xq := fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, y) = s(x, q))).elim
      (fun h1 ↦ hqy h1.2.symm) (fun h1 ↦ hxy.ne h1.2.symm)
  have hGpair_deg_x : G_pair.inducedWeight ω_pair x = 4 := by
    rw [inducedWeight_def]
    have hS : (Set.toFinite {e : G_pair.edgeSet | e.1 ∈ G_pair.incidenceSet x}).toFinset =
        {ep_xy, ep_xq} := by
      ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        G_pair.edge_mem_incidenceSet_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> exact Sym2.mem_mk_left _ _⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hx
      rcases G_pair.mem_edgeSet.mp (hw ▸ e.2) with h | h <;> rw [Sym2.eq_iff] at h
      · exact Or.inl (Subtype.ext (hw.trans (h.elim (fun h1 ↦ by rw [h1.2])
          (fun h1 ↦ False.elim (hxy.ne h1.1)))))
      · exact Or.inr (Subtype.ext (hw.trans (h.elim (fun h1 ↦ by rw [h1.2])
          (fun h1 ↦ False.elim (hqx h1.1.symm)))))
    rw [hS, Finset.sum_pair hep_ne]
  have hGpair_deg_y : G_pair.inducedWeight ω_pair y = 2 := by
    rw [inducedWeight_def]
    have hS : (Set.toFinite {e : G_pair.edgeSet | e.1 ∈ G_pair.incidenceSet y}).toFinset =
        {ep_xy} := by
      ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        G_pair.edge_mem_incidenceSet_iff, Finset.mem_singleton]
      refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ Sym2.mem_mk_right _ _⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hy
      rcases G_pair.mem_edgeSet.mp (hw ▸ e.2) with h | h <;> rw [Sym2.eq_iff] at h
      · exact Subtype.ext (hw.trans (h.elim (fun h1 ↦ False.elim (hxy.ne h1.1.symm))
          (fun h1 ↦ by rw [h1.2, Sym2.eq_swap])))
      · exact False.elim (h.elim (fun h1 ↦ hxy.ne.symm h1.1) (fun h1 ↦ hqy h1.1.symm))
    rw [hS, Finset.sum_singleton]
  have hGpair_deg_q : G_pair.inducedWeight ω_pair q = 2 := by
    rw [inducedWeight_def]
    have hS : (Set.toFinite {e : G_pair.edgeSet | e.1 ∈ G_pair.incidenceSet q}).toFinset =
        {ep_xq} := by
      ext e; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        G_pair.edge_mem_incidenceSet_iff, Finset.mem_singleton]
      refine ⟨fun hq' ↦ ?_, fun h ↦ h ▸ Sym2.mem_mk_right _ _⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hq'
      rcases G_pair.mem_edgeSet.mp (hw ▸ e.2) with h | h <;> rw [Sym2.eq_iff] at h
      · exact False.elim (h.elim (fun h1 ↦ hqx h1.1) (fun h1 ↦ hqy h1.1))
      · exact Subtype.ext (hw.trans (h.elim (fun h1 ↦ False.elim (hqx h1.1))
          (fun h1 ↦ by rw [h1.2, Sym2.eq_swap])))
    rw [hS, Finset.sum_singleton]
  have hGpair_deg_other : ∀ v : V, v ≠ x → v ≠ y → v ≠ q →
      G_pair.inducedWeight ω_pair v = 0 := fun v hvx hvy hvq ↦
    inducedWeight_eq_zero_of_forall_not_adj _ fun _ hvw ↦ by
      rcases hvw with h | h
      · exact (Sym2.eq_iff.mp h).elim (fun h1 ↦ hvx h1.1) (fun h1 ↦ hvy h1.1)
      · exact (Sym2.eq_iff.mp h).elim (fun h1 ↦ hvx h1.1) (fun h1 ↦ hvq h1.1)
  have hω₀_wt_y : G.inducedWeight ω₀ y = Gtilde.inducedWeight ωtilde (some y) := by
    dsimp only [ω₀]; rw [inducedWeight_glue, hGpair_deg_y, hG₀_weight_y]
  have hω₀_wt_x : G.inducedWeight ω₀ x = Gtilde.inducedWeight ωtilde (some x) + 4 := by
    dsimp only [ω₀]; rw [inducedWeight_glue, hGpair_deg_x, hG₀_weight_ne x hxy.ne]
  have hω₀_wt_q : G.inducedWeight ω₀ q = Gtilde.inducedWeight ωtilde (some q) + 2 := by
    dsimp only [ω₀]; rw [inducedWeight_glue, hGpair_deg_q, hG₀_weight_ne q hqy]
  have hω₀_wt_other : ∀ v : V, v ≠ x → v ≠ y → v ≠ q →
      G.inducedWeight ω₀ v = Gtilde.inducedWeight ωtilde (some v) := fun v hvx hvy hvq ↦ by
    dsimp only [ω₀]; rw [inducedWeight_glue, hG₀_weight_ne v hvy,
      hGpair_deg_other v hvx hvy hvq, add_zero]
  have hω₀_par : ∀ v : V, Even (G.inducedWeight ω₀ v) ↔ v ∈ insert x R := fun v ↦ by
    have hmem : (some v ∈ Rtilde) ↔ v ∈ insert x R := by
      simp only [Rtilde, Set.mem_insert_iff, Set.mem_image, Option.some.injEq]
      refine ⟨?_, ?_⟩
      · rintro (h | h | ⟨r, hr, hrv⟩)
        · cases h
        · exact Or.inl h
        · exact Or.inr (hrv ▸ hr)
      · rintro (rfl | hvR)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨v, hvR, rfl⟩)
    rw [← hmem, ← hωtilde_par (some v)]
    by_cases hvx : v = x
    · subst hvx; rw [hω₀_wt_x]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 2, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 2, by omega⟩⟩
    · by_cases hvy : v = y
      · subst hvy; rw [hω₀_wt_y]
      · by_cases hvq : v = q
        · subst hvq; rw [hω₀_wt_q]
          exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
        · rw [hω₀_wt_other v hvx hvy hvq]
  have hω₀_no_other_conflict : ∀ u v : V, G.Adj u v → s(u, v) ≠ s(x, q) →
      G.inducedWeight ω₀ u ≠ G.inducedWeight ω₀ v := by
    intro u v huv hne_xq heq
    by_cases huR : u ∈ insert x R <;> by_cases hvR : v ∈ insert x R
    · rcases huR with rfl | huR <;> rcases hvR with rfl | hvR
      · exact huv.ne rfl
      · have hmem : v ∈ G.neighborSet u ∩ R := ⟨huv, hvR⟩
        rw [hx_red, Set.mem_singleton_iff] at hmem; exact hne_xq (by rw [hmem])
      · have hmem : u ∈ G.neighborSet v ∩ R := ⟨huv.symm, huR⟩
        rw [hx_red, Set.mem_singleton_iff] at hmem; exact hne_xq (by rw [hmem, Sym2.eq_swap])
      · exact hR_indep huR hvR huv.ne huv
    · exact hvR ((hω₀_par v).mp (heq ▸ (hω₀_par u).mpr huR))
    · exact huR ((hω₀_par u).mp (heq.symm ▸ (hω₀_par v).mpr hvR))
    · have hu_ne_x : u ≠ x := fun h ↦ huR (Or.inl h)
      have hv_ne_x : v ≠ x := fun h ↦ hvR (Or.inl h)
      have hu_ne_q : u ≠ q := fun h ↦ huR (Or.inr (h ▸ hqR))
      have hv_ne_q : v ≠ q := fun h ↦ hvR (Or.inr (h ▸ hqR))
      have hu_eq : G.inducedWeight ω₀ u = Gtilde.inducedWeight ωtilde (some u) := by
        by_cases huy : u = y
        · subst huy; exact hω₀_wt_y
        · exact hω₀_wt_other u hu_ne_x huy hu_ne_q
      have hv_eq : G.inducedWeight ω₀ v = Gtilde.inducedWeight ωtilde (some v) := by
        by_cases hvy : v = y
        · subst hvy; exact hω₀_wt_y
        · exact hω₀_wt_other v hv_ne_x hvy hv_ne_q
      have hne_xy : s(u, v) ≠ s(x, y) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun h1 ↦ hu_ne_x h1.1) (fun h1 ↦ hv_ne_x h1.2)
      have hadj_tilde : Gtilde.Adj (some u) (some v) :=
        show G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(x, q) from ⟨huv, hne_xy, hne_xq⟩
      exact hωtilde_col hadj_tilde (hu_eq ▸ hv_eq ▸ heq)
  by_cases hconf : G.inducedWeight ω₀ x = G.inducedWeight ω₀ q
  swap
  · refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω₀, hω₀_bd, fun u v huv ↦ ?_⟩
    by_cases hxq_e : s(u, v) = s(x, q)
    · rcases Sym2.eq_iff.mp hxq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hconf
      · exact fun h ↦ hconf h.symm
    · exact hω₀_no_other_conflict u v huv hxq_e
  let e_xy : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
  let e_xq : G.edgeSet := ⟨s(x, q), G.mem_edgeSet.mpr hxq⟩
  let e_yq : G.edgeSet := ⟨s(y, q), G.mem_edgeSet.mpr hyq⟩
  have hω₀_xy : ω₀ e_xy = 2 := by
    have heq : e_xy = (Hom.ofLE (hsup ▸ le_sup_right : G_pair ≤ G)).mapEdgeSet ep_xy :=
      Subtype.ext rfl
    rw [heq]; dsimp only [ω₀]; rw [EdgeLabeling.glue_apply_right]
  have hω₀_xq : ω₀ e_xq = 2 := by
    have heq : e_xq = (Hom.ofLE (hsup ▸ le_sup_right : G_pair ≤ G)).mapEdgeSet ep_xq :=
      Subtype.ext rfl
    rw [heq]; dsimp only [ω₀]; rw [EdgeLabeling.glue_apply_right]
  have he_ne₁ : e_xy ≠ e_yq := fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, y) = s(y, q))).elim
      (fun h1 ↦ hxy.ne h1.1) (fun h1 ↦ hqx h1.1.symm)
  have he_ne₂ : e_xq ≠ e_yq := fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, q) = s(y, q))).elim
      (fun h1 ↦ hxy.ne h1.1) (fun h1 ↦ hqx h1.1.symm)
  have he_ne₃ : e_xy ≠ e_xq := fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h : s(x, y) = s(x, q))).elim
      (fun h1 ↦ hqy h1.2.symm) (fun h1 ↦ hxy.ne h1.2.symm)
  let μ : ℕ := ω₀ e_yq
  have hμ_bd : 1 ≤ μ ∧ μ ≤ 3 := ⟨hω₀_bd.one_le e_yq, hω₀_bd.le e_yq⟩
  let a : ℕ := if μ = 2 then 1 else μ
  let b : ℕ := if μ = 2 then 3 else 2
  have hab_bd : 1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧ a + b = 2 + μ ∧ a ≠ 2 := by
    dsimp only [a, b]; split_ifs <;> omega
  let ω₁ : G.EdgeLabeling ℕ := ω₀.update e_xy a
  let ω₂ : G.EdgeLabeling ℕ := ω₁.update e_xq a
  let ω : G.EdgeLabeling ℕ := ω₂.update e_yq b
  have hω_bd : ω.IsKWeighting 3 :=
    ((hω₀_bd.update e_xy hab_bd.1 hab_bd.2.1).update e_xq hab_bd.1 hab_bd.2.1).update
      e_yq hab_bd.2.2.1 hab_bd.2.2.2.1
  have hω₁_xq : ω₁ e_xq = 2 := by
    dsimp only [ω₁]; rw [EdgeLabeling.update_of_ne _ he_ne₃.symm, hω₀_xq]
  have hω₂_yq : ω₂ e_yq = μ := by
    dsimp only [ω₂, ω₁]
    rw [EdgeLabeling.update_of_ne _ he_ne₂.symm, EdgeLabeling.update_of_ne _ he_ne₁.symm]
  have hω_same : ∀ v : V, v ≠ x → G.inducedWeight ω v = G.inducedWeight ω₀ v := by
    intro v hvx
    by_cases hvy : v = y
    · subst hvy
      have h1 : G.inducedWeight ω₁ v + 2 = G.inducedWeight ω₀ v + a :=
        hω₀_xy ▸ inducedWeight_update_add_of_mem ω₀ e_xy a (v := v) (Sym2.mem_mk_right x v)
      have h2 : G.inducedWeight ω₂ v = G.inducedWeight ω₁ v :=
        inducedWeight_update_of_notMem ω₁ e_xq a (v := v)
          (by simp [e_xq, hxy.ne.symm, hqy.symm])
      have h3 : G.inducedWeight ω v + μ = G.inducedWeight ω₂ v + b :=
        hω₂_yq ▸ inducedWeight_update_add_of_mem ω₂ e_yq b (v := v) (Sym2.mem_mk_left v q)
      omega
    · by_cases hvq : v = q
      · subst hvq
        have h1 : G.inducedWeight ω₁ v = G.inducedWeight ω₀ v :=
          inducedWeight_update_of_notMem ω₀ e_xy a (v := v) (by simp [e_xy, hqx, hqy])
        have h2 : G.inducedWeight ω₂ v + 2 = G.inducedWeight ω₁ v + a :=
          hω₁_xq ▸ inducedWeight_update_add_of_mem ω₁ e_xq a (v := v) (Sym2.mem_mk_right x v)
        have h3 : G.inducedWeight ω v + μ = G.inducedWeight ω₂ v + b :=
          hω₂_yq ▸ inducedWeight_update_add_of_mem ω₂ e_yq b (v := v) (Sym2.mem_mk_right y v)
        omega
      · rw [inducedWeight_update_of_notMem _ e_yq b (by simp [e_yq, hvy, hvq]),
          inducedWeight_update_of_notMem _ e_xq a (by simp [e_xq, hvx, hvq]),
          inducedWeight_update_of_notMem _ e_xy a (by simp [e_xy, hvx, hvy])]
  have hω_x : G.inducedWeight ω x + 4 = G.inducedWeight ω₀ x + 2 * a := by
    have h1 : G.inducedWeight ω₁ x + 2 = G.inducedWeight ω₀ x + a :=
      hω₀_xy ▸ inducedWeight_update_add_of_mem ω₀ e_xy a (v := x) (Sym2.mem_mk_left x y)
    have h2 : G.inducedWeight ω₂ x + 2 = G.inducedWeight ω₁ x + a :=
      hω₁_xq ▸ inducedWeight_update_add_of_mem ω₁ e_xq a (v := x) (Sym2.mem_mk_left x q)
    have h3 : G.inducedWeight ω x = G.inducedWeight ω₂ x :=
      inducedWeight_update_of_notMem ω₂ e_yq b (v := x) (by simp [e_yq, hxy.ne, hqx.symm])
    omega
  have hx_ev : Even (G.inducedWeight ω x) := by
    obtain ⟨k, hk⟩ := (hω₀_par x).mpr (Set.mem_insert x R)
    rw [Nat.even_iff]; omega
  have hxq_ne : G.inducedWeight ω x ≠ G.inducedWeight ω q := by
    rw [hω_same q hqx, ← hconf]; omega
  have hx_ne_adj : ∀ w : V, G.Adj x w → G.inducedWeight ω x ≠ G.inducedWeight ω w := by
    intro w hxw heq
    by_cases hwR : w ∈ R
    · have hwq : w = q := by
        have hmem : w ∈ G.neighborSet x ∩ R := ⟨hxw, hwR⟩
        rw [hx_red, Set.mem_singleton_iff] at hmem; exact hmem
      exact hxq_ne (hwq ▸ heq)
    · have hwo : Odd (G.inducedWeight ω w) := by
        rw [hω_same w hxw.ne.symm]
        exact Nat.not_even_iff_odd.mp fun hev ↦ by
          rcases (hω₀_par w).mp hev with rfl | h
          · exact hxw.ne rfl
          · exact hwR h
      exact Nat.not_even_iff_odd.mpr hwo (heq ▸ hx_ev)
  refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω, hω_bd, fun u v huv heq ↦ ?_⟩
  by_cases hux : u = x
  · subst hux; exact hx_ne_adj v huv heq
  · by_cases hvx : v = x
    · subst hvx; exact hx_ne_adj u huv.symm heq.symm
    · have hne_xq : s(u, v) ≠ s(x, q) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun h1 ↦ hux h1.1) (fun h1 ↦ hvx h1.2)
      rw [hω_same u hux, hω_same v hvx] at heq
      exact hω₀_no_other_conflict u v huv hne_xq heq

end CommonRedNeighbor

/-! ### 3. Main Odd-Blue Theorem -/

section MainOddBlue

/-- **Odd-blue cases of Keusch's Theorem 1.**
Given an edge `{x, y}` in a finite simple graph `G`, a partition `R ⊔ B = {x, y}ᶜ` with `R`
independent, `((G.between R B).induce {x, y}ᶜ).Connected`, `Odd B.ncard`, neighbors
`z_x ∈ N(x) ∩ B` and `z_y ∈ N(y) ∩ {x, y}ᶜ`, and a simple path `p` from `z_x` to `z_y` in
`G[V \ {x, y}](R, B)` whose internal vertices are adjacent to neither `x` nor `y`, `G` admits a
vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_odd_blue {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (R B : Set V)
    (hRB_disj : Disjoint R B) (hRB_union : R ∪ B = ({x, y}ᶜ : Set V))
    (hR_indep : G.IsIndepSet R)
    (hRB_conn : ((G.between R B).induce ({x, y}ᶜ : Set V)).Connected)
    (hB_odd : Odd B.ncard) {z_x z_y : V}
    (hz_x : z_x ∈ G.neighborSet x ∩ B)
    (hz_y : z_y ∈ G.neighborSet y ∩ ({x, y}ᶜ : Set V))
    (p : ((G.induce ({x, y}ᶜ : Set V)).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)).Walk
      ⟨z_x, hRB_union ▸ Set.mem_union_right R hz_x.2⟩ ⟨z_y, hz_y.2⟩)
    (hp_path : p.IsPath)
    (hp_avoid : ∀ i : ℕ, 0 < i → i < p.length →
      ¬ G.Adj x (p.getVert i).1 ∧ ¬ G.Adj y (p.getVert i).1) :
    G.HasVertexColoringWeighting 3 := by
  classical
  by_cases hxR0 : (G.neighborSet x ∩ R).ncard = 0
  · have hxR_empty : G.neighborSet x ∩ R = ∅ := ((Set.ncard_eq_zero (Set.toFinite _)).mp hxR0)
    exact hasVertexColoringWeighting_of_isGoodRBPartition
      (isGoodRBPartition_insert_red_blue hxy hRB_disj hRB_union hR_indep hRB_conn hB_odd
        hxR_empty (Or.inl ⟨z_x, hz_x.2, hz_x.1⟩))
  · have hxR_pos : 0 < (G.neighborSet x ∩ R).ncard := Nat.pos_of_ne_zero hxR0
    by_cases hyR0 : (G.neighborSet y ∩ R).ncard = 0
    · have hyR_empty : G.neighborSet y ∩ R = ∅ := ((Set.ncard_eq_zero (Set.toFinite _)).mp hyR0)
      have hRB_union' : R ∪ B = ({y, x}ᶜ : Set V) := by rw [Set.pair_comm]; exact hRB_union
      have hRB_conn' : ((G.between R B).induce ({y, x}ᶜ : Set V)).Connected := by
        rw [Set.pair_comm]; exact hRB_conn
      obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).mp hxR_pos
      exact hasVertexColoringWeighting_of_isGoodRBPartition
        (isGoodRBPartition_insert_red_blue hxy.symm hRB_disj hRB_union' hR_indep hRB_conn' hB_odd
          hyR_empty (Or.inr ⟨q, hq.2, hq.1⟩))
    · have hyR_pos : 0 < (G.neighborSet y ∩ R).ncard := Nat.pos_of_ne_zero hyR0
      by_cases hxR2 : 2 ≤ (G.neighborSet x ∩ R).ncard
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).mp hyR_pos
        obtain ⟨hsub, hRB'⟩ := isGoodRBPartition_insert_blue hxy.ne hRB_disj hRB_union hR_indep
          hRB_conn hB_odd hq
        have hpar : Even (G.neighborSet x ∩ R).ncard ∨
            1 ≤ (G.neighborSet x ∩ insert y B).ncard :=
          Or.inr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy, Set.mem_insert y B⟩)
        exact exists_edgeWeighting_of_remaining_vertex hsub hRB' hxR2 hpar
      · by_cases hyR2 : 2 ≤ (G.neighborSet y ∩ R).ncard
        · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).mp hxR_pos
          have hRB_union' : R ∪ B = ({y, x}ᶜ : Set V) := by rw [Set.pair_comm]; exact hRB_union
          have hRB_conn' : ((G.between R B).induce ({y, x}ᶜ : Set V)).Connected := by
            rw [Set.pair_comm]; exact hRB_conn
          obtain ⟨hsub, hRB'⟩ := isGoodRBPartition_insert_blue hxy.ne.symm hRB_disj hRB_union'
            hR_indep hRB_conn' hB_odd hq
          have hpar : Even (G.neighborSet y ∩ R).ncard ∨
              1 ≤ (G.neighborSet y ∩ insert x B).ncard :=
            Or.inr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxy.symm, Set.mem_insert x B⟩)
          exact exists_edgeWeighting_of_remaining_vertex hsub hRB' hyR2 hpar
        · have hxR1 : (G.neighborSet x ∩ R).ncard = 1 := by omega
          have hyR1 : (G.neighborSet y ∩ R).ncard = 1 := by omega
          obtain ⟨z_x', hz_x'_eq⟩ := Set.ncard_eq_one.mp hxR1
          obtain ⟨z_y', hz_y'_eq⟩ := Set.ncard_eq_one.mp hyR1
          have hz_x'_mem : z_x' ∈ G.neighborSet x ∩ R := by rw [hz_x'_eq]; rfl
          have hz_y'_mem : z_y' ∈ G.neighborSet y ∩ R := by rw [hz_y'_eq]; rfl
          by_cases hsame : z_x' = z_y'
          · have hq_mem : z_x' ∈ G.neighborSet x ∩ G.neighborSet y ∩ R :=
              ⟨⟨hz_x'_mem.1, hsame ▸ hz_y'_mem.1⟩, hz_x'_mem.2⟩
            exact exists_edgeWeighting_of_common_red_neighbor hxy hRB_disj hRB_union hR_indep
              hRB_conn hB_odd hz_x hq_mem hz_x'_eq
          · have hz_x'V : z_x' ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_left B hz_x'_mem.2
            have hz_y'V : z_y' ∈ ({x, y}ᶜ : Set V) := hRB_union ▸ Set.mem_union_left B hz_y'_mem.2
            have hz_x'_notMem_p : ⟨z_x', hz_x'V⟩ ∉ p.support := by
              intro hmem
              obtain ⟨i, hi, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
              by_cases hi0 : i = 0
              · subst hi0
                have hzx_eq : z_x = z_x' := by
                  have := congrArg Subtype.val hi; simpa [Walk.getVert_zero] using this
                exact Set.disjoint_left.mp hRB_disj hz_x'_mem.2 (hzx_eq ▸ hz_x.2)
              · by_cases hiL : i = p.length
                · subst hiL
                  have hzy_eq : z_y = z_x' := by
                    have := congrArg Subtype.val hi; simpa [Walk.getVert_length] using this
                  have hzy_mem : z_y ∈ G.neighborSet y ∩ R := ⟨hz_y.1, hzy_eq ▸ hz_x'_mem.2⟩
                  rw [hz_y'_eq, Set.mem_singleton_iff] at hzy_mem
                  exact hsame (hzy_eq.symm.trans hzy_mem)
                · exact (hp_avoid i (by omega) (by omega)).1
                    ((congrArg Subtype.val hi : (p.getVert i).1 = z_x') ▸ hz_x'_mem.1)
            by_cases hzyR : z_y ∈ R
            · exact exists_edgeWeighting_of_rearranging_extend hxy hRB_disj hRB_union hR_indep
                hRB_conn hB_odd hz_x'_eq hz_x ⟨hz_y.1, hzyR⟩ p hp_path hz_x'_notMem_p
            · have hzyB : z_y ∈ B := by
                have hmem := hz_y.2; rw [← hRB_union, Set.mem_union] at hmem
                exact hmem.resolve_left hzyR
              let W : Set V := ({x, y}ᶜ : Set V)
              let H : SimpleGraph W :=
                (G.induce W).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)
              have hH_conn : H.Connected := (induceBetweenIso G W R B).connected_iff.mpr hRB_conn
              obtain ⟨T, hTH, hT, hpT⟩ := hH_conn.exists_isTree_le_of_isPath hp_path
              let a : W :=
                ⟨z_x, show z_x ∈ ({x, y}ᶜ : Set V) from hRB_union ▸ Set.mem_union_right R hz_x.2⟩
              let b : W := ⟨z_y, hz_y.2⟩
              let c : W := ⟨z_x', hz_x'V⟩
              let d : W := ⟨z_y', hz_y'V⟩
              have hcd : c ≠ d := fun h ↦ hsame (congrArg Subtype.val h)
              let pT : T.Walk a b := p.transfer T hpT
              have hpT_path : pT.IsPath := by
                rw [Walk.isPath_def, Walk.support_transfer]; exact hp_path.support_nodup
              have hpT_eq : pT = hT.uniquePath a b := hT.uniquePath_eq_of_isPath hpT_path
              have hc_notMem : c ∉ (hT.uniquePath a b).support := by
                rw [← hpT_eq, Walk.support_transfer]; exact hz_x'_notMem_p
              rcases hT.notMem_uniquePath_or_notMem_uniquePath hcd (Or.inl hc_notMem) with
                hd_notMem | hc_notMem'
              · have hRB_union' : R ∪ B = ({y, x}ᶜ : Set V) := by
                  rw [Set.pair_comm]; exact hRB_union
                have hRB_conn' : ((G.between R B).induce ({y, x}ᶜ : Set V)).Connected := by
                  rw [Set.pair_comm]; exact hRB_conn
                let H' : SimpleGraph ({y, x}ᶜ : Set V) :=
                  (G.induce ({y, x}ᶜ : Set V)).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)
                let φ : T →g H' :=
                  { toFun := fun v ↦ ⟨v.1, fun h ↦ v.2 (h.elim Or.inr Or.inl)⟩
                    map_rel' := fun h ↦ hTH h }
                let q : H'.Walk ⟨z_y, fun h ↦ hz_y.2 (h.elim Or.inr Or.inl)⟩
                    ⟨z_x', fun h ↦ hz_x'V (h.elim Or.inr Or.inl)⟩ :=
                  (hT.uniquePath b c).map φ
                have hq_path : q.IsPath := by
                  rw [Walk.isPath_def, Walk.support_map]
                  exact List.Nodup.map (fun u v (h : φ u = φ v) ↦
                    Subtype.ext (congrArg Subtype.val h : (φ u).1 = (φ v).1))
                    (hT.uniquePath_isPath b c).support_nodup
                have hq_avoid : ⟨z_y', fun h ↦ hz_y'V (h.elim Or.inr Or.inl)⟩ ∉ q.support := by
                  rw [Walk.support_map, List.mem_map]
                  rintro ⟨w, hw, hweq⟩
                  exact hd_notMem
                    ((Subtype.ext (congrArg Subtype.val hweq : (φ w).1 = d.1) : w = d) ▸ hw)
                exact exists_edgeWeighting_of_rearranging_extend hxy.symm hRB_disj hRB_union'
                  hR_indep hRB_conn' hB_odd hz_y'_eq ⟨hz_y.1, hzyB⟩ hz_x'_mem q hq_path hq_avoid
              · let q : H.Walk a d :=
                  (hT.uniquePath a d).transfer H fun _ he ↦
                    edgeSet_mono hTH ((hT.uniquePath a d).edges_subset_edgeSet he)
                have hq_path : q.IsPath := by
                  rw [Walk.isPath_def, Walk.support_transfer]
                  exact (hT.uniquePath_isPath a d).support_nodup
                have hq_avoid : c ∉ q.support := by rw [Walk.support_transfer]; exact hc_notMem'
                exact exists_edgeWeighting_of_rearranging_extend hxy hRB_disj hRB_union hR_indep
                  hRB_conn hB_odd hz_x'_eq hz_x hz_y'_mem q hq_path hq_avoid

end MainOddBlue

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_odd_blue` on
`⊤ : SimpleGraph (Fin 4)` with `x = 0`, `y = 1`, `R = {3}`, `B = {2}`, and `z_x = z_y = 2`
(exercising Subcase 3 with a common red neighbor `q = 3`). -/
theorem exists_edgeWeighting_of_odd_blue_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).HasVertexColoringWeighting 3 := by
  let G : SimpleGraph (Fin 4) := ⊤
  let R : Set (Fin 4) := {3}
  let B : Set (Fin 4) := {2}
  have hxy : G.Adj 0 1 := by decide
  have hRB_disj : Disjoint R B := Set.disjoint_left.mpr fun a ha hb ↦ by
    simp only [R, B, Set.mem_singleton_iff] at ha hb; subst ha; exact absurd hb (by decide)
  have hRB_union : R ∪ B = ({(0 : Fin 4), 1}ᶜ : Set (Fin 4)) := by
    ext a; fin_cases a <;> simp [R, B]
  have hR_indep : G.IsIndepSet R := fun a ha b hb hab _ ↦ by
    simp only [R, Set.mem_singleton_iff] at ha hb; exact hab (ha.trans hb.symm)
  have hRB_conn : ((G.between R B).induce ({(0 : Fin 4), 1}ᶜ : Set (Fin 4))).Connected := by
    have hadj : ((G.between R B).induce ({(0 : Fin 4), 1}ᶜ : Set (Fin 4))).Adj
        ⟨2, by decide⟩ ⟨3, by decide⟩ := ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
    have hto2 : ∀ v : ({(0 : Fin 4), 1}ᶜ : Set (Fin 4)),
        ((G.between R B).induce ({(0 : Fin 4), 1}ᶜ : Set (Fin 4))).Reachable
          ⟨2, by decide⟩ v := by
      rintro ⟨v, hv⟩; fin_cases v
      · exact absurd (Or.inl rfl) hv
      · exact absurd (Or.inr rfl) hv
      · exact Reachable.refl _
      · exact hadj.reachable
    exact @Connected.mk _ _ (fun a b ↦ (hto2 a).symm.trans (hto2 b)) ⟨⟨2, by decide⟩⟩
  have hB_odd : Odd B.ncard := by rw [Set.ncard_singleton]; exact ⟨0, rfl⟩
  have hz_x : (2 : Fin 4) ∈ G.neighborSet 0 ∩ B := ⟨by decide, rfl⟩
  have hz_y : (2 : Fin 4) ∈ G.neighborSet 1 ∩ ({(0 : Fin 4), 1}ᶜ : Set (Fin 4)) :=
    ⟨by decide, by decide⟩
  exact exists_edgeWeighting_of_odd_blue hxy R B hRB_disj hRB_union hR_indep hRB_conn hB_odd
    hz_x hz_y Walk.nil Walk.IsPath.nil (fun i hi0 hiL ↦ by simp at hiL)

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_odd_blue` on a `5`-vertex graph
with `x = 0`, `y = 1`, `R = {3, 4}`, `B = {2}`, and `z_x = z_y = 2` (exercising Subcase 4b with
distinct red neighbors `3 ≠ 4`). -/
theorem exists_edgeWeighting_of_odd_blue_fin5 :
    (SimpleGraph.fromRel fun a b : Fin 5 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
      (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
      (a = 2 ∧ (b = 3 ∨ b = 4))).HasVertexColoringWeighting 3 := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 4))
  have hadj : ∀ a b : Fin 5, G.Adj a b ↔ a ≠ b ∧
      (((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
        (a = 2 ∧ (b = 3 ∨ b = 4))) ∨
       ((b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨ (b = 1 ∧ (a = 2 ∨ a = 4)) ∨
        (b = 2 ∧ (a = 3 ∨ a = 4)))) := fun a b ↦ by simp [G, fromRel_adj]
  let R : Set (Fin 5) := {3, 4}
  let B : Set (Fin 5) := {2}
  have hxy : G.Adj 0 1 := (hadj 0 1).mpr (by decide)
  have hRB_disj : Disjoint R B := Set.disjoint_left.mpr fun a ha hb ↦ by
    simp only [R, B, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> exact absurd hb (by decide)
  have hRB_union : R ∪ B = ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)) := by
    ext a; simp only [R, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_compl_iff]; fin_cases a <;> decide
  have hR_indep : G.IsIndepSet R := fun a ha b hb hab h ↦ by
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb; rw [hadj] at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact absurd h (by decide)
  have hRB_conn : ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Connected := by
    have h23 : ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Adj
        ⟨2, by decide⟩ ⟨3, by decide⟩ :=
      ⟨(hadj 2 3).mpr (by decide), Or.inr ⟨rfl, Or.inl rfl⟩⟩
    have h24 : ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Adj
        ⟨2, by decide⟩ ⟨4, by decide⟩ :=
      ⟨(hadj 2 4).mpr (by decide), Or.inr ⟨rfl, Or.inr rfl⟩⟩
    have hto2 : ∀ v : ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)),
        ((G.between R B).induce ({(0 : Fin 5), 1}ᶜ : Set (Fin 5))).Reachable
          ⟨2, by decide⟩ v := by
      rintro ⟨v, hv⟩; fin_cases v
      · exact absurd (Or.inl rfl) hv
      · exact absurd (Or.inr rfl) hv
      · exact Reachable.refl _
      · exact h23.reachable
      · exact h24.reachable
    exact @Connected.mk _ _ (fun a b ↦ (hto2 a).symm.trans (hto2 b)) ⟨⟨2, by decide⟩⟩
  have hB_odd : Odd B.ncard := by rw [Set.ncard_singleton]; exact ⟨0, rfl⟩
  have hz_x : (2 : Fin 5) ∈ G.neighborSet 0 ∩ B := ⟨(hadj 0 2).mpr (by decide), rfl⟩
  have hz_y : (2 : Fin 5) ∈ G.neighborSet 1 ∩ ({(0 : Fin 5), 1}ᶜ : Set (Fin 5)) :=
    ⟨(hadj 1 2).mpr (by decide), by decide⟩
  exact exists_edgeWeighting_of_odd_blue hxy R B hRB_disj hRB_union hR_indep hRB_conn hB_odd
    hz_x hz_y Walk.nil Walk.IsPath.nil (fun i hi0 hiL ↦ by simp at hiL)

end Witnesses

end Papers.arxiv_2303_02611
