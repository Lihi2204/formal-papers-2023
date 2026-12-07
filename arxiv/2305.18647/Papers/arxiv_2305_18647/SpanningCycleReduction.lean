module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18647.SubdivisionReduction

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Reduction of Non-Forest Weighted Graphs to Unit-Weight Spanning Cycles

This module completes the Section 3.2 reduction lemma of Greg Bodwin (`arXiv:2305.18647`),
reducing any finite non-forest weighted graph `(H, w)` to `(H', w')` on `O(|V|)` vertices with a
unit-weight spanning cycle, nondecreasing weighted girth, and lightness `≥ (1 / 4) * ℓ`:
`exists_connected_nonForest_reduction`, `exists_unitWeightMST_of_not_isAcyclic`,
`exists_unitWeightSpanningCycle_of_unitWeightMST`,
`exists_unitWeightSpanningCycle_of_not_isAcyclic`, `exists_unitWeightSpanningCycle_reduction`,
and `exists_unitWeightSpanningCycle_from_complete_fin_four`, all proved under standard Lean
axioms.

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 3.2
(`\label{sec:utmst}`, lines 471–532, including Figure 1 at lines 509–514).
-/

public section

namespace Papers.arxiv_2305_18647

universe u
open SimpleGraph
open scoped BigOperators

/-! ### Part 1: Connected-component reduction and raising weights `< 1` to `1` -/

private lemma walk_weight_map {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W} (φ : G →g H)
    {wU : U → U → ℝ} {wW : W → W → ℝ} (hw : ∀ ⦃x y⦄, G.Adj x y → wW (φ x) (φ y) = wU x y) :
    ∀ {u v : U} (p : G.Walk u v), (p.map φ).weight wW = p.weight wU
  | _, _, .nil => rfl | _, _, .cons hadj p => by simp [hw hadj, walk_weight_map φ hw p]

private lemma walk_maxEdgeWeight_map {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (φ : G →g H) {wU : U → U → ℝ} {wW : W → W → ℝ}
    (hw : ∀ ⦃x y⦄, G.Adj x y → wW (φ x) (φ y) = wU x y) :
    ∀ {u v : U} (p : G.Walk u v), Walk.maxEdgeWeight wW (p.map φ) = Walk.maxEdgeWeight wU p
  | _, _, .nil => rfl | _, _, .cons hadj p => by simp [hw hadj, walk_maxEdgeWeight_map φ hw p]

private lemma weightedGirth_le_of_embedding {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (φ : G ↪g H) {wU : U → U → ℝ} {wW : W → W → ℝ}
    (hw : ∀ ⦃x y⦄, G.Adj x y → wW (φ x) (φ y) = wU x y) :
    H.weightedGirth wW ≤ G.weightedGirth wU := by
  rw [G.weightedGirth_def]; refine le_iInf fun u ↦ le_iInf fun c ↦ le_iInf fun hc ↦ ?_
  have hnorm : Walk.normalizedWeight wW (c.map φ.toHom) = Walk.normalizedWeight wU c := by
    rw [Walk.normalizedWeight_def, Walk.normalizedWeight_def, walk_weight_map φ.toHom hw,
      walk_maxEdgeWeight_map φ.toHom hw]
  exact hnorm ▸ (hc.map φ.injective).weightedGirth_le wW

private lemma mstWeight_eq_sumEdgeWeights_of_isTree {U : Type*} [Fintype U] {G : SimpleGraph U}
    (hG : G.IsTree) (w : U → U → ℝ) : G.mstWeight w = G.sumEdgeWeights w := by
  classical
  obtain ⟨T, hT, hsum⟩ := hG.connected.exists_isSpanningTree_sum_eq_mstWeight w
  have hcardG : G.edgeFinset.card + 1 = Fintype.card U := by
    have h := (isTree_iff_connected_and_card.mp hG).2; rw [← coe_edgeFinset] at h
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
  rw [← hsum, Finset.eq_of_subset_of_card_le (fun _ he ↦ mem_edgeFinset.mpr (hT.1 he))
    (by have := hT.card_eq; omega), G.sumEdgeWeights_eq_sum_edgeFinset]

private lemma one_lt_selfLightness_of_connected_of_not_isAcyclic {U : Type*} [Fintype U]
    {G : SimpleGraph U} (hconn : G.Connected) (hacyc : ¬ G.IsAcyclic) {w : U → U → ℝ}
    (hw : G.IsPosEdgeWeight w) : 1 < G.selfLightness w := by
  classical
  have h3 := card_ge_three_of_not_isAcyclic hacyc
  obtain ⟨T, hT, hsum⟩ := hconn.exists_isSpanningTree_sum_eq_mstWeight w
  have hsub : T ⊆ G.edgeFinset := fun _ he ↦ mem_edgeFinset.mpr (hT.1 he)
  have hne : T ≠ G.edgeFinset := fun heq ↦ by
    have htree := hT.2; rw [heq, coe_edgeFinset, fromEdgeSet_edgeSet] at htree
    exact hacyc htree.isAcyclic
  obtain ⟨e₀, he₀G, he₀T⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  rw [G.selfLightness_def, one_lt_div (hconn.mstWeight_pos hw (by omega)), ← hsum,
    G.sumEdgeWeights_eq_sum_edgeFinset]
  exact Finset.sum_lt_sum_of_subset hsub he₀G he₀T
    (hw.sym2EdgeWeight_pos (mem_edgeFinset.mp he₀G))
    fun _ he _ ↦ hw.sym2EdgeWeight_nonneg (mem_edgeFinset.mp he)

private lemma mstWeight_eq_card_sub_one_of_unit_spanningTree {U : Type*} [Fintype U]
    {G : SimpleGraph U} {w : U → U → ℝ} (hw : G.IsPosEdgeWeight w) {T : Finset (Sym2 U)}
    (hT : G.IsSpanningTree (T : Set (Sym2 U))) (hunit : ∀ e ∈ T, sym2EdgeWeight w e = 1)
    (hge1 : ∀ ⦃x y : U⦄, G.Adj x y → 1 ≤ w x y) :
    G.mstWeight w = ((Fintype.card U - 1 : ℕ) : ℝ) := by
  classical
  refine le_antisymm ((hT.connected_graph.mstWeight_le_of_isSpanningTree w hT).trans_eq ?_) ?_
  · rw [Finset.sum_congr rfl fun e he ↦ hunit e he]; simp [hT.card_eq]
  · obtain ⟨T', hT', hsum'⟩ := hT.connected_graph.exists_isSpanningTree_sum_eq_mstWeight w
    rw [← hsum']; simpa [hT'.card_eq] using
      Finset.sum_le_sum (f := fun _ ↦ (1 : ℝ)) fun g (hg : g ∈ T') ↦ by
        induction g using Sym2.ind with
        | _ x y => rw [hw.sym2EdgeWeight_mk]; exact hge1 (hT'.1 hg)

/-- **Connected-component reduction**: any finite non-forest weighted graph `(H, w)` contains a
connected non-forest induced component `(H₀, w₀)` on `[Fintype V₀]` with `3 ≤ |V₀| ≤ |V|`,
`H.weightedGirth w ≤ H₀.weightedGirth w₀`, and `H.selfLightness w ≤ H₀.selfLightness w₀`. -/
theorem exists_connected_nonForest_reduction {V : Type u} [Fintype V] {H : SimpleGraph V}
    (hH : ¬ H.IsAcyclic) {w : V → V → ℝ} (hw : H.IsPosEdgeWeight w) :
    ∃ (V₀ : Type u) (_ : Fintype V₀) (H₀ : SimpleGraph V₀) (w₀ : V₀ → V₀ → ℝ),
      3 ≤ Fintype.card V₀ ∧ Fintype.card V₀ ≤ Fintype.card V ∧
      H₀.Connected ∧ ¬ H₀.IsAcyclic ∧ H₀.IsPosEdgeWeight w₀ ∧
      H.weightedGirth w ≤ H₀.weightedGirth w₀ ∧ H.selfLightness w ≤ H₀.selfLightness w₀ := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let wK (K : H.ConnectedComponent) (x y : ↥K) : ℝ := w x.1 y.1
  have hwK (K : H.ConnectedComponent) : K.toSimpleGraph.IsPosEdgeWeight (wK K) :=
    ⟨fun _ _ hadj ↦ hw.pos hadj, fun x y ↦ hw.symm x.1 y.1⟩
  suffices ∃ K : H.ConnectedComponent,
      ¬ K.toSimpleGraph.IsAcyclic ∧ H.selfLightness w ≤ K.toSimpleGraph.selfLightness (wK K) by
    obtain ⟨K, hK_acyc, hK_light⟩ := this
    exact ⟨↥K, inferInstance, K.toSimpleGraph, wK K, card_ge_three_of_not_isAcyclic hK_acyc,
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective, K.connected_toSimpleGraph,
      hK_acyc, hwK K, weightedGirth_le_of_embedding (Embedding.induce K.supp) (fun _ _ _ ↦ rfl),
      hK_light⟩
  have ⟨K₁, hK₁⟩ : ∃ K : H.ConnectedComponent, ¬ K.toSimpleGraph.IsAcyclic := by
    have ⟨u, c, hc⟩ : ∃ (u : V) (c : H.Walk u u), c.IsCycle := by
      by_contra! hall; exact hH fun {u} c hc ↦ hall u c hc
    let K := H.connectedComponentMk u
    have hsupp (z) (hz : z ∈ c.support) : z ∈ K.supp := (ConnectedComponent.mem_supp_iff K z).mpr
      (ConnectedComponent.sound (c.takeUntil z hz).reachable).symm
    exact ⟨K, fun ha ↦ ha (c.induce K.supp hsupp)
      (Walk.IsCycle.of_map (f := (Embedding.induce K.supp).toHom) (by rwa [c.map_induce hsupp]))⟩
  by_cases hL1 : H.selfLightness w ≤ 1
  · exact ⟨K₁, hK₁, hL1.trans (one_lt_selfLightness_of_connected_of_not_isAcyclic
      K₁.connected_toSimpleGraph hK₁ (hwK K₁)).le⟩
  · push Not at hL1
    let emb (K : H.ConnectedComponent) : Sym2 ↥K ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hmem_comp {e : Sym2 V} (he : e ∈ H.edgeSet) : ∃ (K : H.ConnectedComponent)
        (e' : Sym2 ↥K), e' ∈ K.toSimpleGraph.edgeSet ∧ emb K e' = e := by
      induction e using Sym2.ind with | _ x y =>
      let K := H.connectedComponentMk x
      exact ⟨K, s(⟨x, (ConnectedComponent.mem_supp_iff K x).mpr rfl⟩, ⟨y,
        (ConnectedComponent.mem_supp_iff K y).mpr (ConnectedComponent.sound he.symm.reachable)⟩),
        he, rfl⟩
    have hcomp_eq {K K' : H.ConnectedComponent} {a : Sym2 ↥K} {b : Sym2 ↥K'}
        (heq : emb K a = emb K' b) : K = K' := by
      induction a using Sym2.ind with | _ x y => induction b using Sym2.ind with | _ x' y' =>
      have hxK := (ConnectedComponent.mem_supp_iff K x.1).mp x.2
      rcases Sym2.eq_iff.mp (heq : s(x.1, y.1) = s(x'.1, y'.1)) with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact hxK.symm.trans (hx ▸ (ConnectedComponent.mem_supp_iff K' x'.1).mp x'.2)
      · exact hxK.symm.trans (hx ▸ (ConnectedComponent.mem_supp_iff K' y'.1).mp y'.2)
    have hdisj_of (g : ∀ K : H.ConnectedComponent, Finset (Sym2 ↥K)) :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset H.ConnectedComponent))
          (fun K ↦ (g K).map (emb K)) := fun K _ K' _ hne ↦ Finset.disjoint_left.mpr
      fun e he he' ↦ hne (by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp he; obtain ⟨b, -, heq⟩ := Finset.mem_map.mp he'
        exact hcomp_eq heq.symm)
    have hsum_emb (K : H.ConnectedComponent) (S : Finset (Sym2 ↥K)) :
        ∑ e ∈ S.map (emb K), sym2EdgeWeight w e = ∑ e ∈ S, sym2EdgeWeight (wK K) e := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y => simp [emb, hw.sym2EdgeWeight_mk, (hwK K).sym2EdgeWeight_mk, wK]
    have htot_eq : H.sumEdgeWeights w =
        ∑ K : H.ConnectedComponent, K.toSimpleGraph.sumEdgeWeights (wK K) := by
      simp only [sumEdgeWeights_eq_sum_edgeFinset]
      have hpart : H.edgeFinset = Finset.univ.biUnion
          (fun K : H.ConnectedComponent ↦ K.toSimpleGraph.edgeFinset.map (emb K)) := by
        ext e; simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_map]
        exact ⟨fun he ↦ hmem_comp he, fun ⟨K, e', he', heq⟩ ↦ heq ▸ by
          induction e' using Sym2.ind with | _ x y => exact he'⟩
      rw [hpart, Finset.sum_biUnion (hdisj_of fun K ↦ K.toSimpleGraph.edgeFinset)]
      exact Finset.sum_congr rfl fun K _ ↦ hsum_emb K _
    have hmst_ge :
        ∑ K : H.ConnectedComponent, K.toSimpleGraph.mstWeight (wK K) ≤ H.mstWeight w := by
      obtain ⟨F, hF, hF_sum⟩ := H.exists_isSpanningForest_sum_eq_mstWeight w
      let FK (K : H.ConnectedComponent) : Finset (Sym2 ↥K) :=
        K.toSimpleGraph.edgeFinset.filter fun e ↦ emb K e ∈ F
      have hFK_st (K : H.ConnectedComponent) :
          K.toSimpleGraph.IsSpanningTree (FK K : Set (Sym2 ↥K)) := by
        refine ⟨fun e he ↦ mem_edgeFinset.mp (Finset.mem_filter.mp he).1, ⟨?_, ?_⟩⟩
        · obtain ⟨v, hv⟩ := K.nonempty_supp
          refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨v, hv⟩⟩⟩
          obtain ⟨p⟩ := hF.2.2 ▸ ConnectedComponent.exact
            (((ConnectedComponent.mem_supp_iff K x.1).mp x.2).trans
              ((ConnectedComponent.mem_supp_iff K y.1).mp y.2).symm)
          have hleH : fromEdgeSet (F : Set (Sym2 V)) ≤ H :=
            H.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hF.1)
          have hsupp (z) (hz : z ∈ p.support) : z ∈ K.supp :=
            (ConnectedComponent.mem_supp_iff K z).mpr
              (((ConnectedComponent.mem_supp_iff K x.1).mp x.2).symm.trans
                (ConnectedComponent.sound ((p.takeUntil z hz).mapLe hleH).reachable)).symm
          have hwalk {a b : V} (q : (fromEdgeSet (F : Set (Sym2 V))).Walk a b)
              (hs : ∀ z ∈ q.support, z ∈ K.supp) :
              (fromEdgeSet (FK K : Set (Sym2 ↥K))).Reachable
                ⟨a, hs a q.start_mem_support⟩ ⟨b, hs b q.end_mem_support⟩ := by
            induction q with
            | nil => exact .rfl
            | @cons a z b haz q' ih =>
              have haK := hs a (Walk.start_mem_support _)
              have hzK := hs z (List.mem_cons_of_mem _ q'.start_mem_support)
              have haz' := haz; rw [fromEdgeSet_adj] at haz'
              have hadjK : (fromEdgeSet (FK K : Set (Sym2 ↥K))).Adj ⟨a, haK⟩ ⟨z, hzK⟩ := by
                rw [fromEdgeSet_adj]; exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨mem_edgeFinset.mpr (hleH haz), Finset.mem_coe.mp haz'.1⟩),
                  fun h ↦ haz.ne (congrArg Subtype.val h)⟩
              exact hadjK.reachable.trans (ih fun w hw ↦ hs w (List.mem_cons_of_mem _ hw))
          exact hwalk p hsupp
        · intro x c hc
          let homF : fromEdgeSet (FK K : Set (Sym2 ↥K)) →g fromEdgeSet (F : Set (Sym2 V)) :=
            ⟨Subtype.val, fun {a b} hab ↦ by
              rw [fromEdgeSet_adj] at hab ⊢
              exact ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hab.1)).2,
                Subtype.coe_ne_coe.mpr hab.2⟩⟩
          exact hF.2.1 (c.map homF) (hc.map Subtype.val_injective)
      have hF_part : F = Finset.univ.biUnion fun K ↦ (FK K).map (emb K) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, FK,
          Finset.mem_filter, mem_edgeFinset]
        exact ⟨fun heF ↦ let ⟨K, e', he', heq⟩ := hmem_comp (hF.1 heF)
          ⟨K, e', ⟨he', heq.symm ▸ heF⟩, heq⟩, fun ⟨K, a, ⟨_, haF⟩, heq⟩ ↦ heq ▸ haF⟩
      calc ∑ K : H.ConnectedComponent, K.toSimpleGraph.mstWeight (wK K)
          ≤ ∑ K : H.ConnectedComponent, ∑ e ∈ FK K, sym2EdgeWeight (wK K) e := Finset.sum_le_sum
            fun K _ ↦ K.connected_toSimpleGraph.mstWeight_le_of_isSpanningTree (wK K) (hFK_st K)
        _ = H.mstWeight w := by
            rw [← hF_sum, hF_part, Finset.sum_biUnion (hdisj_of FK)]
            exact (Finset.sum_congr rfl fun K _ ↦ hsum_emb K (FK K)).symm
    let L := H.selfLightness w
    have hmstH_pos : 0 < H.mstWeight w :=
      (mstWeight_pos_iff_ne_bot hw).mpr fun hbot ↦ hH (hbot ▸ isAcyclic_bot)
    have hsum_ineq : ∑ K : H.ConnectedComponent, L * K.toSimpleGraph.mstWeight (wK K) ≤
        ∑ K : H.ConnectedComponent, K.toSimpleGraph.sumEdgeWeights (wK K) := by
      rw [← Finset.mul_sum, ← htot_eq, show H.sumEdgeWeights w = L * H.mstWeight w from by
        dsimp [L]; rw [SimpleGraph.selfLightness_def, div_mul_cancel₀ _ hmstH_pos.ne']]
      exact mul_le_mul_of_nonneg_left hmst_ge (zero_lt_one.trans hL1).le
    have ⟨K₀, hK₀_pos, hK₀_le⟩ : ∃ K : H.ConnectedComponent,
        0 < K.toSimpleGraph.mstWeight (wK K) ∧
          L * K.toSimpleGraph.mstWeight (wK K) ≤ K.toSimpleGraph.sumEdgeWeights (wK K) := by
      by_contra! hall
      have hK₁_pos : 0 < K₁.toSimpleGraph.mstWeight (wK K₁) :=
        K₁.connected_toSimpleGraph.mstWeight_pos (hwK K₁)
          (by have := card_ge_three_of_not_isAcyclic hK₁; omega)
      refine hsum_ineq.not_gt (Finset.sum_lt_sum (fun K _ ↦ ?_) ⟨K₁, Finset.mem_univ _,
        hall K₁ hK₁_pos⟩)
      rcases eq_or_lt_of_le (mstWeight_nonneg (hwK K)) with hm0 | hmp
      · have hbotK : K.toSimpleGraph = ⊥ := by
          by_contra hnb; exact ((mstWeight_pos_iff_ne_bot (hwK K)).mpr hnb).ne hm0
        simp [hbotK]
      · exact (hall K hmp).le
    have hK₀_light : L ≤ K₀.toSimpleGraph.selfLightness (wK K₀) :=
      (le_div_iff₀ hK₀_pos).mpr hK₀_le
    refine ⟨K₀, fun ha ↦ ?_, hK₀_light⟩
    have heq := mstWeight_eq_sumEdgeWeights_of_isTree ⟨K₀.connected_toSimpleGraph, ha⟩ (wK K₀)
    have h1 : K₀.toSimpleGraph.selfLightness (wK K₀) = 1 := by
      rw [SimpleGraph.selfLightness_def, ← heq, div_self hK₀_pos.ne']
    linarith [hL1, hK₀_light]

/-- **Reduction from any non-forest weighted graph to a unit-weight MST**: given any finite
non-forest weighted graph `(H, w)`, produces a connected non-forest graph `(H₁, w₂)` on
`[Fintype V₁]` (`3 ≤ |V₁| ≤ 2 * |V| - 2`) with a unit-weight spanning tree `T₁`, all edge weights
`≥ 1`, `H.weightedGirth w ≤ H₁.weightedGirth w₂`, and
`(1 / 2) * H.selfLightness w ≤ H₁.selfLightness w₂`. -/
theorem exists_unitWeightMST_of_not_isAcyclic {V : Type u} [Fintype V] {H : SimpleGraph V}
    (hH : ¬ H.IsAcyclic) {w : V → V → ℝ} (hw : H.IsPosEdgeWeight w) :
    ∃ (V₁ : Type u) (_ : Fintype V₁) (H₁ : SimpleGraph V₁) (w₂ : V₁ → V₁ → ℝ)
      (T₁ : Finset (Sym2 V₁)),
      3 ≤ Fintype.card V₁ ∧ Fintype.card V₁ ≤ 2 * Fintype.card V - 2 ∧
      ¬ H₁.IsAcyclic ∧ H₁.IsPosEdgeWeight w₂ ∧ H₁.IsSpanningTree (T₁ : Set (Sym2 V₁)) ∧
      (∀ e ∈ T₁, sym2EdgeWeight w₂ e = 1) ∧ (∀ ⦃x y : V₁⦄, H₁.Adj x y → 1 ≤ w₂ x y) ∧
      H.weightedGirth w ≤ H₁.weightedGirth w₂ ∧
      (1 / 2 : ℝ) * H.selfLightness w ≤ H₁.selfLightness w₂ := by
  classical
  obtain ⟨V₀, _, H₀, w₀, h3₀, hle₀, hconn₀, hacyc₀, hw₀, hg₀, hl₀⟩ :=
    exists_connected_nonForest_reduction hH hw
  obtain ⟨V₁, _, H₁, w_sub, T₁, h3₁, hle₁, hacyc₁, hw_sub, hT₁, hw_sub_T₁, hg_sub, htot_sub⟩ :=
    exists_subdividedMST_reduction hconn₀ hacyc₀ hw₀
  let w₂ (x y : V₁) : ℝ := max 1 (w_sub x y)
  have hw₂ : H₁.IsPosEdgeWeight w₂ := ⟨fun _ _ _ ↦ zero_lt_one.trans_le (le_max_left _ _),
    fun x y ↦ by dsimp [w₂]; rw [hw_sub.symm x y]⟩
  have hw₂_ge1 : ∀ ⦃x y : V₁⦄, H₁.Adj x y → 1 ≤ w₂ x y := fun _ _ _ ↦ le_max_left 1 _
  have hw₂_T₁ (g) (hg : g ∈ T₁) : sym2EdgeWeight w₂ g = 1 := by
    induction g using Sym2.ind with | _ x y =>
    rw [hw₂.sym2EdgeWeight_mk]; exact max_eq_left (hw_sub.sym2EdgeWeight_mk x y ▸ hw_sub_T₁ _ hg)
  have hmst_w₂ := mstWeight_eq_card_sub_one_of_unit_spanningTree hw₂ hT₁ hw₂_T₁ hw₂_ge1
  have hgirth_w₂ : H₁.weightedGirth w_sub ≤ H₁.weightedGirth w₂ := by
    rw [H₁.weightedGirth_def]; refine le_iInf fun u ↦ le_iInf fun C ↦ le_iInf fun hC ↦ ?_
    have hwt_le {a b : V₁} (p : H₁.Walk a b) : p.weight w_sub ≤ p.weight w₂ := by
      induction p with
      | nil => simp
      | @cons a z _ _ _ ih =>
        simp only [Walk.weight_cons]; linarith [le_max_right (1 : ℝ) (w_sub a z)]
    have hmax_w₂ {a b : V₁} (p : H₁.Walk a b) (hnp : ¬ p.Nil) :
        Walk.maxEdgeWeight w₂ p = max 1 (Walk.maxEdgeWeight w_sub p) := by
      induction p with
      | nil => exact absurd .nil hnp
      | @cons a z _ haz q ih =>
        cases q with
        | nil => simp [w₂, max_eq_left (hw_sub.nonneg haz)]
        | cons hzw r =>
          change max (w₂ a z) (Walk.maxEdgeWeight w₂ (Walk.cons hzw r)) =
            max 1 (max (w_sub a z) (Walk.maxEdgeWeight w_sub (Walk.cons hzw r)))
          rw [ih (by simp)]; dsimp [w₂]; ac_rfl
    have hnorm : Walk.normalizedWeight w_sub C ≤ Walk.normalizedWeight w₂ C := by
      by_cases hge1 : 1 ≤ Walk.maxEdgeWeight w_sub C
      · rw [Walk.normalizedWeight_def, Walk.normalizedWeight_def, hmax_w₂ C hC.not_nil,
          max_eq_right hge1]
        exact div_le_div_of_nonneg_right (hwt_le C) (zero_lt_one.trans_le hge1).le
      · push Not at hge1
        have hwt_eq : C.weight w₂ = C.length := by
          rw [← Walk.sum_map_edges_sym2EdgeWeight hw₂.symm C]
          have h1 (g) (hg : g ∈ C.edges) : sym2EdgeWeight w₂ g = 1 := by
            have hlt1 := (Walk.le_maxEdgeWeight_of_mem_edges hw_sub.symm hg).trans_lt hge1
            induction g using Sym2.ind with | _ x y =>
            rw [hw_sub.sym2EdgeWeight_mk] at hlt1; rw [hw₂.sym2EdgeWeight_mk]
            exact max_eq_left hlt1.le
          have hrep : C.edges.map (sym2EdgeWeight w₂) = List.replicate C.edges.length (1 : ℝ) :=
            List.eq_replicate_iff.mpr ⟨by simp, fun r hr ↦ by
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr; exact h1 g hg⟩
          rw [hrep, List.sum_replicate, C.length_edges, nsmul_eq_mul, mul_one]
        rw [Walk.normalizedWeight_def w₂ C, hwt_eq, hmax_w₂ C hC.not_nil, max_eq_left hge1.le,
          div_one]; exact Walk.normalizedWeight_le_length hw_sub hC.not_nil
    exact (hC.weightedGirth_le w_sub).trans (EReal.coe_le_coe_iff.mpr hnorm)
  have hlight : (1 / 2 : ℝ) * H.selfLightness w ≤ H₁.selfLightness w₂ := by
    have htot_le : H₁.sumEdgeWeights w_sub ≤ H₁.sumEdgeWeights w₂ := by
      rw [H₁.sumEdgeWeights_eq_sum_edgeFinset, H₁.sumEdgeWeights_eq_sum_edgeFinset]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      induction g using Sym2.ind with
      | _ x y => rw [hw_sub.sym2EdgeWeight_mk, hw₂.sym2EdgeWeight_mk]; exact le_max_right 1 _
    have hmst_pos₂ : 0 < H₁.mstWeight w₂ := by
      rw [hmst_w₂]; exact_mod_cast (show 0 < Fintype.card V₁ - 1 by omega)
    have hmst_le2 : H₁.mstWeight w₂ ≤ 2 * ((Fintype.card V₀ - 1 : ℕ) : ℝ) := by
      rw [hmst_w₂]; exact_mod_cast (show Fintype.card V₁ - 1 ≤ 2 * (Fintype.card V₀ - 1) by omega)
    have hL_nn : 0 ≤ H.selfLightness w :=
      div_nonneg (sumEdgeWeights_nonneg hw) (mstWeight_nonneg hw)
    rw [H₁.selfLightness_def, le_div_iff₀ hmst_pos₂]
    calc (1 / 2 : ℝ) * H.selfLightness w * H₁.mstWeight w₂
        ≤ (1 / 2 : ℝ) * H.selfLightness w * (2 * ((Fintype.card V₀ - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmst_le2 (by positivity)
      _ = ((Fintype.card V₀ - 1 : ℕ) : ℝ) * H.selfLightness w := by ring
      _ ≤ ((Fintype.card V₀ - 1 : ℕ) : ℝ) * H₀.selfLightness w₀ :=
          mul_le_mul_of_nonneg_left hl₀ (Nat.cast_nonneg _)
      _ ≤ H₁.sumEdgeWeights w₂ := htot_sub.trans_le htot_le
  exact ⟨V₁, inferInstance, H₁, w₂, T₁, h3₁, by omega, hacyc₁, hw₂, hT₁, hw₂_T₁, hw₂_ge1,
    hg₀.trans (hg_sub.trans hgirth_w₂), hlight⟩

/-! ### Part 2: Doubled-tree closed-walk tour of length `2 * |U| - 2` -/

private lemma exists_adj_mem_edges_of_ne {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (p : G.Walk a b), a ≠ b → ∃ c, G.Adj a c ∧ s(a, c) ∈ p.edges
  | _, _, .nil, hne => (hne rfl).elim | _, _, .cons h _, _ => ⟨_, h, List.mem_cons_self⟩

private lemma exists_closed_walk_tour_of_isTree {U : Type u} [Fintype U] {K : SimpleGraph U}
    (hK : K.IsTree) (hcard : 2 ≤ Fintype.card U) :
    ∃ (r : U) (W : K.Walk r r), W.length = 2 * Fintype.card U - 2 ∧ ∀ u : U, u ∈ W.support := by
  suffices ∀ (m : ℕ) {W_ty : Type u} [Fintype W_ty] {G : SimpleGraph W_ty},
      G.IsTree → Fintype.card W_ty = m + 2 →
        ∃ (r : W_ty) (W : G.Walk r r), W.length = 2 * (m + 2) - 2 ∧ ∀ u, u ∈ W.support by
    obtain ⟨r, W, hlen, hsupp⟩ := this (Fintype.card U - 2) (W_ty := U) hK (by omega)
    exact ⟨r, W, by omega, hsupp⟩
  intro m; induction m with
  | zero =>
    intro W_ty _ G hG hm; classical
    obtain ⟨u, v, hne⟩ := Fintype.exists_pair_of_one_lt_card (α := W_ty) (by omega)
    have huniv : ({u, v} : Finset W_ty) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_pair hne, hm])
    obtain ⟨p, hp, -⟩ := hG.existsUnique_path u v
    have hp_len := p.length_support; have hp_le := hp.support_nodup.length_le_card
    have hadj : G.Adj u v := by
      cases p with
      | nil => exact (hne rfl).elim
      | cons h₁ q => cases q with | nil => exact h₁ | cons _ _ => simp at hp_len hp_le; omega
    refine ⟨u, Walk.cons hadj (Walk.cons hadj.symm .nil), rfl, fun x ↦ ?_⟩
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ x) with rfl | hxv
    · simp
    · rw [Finset.mem_singleton.mp hxv]; simp
  | succ m ih =>
    intro W_ty _ G hG hm; classical
    have _ : Nonempty W_ty := hG.connected.nonempty
    have _ : Nontrivial W_ty := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ, hdeg⟩ := hG.isAcyclic.exists_degree_le_one
    obtain ⟨x, hx⟩ := exists_ne ℓ; obtain ⟨q₀⟩ := hG.connected ℓ x
    obtain ⟨p, hadj_ℓp, -⟩ := exists_adj_mem_edges_of_ne q₀ hx.symm
    have huniq_nb {y : W_ty} (hy : G.Adj ℓ y) : y = p := by
      rw [← G.card_neighborFinset_eq_degree] at hdeg
      exact Finset.card_le_one.mp hdeg _ ((G.mem_neighborFinset ℓ _).mpr hy) _
        ((G.mem_neighborFinset ℓ _).mpr hadj_ℓp)
    let S : Set W_ty := {u : W_ty | u ≠ ℓ}
    have hcard_S : Fintype.card S = m + 2 := by
      rw [Fintype.card_subtype, show Finset.univ.filter (· ∈ S) = Finset.univ.erase ℓ by
        ext z; simp [S, and_comm], Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ]
      omega
    have hG'_tree : (G.induce S).IsTree := by
      refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨p, hadj_ℓp.ne.symm⟩⟩⟩, fun u c hc ↦
        hG.isAcyclic (c.map (Embedding.induce S).toHom) (hc.map Subtype.val_injective)⟩
      obtain ⟨q⟩ := hG.connected a.1 b.1; let P := q.bypass
      have hnd : P.edges.Nodup := q.bypass_isPath.isTrail.edges_nodup
      refine ⟨P.induce S fun z hz heq ↦ ?_⟩; subst heq
      obtain ⟨z₁, h₁, hm₁_rev⟩ := exists_adj_mem_edges_of_ne (P.takeUntil z hz).reverse a.2.symm
      obtain ⟨z₂, h₂, hm₂⟩ := exists_adj_mem_edges_of_ne (P.dropUntil z hz) b.2.symm
      rw [huniq_nb h₁, Walk.edges_reverse, List.mem_reverse] at hm₁_rev; rw [huniq_nb h₂] at hm₂
      rw [← P.take_spec hz, Walk.edges_append, List.nodup_append] at hnd
      exact hnd.2.2 _ hm₁_rev _ hm₂ rfl
    obtain ⟨r', W', hW'_len, hW'_supp⟩ := ih hG'_tree hcard_S
    let W₀ := W'.map (Embedding.induce S).toHom
    have hW₀_supp (u : W_ty) (hu : u ≠ ℓ) : u ∈ W₀.support := (Walk.support_map _ W') ▸
      List.mem_map_of_mem (f := (Embedding.induce S).toHom) (hW'_supp ⟨u, hu⟩)
    have hp_mem : p ∈ W₀.support := hW₀_supp p hadj_ℓp.ne.symm
    let detour : G.Walk p p := Walk.cons hadj_ℓp.symm (Walk.cons hadj_ℓp .nil)
    refine ⟨(Embedding.induce S).toHom r',
      (W₀.takeUntil p hp_mem).append (detour.append (W₀.dropUntil p hp_mem)), ?_, fun u ↦ ?_⟩
    · have hsp := congrArg Walk.length (W₀.take_spec hp_mem); rw [Walk.length_append] at hsp
      have hW₀_len : W₀.length = 2 * (m + 2) - 2 := (Walk.length_map _ W').trans hW'_len
      have hdet : detour.length = 2 := rfl
      rw [Walk.length_append, Walk.length_append, hdet]; omega
    · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      by_cases hu : u = ℓ
      · subst hu; exact Or.inr (Or.inl (by simp [detour]))
      · have hm₀ := hW₀_supp u hu; rw [← W₀.take_spec hp_mem, Walk.mem_support_append_iff] at hm₀
        exact hm₀.elim Or.inl (fun h ↦ Or.inr (Or.inr h))

/-! ### Part 3: Unfolding a unit-weight MST tour into a unit-weight spanning cycle -/

private lemma exists_le_length_getVert_eq {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (p : G.Walk a b) {u : U}, u ∈ p.support → ∃ m ≤ p.length, p.getVert m = u
  | _, _, .nil, _, hu => ⟨0, le_rfl, (List.mem_singleton.mp (by simpa using hu)).symm⟩
  | _, _, .cons _ q, _, hu => (List.mem_cons.mp (Walk.support_cons _ _ ▸ hu)).elim
    (fun h ↦ ⟨0, Nat.zero_le _, h.symm⟩) fun hu' ↦
      let ⟨m, hm, hr⟩ := exists_le_length_getVert_eq q hu'; ⟨m + 1, Nat.succ_le_succ hm, hr⟩

private lemma isChain_darts_of_nodup_edges {U : Type*} {G : SimpleGraph U} :
    ∀ {x y : U} (p : G.Walk x y), p.edges.Nodup → p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm)
  | _, _, .nil, _ | _, _, .cons _ .nil, _ => by simp
  | _, _, @Walk.cons _ _ a b _ h₁ (@Walk.cons _ _ _ c _ h₂ r), hnd => by
    rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
    rw [Walk.darts_cons, Walk.darts_cons, List.isChain_cons_cons]
    refine ⟨fun heq ↦ hnd.1 ?_, isChain_darts_of_nodup_edges (.cons h₂ r) hnd.2⟩
    exact (show s(b, c) = s(a, b) by
      simpa [Dart.edge, Sym2.eq_swap] using congrArg Dart.edge heq) ▸ List.mem_cons_self

private lemma count_map_eq_one_of_nodup {α β : Type*} [DecidableEq β] (f : α → β) {l : List α}
    (hnd : l.Nodup) {a₀ : α} (ha₀ : a₀ ∈ l) {b₀ : β}
    (hiff : ∀ a ∈ l, f a = b₀ ↔ a = a₀) : (l.map f).count b₀ = 1 := by
  induction l with
  | nil => simp at ha₀
  | cons a t ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons]
    rcases List.mem_cons.mp ha₀ with heq | ha₀'
    · subst heq
      have h0 : (t.map f).count b₀ = 0 := List.count_eq_zero.mpr fun hm ↦ by
        obtain ⟨a', ha', heq'⟩ := List.mem_map.mp hm
        exact hnd.1 (((hiff a' (List.mem_cons_of_mem _ ha')).mp heq') ▸ ha')
      rw [show f a₀ = b₀ from (hiff a₀ List.mem_cons_self).mpr rfl, List.count_cons_self, h0]
    · rw [List.count_cons_of_ne fun heq ↦ hnd.1 (((hiff a List.mem_cons_self).mp heq) ▸ ha₀')]
      exact ih hnd.2 ha₀' fun a' ha' ↦ hiff a' (List.mem_cons_of_mem _ ha')

/-- **Tour-to-spanning-cycle reduction**: given a connected non-forest graph `(H₁, w₂)` on
`[Fintype V₁]` with a unit-weight spanning tree `T₁` and all edge weights `≥ 1`, constructs a
graph `(H', w')` on `Fin (2 * |V₁| - 2)` admitting a unit-weight spanning cycle `c'` with
`H₁.weightedGirth w₂ ≤ H'.weightedGirth w'` and
`(1 / 2) * H₁.selfLightness w₂ ≤ H'.selfLightness w'`. -/
theorem exists_unitWeightSpanningCycle_of_unitWeightMST {V₁ : Type u} [Fintype V₁]
    {H₁ : SimpleGraph V₁} (hacyc₁ : ¬ H₁.IsAcyclic) {w₂ : V₁ → V₁ → ℝ}
    (hw₂ : H₁.IsPosEdgeWeight w₂) {T₁ : Finset (Sym2 V₁)}
    (hT₁ : H₁.IsSpanningTree (T₁ : Set (Sym2 V₁))) (hunit : ∀ e ∈ T₁, sym2EdgeWeight w₂ e = 1)
    (hge1 : ∀ ⦃x y : V₁⦄, H₁.Adj x y → 1 ≤ w₂ x y) :
    ∃ (N : ℕ) (H' : SimpleGraph (Fin N)) (w' : Fin N → Fin N → ℝ) (u₀ : Fin N)
      (c' : H'.Walk u₀ u₀), N = 2 * Fintype.card V₁ - 2 ∧ IsUnitWeightSpanningCycle w' c' ∧
      H₁.weightedGirth w₂ ≤ H'.weightedGirth w' ∧
      (1 / 2 : ℝ) * H₁.selfLightness w₂ ≤ H'.selfLightness w' := by
  classical
  let n₁ := Fintype.card V₁; have hn₁ : 3 ≤ n₁ := card_ge_three_of_not_isAcyclic hacyc₁
  let k := 2 * n₁ - 5; let N := k + 3; have hN_eq : N = 2 * n₁ - 2 := by omega
  let KT₁ := fromEdgeSet (T₁ : Set (Sym2 V₁))
  have hKT₁_le : KT₁ ≤ H₁ := H₁.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hT₁.1)
  have hmem_T₁_of_KT₁ {a b : V₁} (h : KT₁.Adj a b) : s(a, b) ∈ T₁ := by
    rw [fromEdgeSet_adj] at h; exact Finset.mem_coe.mp h.1
  obtain ⟨r, W, hW_len, hW_supp⟩ := exists_closed_walk_tour_of_isTree hT₁.2 (by omega)
  have hW_N : W.length = N := by omega
  let π (i : Fin N) : V₁ := W.getVert i.val
  have hπ_succ (i : Fin N) : KT₁.Adj (π i) (π (i + 1)) := by
    have hadj := W.adj_getVert_succ (i := i.val) (by omega)
    by_cases hlt : i.val + 1 < N
    · have hval : (i + 1 : Fin N).val = i.val + 1 := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hlt]
      dsimp [π]; rwa [hval]
    · have heq : i.val + 1 = N := by omega
      have hval : (i + 1 : Fin N).val = 0 := by rw [Fin.val_add]; simp [heq]
      have hr : W.getVert (i.val + 1) = r := by rw [heq, ← hW_N, W.getVert_length]
      dsimp [π]; rw [hval, W.getVert_zero]; rwa [hr] at hadj
  have hπ_cyc {i j : Fin N} (hadj : (cycleGraph N).Adj i j) : KT₁.Adj (π i) (π j) :=
    (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).elim
      (fun h ↦ h ▸ hπ_succ _) (fun h ↦ h ▸ (hπ_succ _).symm)
  have hsurj (u : V₁) : ∃ i : Fin N, π i = u := by
    obtain ⟨m, hm, hget⟩ := exists_le_length_getVert_eq W (hW_supp u)
    by_cases hlt : m < N
    · exact ⟨⟨m, hlt⟩, hget⟩
    · have hmN : m = W.length := by omega
      exact ⟨0, by dsimp [π]; rw [W.getVert_zero, ← W.getVert_length, ← hmN, hget]⟩
  let rep (u : V₁) : Fin N := (hsurj u).choose
  have hrep (u : V₁) : π (rep u) = u := (hsurj u).choose_spec
  have hrep_inj : Function.Injective rep := fun u v h ↦ by rw [← hrep u, ← hrep v, h]
  let chordSet₁ : Finset (Sym2 V₁) := H₁.edgeFinset \ T₁
  let repSym2 : Sym2 V₁ ↪ Sym2 (Fin N) := ⟨Sym2.map rep, Sym2.map.injective hrep_inj⟩
  let chordSet' : Finset (Sym2 (Fin N)) := chordSet₁.map repSym2
  have hmap_repSym2 (f : Sym2 V₁) : (repSym2 f).map π = f := by
    induction f using Sym2.ind with | _ u v => simp [repSym2, hrep]
  have hno_diag_ch (g) (hg : g ∈ chordSet') : ¬ g.IsDiag := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg; induction f using Sym2.ind with | _ u v =>
    change ¬ s(rep u, rep v).IsDiag
    simp [hrep_inj.ne (mem_edgeFinset.mp (Finset.mem_sdiff.mp hf).1).ne]
  have hdisj_cyc_ch : Disjoint (cycleGraph N).edgeFinset chordSet' :=
    Finset.disjoint_left.mpr fun g hgCyc hgCh ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hgCh; induction f using Sym2.ind with | _ u v =>
      exact (Finset.mem_sdiff.mp hf).2
        (hmem_T₁_of_KT₁ (by simpa [hrep] using hπ_cyc (mem_edgeFinset.mp hgCyc)))
  let H' : SimpleGraph (Fin N) := cycleGraph N ⊔ fromEdgeSet (chordSet' : Set (Sym2 (Fin N)))
  have hedge_H' : H'.edgeFinset = (cycleGraph N).edgeFinset ∪ chordSet' := by
    ext g; simp only [H', mem_edgeFinset, edgeSet_sup, Set.mem_union, Finset.mem_union,
      edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h ↦ h.imp id And.left, fun h ↦ h.imp id fun hc ↦ ⟨hc, hno_diag_ch g hc⟩⟩
  let hom_π : H' →g H₁ := ⟨π, fun {i j} hadj ↦ by
    rcases Finset.mem_union.mp (hedge_H' ▸ H'.mem_edgeFinset.mpr (H'.mem_edgeSet.mpr hadj))
      with hcyc | hch
    · exact hKT₁_le (hπ_cyc (mem_edgeFinset.mp hcyc))
    · obtain ⟨f, hf, heq⟩ := Finset.mem_map.mp hch
      have hm : s(π i, π j) = f := by change s(i, j).map π = f; rw [← heq, hmap_repSym2]
      exact H₁.mem_edgeSet.mp (hm ▸ mem_edgeFinset.mp (Finset.mem_sdiff.mp hf).1)⟩
  let w' (i j : Fin N) : ℝ := w₂ (π i) (π j)
  have hw' : H'.IsPosEdgeWeight w' :=
    ⟨fun _ _ h ↦ hw₂.pos (hom_π.map_rel h), fun i j ↦ hw₂.symm (π i) (π j)⟩
  have hsym2_w' (g : Sym2 (Fin N)) : sym2EdgeWeight w' g = sym2EdgeWeight w₂ (g.map π) := by
    induction g using Sym2.ind with | _ i j =>
    change sym2EdgeWeight w' s(i, j) = sym2EdgeWeight w₂ s(π i, π j)
    rw [hw'.sym2EdgeWeight_mk, hw₂.sym2EdgeWeight_mk]
  have htr : ∀ e ∈ (cycleGraph.cycle k).edges, e ∈ H'.edgeSet := fun e he ↦
    edgeSet_mono (le_sup_left : cycleGraph N ≤ H') ((cycleGraph.cycle k).edges_subset_edgeSet he)
  let c' : H'.Walk 0 0 := (cycleGraph.cycle k).transfer H' htr
  have hc'_ham : c'.IsHamiltonianCycle :=
    (Walk.IsHamiltonianCycle.cycleGraph_cycle k).transfer htr
  have hc'_toFin : c'.edges.toFinset = (cycleGraph N).edgeFinset := by
    have hsub : c'.edges.toFinset ⊆ (cycleGraph N).edgeFinset := fun e he ↦ mem_edgeFinset.mpr
      ((cycleGraph.cycle k).edges_subset_edgeSet (by simpa [c'] using List.mem_toFinset.mp he))
    have hc_card : c'.edges.toFinset.card = N := by
      rw [List.toFinset_card_of_nodup hc'_ham.isCycle.isTrail.edges_nodup, c'.length_edges,
        hc'_ham.length_eq, Fintype.card_fin]
    have hcyc_le : (cycleGraph N).edgeFinset.card ≤ N := by
      refine (Finset.card_le_card (t := Finset.univ.image fun i : Fin N ↦ s(i, i + 1)) ?_).trans
        (Finset.card_image_le.trans (by simp))
      intro g hg; induction g using Sym2.ind with | _ i j =>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
          ((cycleGraph N).mem_edgeSet.mp (mem_edgeFinset.mp hg)) with rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hc' : IsUnitWeightSpanningCycle w' c' := by
    refine isUnitWeightSpanningCycle_iff.mpr ⟨hc'_ham, hw', fun g hg ↦ ?_,
      fun _ _ h ↦ hge1 (hom_π.map_rel h)⟩
    have hg_cyc : g ∈ (cycleGraph N).edgeFinset := hc'_toFin ▸ List.mem_toFinset.mpr hg
    induction g using Sym2.ind with | _ i j =>
    rw [hsym2_w']; exact hunit _ (hmem_T₁_of_KT₁ (hπ_cyc (mem_edgeFinset.mp hg_cyc)))
  have hgirth : H₁.weightedGirth w₂ ≤ H'.weightedGirth w' := by
    rw [H'.weightedGirth_def]; refine le_iInf fun u' ↦ le_iInf fun C' ↦ le_iInf fun hC' ↦ ?_
    by_cases hall_cyc : ∀ g ∈ C'.edges, g ∈ c'.edges
    · have hchain := isChain_darts_of_nodup_edges C' hC'.isTrail.edges_nodup
      have hN_le : N ≤ C'.length := by
        by_contra! hlt
        have hlt' : C'.length < Fintype.card (Fin N) := by simpa using hlt
        have h0_lt : 0 < Fintype.card (Fin N) := by simp [N]
        have hlen0 : C'.length = 0 :=
          (forall_isForwardDart_or_forall_isBackwardDart_of_isChain hc'_ham hchain hall_cyc).elim
            (fun hfwd ↦ cycFwdEquiv_iterate_injOn hc'_ham u' hlt' h0_lt
              (end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc'_ham hfwd).symm)
            (fun hbwd ↦ cycBwdEquiv_iterate_injOn hc'_ham u' hlt' h0_lt
              (end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart hc'_ham hbwd).symm)
        have h3 := hC'.three_le_length; omega
      have hmax_C' : Walk.maxEdgeWeight w' C' = 1 := by
        refine le_antisymm (hc'.maxEdgeWeight_le_one_of_edges_subset hall_cyc) ?_
        obtain ⟨g, hg, heq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw'.symm
          (fun _ _ h ↦ hw'.nonneg h) hC'.not_nil
        rw [← heq]; exact hc'.one_le_sym2EdgeWeight (C'.edges_subset_edgeSet hg)
      have hnorm_C' : (N : ℝ) ≤ Walk.normalizedWeight w' C' := by
        rw [Walk.normalizedWeight_def, hc'.weight_eq_length_of_edges_subset hall_cyc, hmax_C',
          div_one]; exact_mod_cast hN_le
      have ⟨v₁, C₁, hC₁⟩ : ∃ (v₁ : V₁) (C₁ : H₁.Walk v₁ v₁), C₁.IsCycle := by
        by_contra! hall; exact hacyc₁ fun {v} c hc ↦ hall v c hc
      have hC₁_len : C₁.length ≤ n₁ := by
        have hlen := C₁.length_support; have hle := hC₁.support_nodup.length_le_card
        cases hs : C₁.support with
        | nil => exact absurd hs C₁.support_ne_nil | cons _ _ => simp [hs] at hlen hle; omega
      have hnorm_C₁ : Walk.normalizedWeight w₂ C₁ ≤ (N : ℝ) :=
        (Walk.normalizedWeight_le_length hw₂ hC₁.not_nil).trans
          (by exact_mod_cast (show C₁.length ≤ N by omega))
      exact (hC₁.weightedGirth_le w₂).trans (EReal.coe_le_coe_iff.mpr (hnorm_C₁.trans hnorm_C'))
    · push Not at hall_cyc
      let S := C'.edges.toFinset.filter (· ∉ c'.edges)
      obtain ⟨g₀, hg₀_S, hg₀_max⟩ := Finset.exists_max_image S (sym2EdgeWeight w')
        (let ⟨g, hg, hng⟩ := hall_cyc; ⟨g, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, hng⟩⟩)
      have hg₀_mem : g₀ ∈ C'.edges := List.mem_toFinset.mp (Finset.mem_filter.mp hg₀_S).1
      have hg₀_notc : g₀ ∉ c'.edges := (Finset.mem_filter.mp hg₀_S).2
      have hmax_C' : Walk.maxEdgeWeight w' C' = sym2EdgeWeight w' g₀ := by
        obtain ⟨gm, hgm, heq_gm⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw'.symm
          (fun _ _ h ↦ hw'.nonneg h) hC'.not_nil
        refine le_antisymm ?_ (Walk.le_maxEdgeWeight_of_mem_edges hw'.symm hg₀_mem)
        rw [← heq_gm]; by_cases hgmc : gm ∈ c'.edges
        · rw [hc'.sym2EdgeWeight_eq_one hgmc]
          exact hc'.one_le_sym2EdgeWeight (C'.edges_subset_edgeSet hg₀_mem)
        · exact hg₀_max gm (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hgm, hgmc⟩)
      have hg₀_ch : g₀ ∈ chordSet' := by
        have hg₀H : g₀ ∈ H'.edgeFinset := mem_edgeFinset.mpr (C'.edges_subset_edgeSet hg₀_mem)
        rcases Finset.mem_union.mp (hedge_H' ▸ hg₀H) with hcyc | hch
        · exact (hg₀_notc (List.mem_toFinset.mp (hc'_toFin.symm ▸ hcyc))).elim
        · exact hch
      obtain ⟨e₀, he₀_ch, rfl⟩ := Finset.mem_map.mp hg₀_ch
      have he₀_notT : e₀ ∉ T₁ := (Finset.mem_sdiff.mp he₀_ch).2
      let W₁ : H₁.Walk (π u') (π u') := C'.map hom_π
      have hW₁_edges : W₁.edges = C'.edges.map (Sym2.map π) := Walk.edges_map hom_π C'
      have hpreim (g) (hg : g ∈ C'.edges) : g.map π = e₀ ↔ g = repSym2 e₀ := by
        refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ hmap_repSym2 e₀⟩
        rcases Finset.mem_union.mp (hedge_H' ▸ mem_edgeFinset.mpr (C'.edges_subset_edgeSet hg))
          with hcyc | hch
        · exfalso; apply he₀_notT; rw [← heq]
          induction g using Sym2.ind with | _ i j =>
          exact hmem_T₁_of_KT₁ (hπ_cyc (mem_edgeFinset.mp hcyc))
        · obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp hch
          rw [hmap_repSym2] at heq; exact congrArg repSym2 heq
      have hcount1 : W₁.edges.count e₀ = 1 :=
        hW₁_edges ▸ count_map_eq_one_of_nodup (Sym2.map π) hC'.isTrail.edges_nodup hg₀_mem hpreim
      obtain ⟨v₁, C₁, hC₁, he₀_C₁, hC₁_sub, hC₁_wt_le⟩ :=
        exists_isCycle_of_count_edges_eq_one W₁ hcount1
      have hC₁_wt : C₁.weight w₂ ≤ C'.weight w' :=
        (hC₁_wt_le hw₂.symm fun _ _ h ↦ hw₂.nonneg h).trans_eq
          (walk_weight_map hom_π (fun _ _ _ ↦ rfl) C')
      have hmax_eq : Walk.maxEdgeWeight w₂ C₁ = Walk.maxEdgeWeight w' C' := by
        refine le_antisymm ?_ (by
          rw [hmax_C', hsym2_w' (repSym2 e₀), hmap_repSym2]
          exact Walk.le_maxEdgeWeight_of_mem_edges hw₂.symm he₀_C₁)
        obtain ⟨fm, hfm, heq_fm⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw₂.symm
          (fun _ _ h ↦ hw₂.nonneg h) hC₁.not_nil
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hW₁_edges ▸ hC₁_sub fm hfm)
        rw [← heq_fm, ← hsym2_w' g]; exact Walk.le_maxEdgeWeight_of_mem_edges hw'.symm hg
      have hnorm_le : Walk.normalizedWeight w₂ C₁ ≤ Walk.normalizedWeight w' C' := by
        rw [Walk.normalizedWeight_def, Walk.normalizedWeight_def, hmax_eq]
        exact div_le_div_of_nonneg_right hC₁_wt (Walk.maxEdgeWeight_pos hw' hC'.not_nil).le
      exact (hC₁.weightedGirth_le w₂).trans (EReal.coe_le_coe_iff.mpr hnorm_le)
  have hlight : (1 / 2 : ℝ) * H₁.selfLightness w₂ ≤ H'.selfLightness w' := by
    have htot_ge : H₁.sumEdgeWeights w₂ ≤ H'.sumEdgeWeights w' := by
      rw [← hc'.totalEdgeWeight_sdiff_add,
        (H' \ cycleSubgraph c').sumEdgeWeights_eq_sum_edgeFinset,
        edgeFinset_sdiff_cycleSubgraph c', hedge_H', hc'_toFin,
        Finset.union_sdiff_cancel_left hdisj_cyc_ch, Finset.sum_map,
        Finset.sum_congr rfl fun f _ ↦ by rw [hsym2_w', hmap_repSym2], Fintype.card_fin]
      have hH₁_tot : H₁.sumEdgeWeights w₂ =
          ((n₁ - 1 : ℕ) : ℝ) + ∑ f ∈ chordSet₁, sym2EdgeWeight w₂ f := by
        rw [H₁.sumEdgeWeights_eq_sum_edgeFinset,
          ← Finset.sum_sdiff (fun _ he ↦ mem_edgeFinset.mpr (hT₁.1 he)), add_comm]
        congr 1; rw [Finset.sum_congr rfl fun e he ↦ hunit e he]; simp [hT₁.card_eq, n₁]
      rw [hH₁_tot]; linarith [show ((n₁ - 1 : ℕ) : ℝ) ≤ N by exact_mod_cast (by omega : _ ≤ _)]
    have hmst_H₁ := mstWeight_eq_card_sub_one_of_unit_spanningTree hw₂ hT₁ hunit hge1
    have hmst_H' : H'.mstWeight w' = (N : ℝ) - 1 := by simpa using hc'.mstWeight_eq
    have hmst_H'_pos : 0 < H'.mstWeight w' := by
      rw [hmst_H']; linarith [show (4 : ℝ) ≤ N by exact_mod_cast (by omega : 4 ≤ N)]
    have hmst_le2 : H'.mstWeight w' ≤ 2 * H₁.mstWeight w₂ := by
      rw [hmst_H', hmst_H₁, hN_eq, Nat.cast_sub (by omega : 2 ≤ 2 * n₁),
        Nat.cast_sub (by omega : 1 ≤ n₁)]; push_cast; linarith
    have hL₁_nn : 0 ≤ H₁.selfLightness w₂ :=
      div_nonneg (sumEdgeWeights_nonneg hw₂) (mstWeight_nonneg hw₂)
    have hmst₁_ne : H₁.mstWeight w₂ ≠ 0 := by rw [hmst_H₁]; exact_mod_cast (by omega : n₁ - 1 ≠ 0)
    rw [H'.selfLightness_def, le_div_iff₀ hmst_H'_pos]
    refine (mul_le_mul_of_nonneg_left hmst_le2 (by positivity)).trans (le_of_eq_of_le ?_ htot_ge)
    rw [H₁.selfLightness_def, show (1 / 2 : ℝ) * (H₁.sumEdgeWeights w₂ / H₁.mstWeight w₂) *
      (2 * H₁.mstWeight w₂) = H₁.sumEdgeWeights w₂ / H₁.mstWeight w₂ * H₁.mstWeight w₂ by ring,
      div_mul_cancel₀ _ hmst₁_ne]
  exact ⟨N, H', w', 0, c', hN_eq, hc', hgirth, hlight⟩

/-! ### Part 4: Unit-weight spanning cycle reduction and concrete witness -/

/-- **Unit-weight spanning cycle reduction (girth-monotonicity form)**: for any finite non-forest
graph `H` with positive symmetric edge weights `w`, there exists a graph `H'` on `Fin N`
(`3 ≤ N ≤ 4 * |V| - 6`) with edge weights `w'` and a unit-weight spanning cycle `c'` such that
`H.weightedGirth w ≤ H'.weightedGirth w'` and
`(1 / 4) * H.selfLightness w ≤ H'.selfLightness w'`. -/
theorem exists_unitWeightSpanningCycle_of_not_isAcyclic {V : Type u} [Fintype V]
    {H : SimpleGraph V} (hH : ¬ H.IsAcyclic) {w : V → V → ℝ} (hw : H.IsPosEdgeWeight w) :
    ∃ (N : ℕ) (H' : SimpleGraph (Fin N)) (w' : Fin N → Fin N → ℝ) (u₀ : Fin N)
      (c' : H'.Walk u₀ u₀), 3 ≤ N ∧ N ≤ 4 * Fintype.card V - 6 ∧ IsUnitWeightSpanningCycle w' c' ∧
      H.weightedGirth w ≤ H'.weightedGirth w' ∧
      (1 / 4 : ℝ) * H.selfLightness w ≤ H'.selfLightness w' := by
  have h3V : 3 ≤ Fintype.card V := card_ge_three_of_not_isAcyclic hH
  obtain ⟨V₁, _, H₁, w₂, T₁, h3₁, hle₁, hacyc₁, hw₂, hT₁, hunit, hge1, hg₁, hl₁⟩ :=
    exists_unitWeightMST_of_not_isAcyclic hH hw
  obtain ⟨N, H', w', u₀, c', hN_eq, hc', hg', hl'⟩ :=
    exists_unitWeightSpanningCycle_of_unitWeightMST hacyc₁ hw₂ hT₁ hunit hge1
  exact ⟨N, H', w', u₀, c', by omega, by omega, hc', hg₁.trans hg', by linarith⟩

/-- **Unit-weight spanning cycle reduction**: let `H` be a finite non-forest `n`-node graph with
positive symmetric edge weights `w` and weighted girth `> t`. Then there exists a graph `H'` on
`N ≤ 4 * n` nodes (`3 ≤ N`) with weighted girth `> t`, lightness `≥ (1 / 4) * H.selfLightness w`,
and a unit-weight spanning cycle. -/
theorem exists_unitWeightSpanningCycle_reduction {V : Type u} [Fintype V] {H : SimpleGraph V}
    (hH : ¬ H.IsAcyclic) {w : V → V → ℝ} (hw : H.IsPosEdgeWeight w) {t : ℝ}
    (ht : (t : EReal) < H.weightedGirth w) :
    ∃ (N : ℕ) (H' : SimpleGraph (Fin N)) (w' : Fin N → Fin N → ℝ) (u₀ : Fin N)
      (c' : H'.Walk u₀ u₀), 3 ≤ N ∧ N ≤ 4 * Fintype.card V ∧ IsUnitWeightSpanningCycle w' c' ∧
      (t : EReal) < H'.weightedGirth w' ∧
      (1 / 4 : ℝ) * H.selfLightness w ≤ H'.selfLightness w' := by
  obtain ⟨N, H', w', u₀, c', h3N, hleN, hc', hg', hl'⟩ :=
    exists_unitWeightSpanningCycle_of_not_isAcyclic hH hw
  exact ⟨N, H', w', u₀, c', h3N, by omega, hc', ht.trans_le hg', hl'⟩

private def kFourNonunifWeight (x y : Fin 4) : ℝ := if s(x, y) = s(0, 1) then 3 else 2

private lemma two_mul_length_le_weight_kFour :
    ∀ {a b : Fin 4} (p : (⊤ : SimpleGraph (Fin 4)).Walk a b),
      2 * (p.length : ℝ) ≤ p.weight kFourNonunifWeight
  | _, _, .nil => by simp
  | x, _, @Walk.cons _ _ _ z _ _ q => by
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, Walk.weight_cons]
    linarith [two_mul_length_le_weight_kFour q,
      show (2 : ℝ) ≤ kFourNonunifWeight x z by dsimp [kFourNonunifWeight]; split_ifs <;> norm_num]

/-- Concrete non-vacuity witness applying `exists_unitWeightSpanningCycle_reduction` to `K₄`
(`⊤ : SimpleGraph (Fin 4)`) with non-uniform edge weights (`w 0 1 = 3` and `w x y = 2` otherwise)
at threshold `t = 9 / 5`. -/
theorem exists_unitWeightSpanningCycle_from_complete_fin_four :
    let w : Fin 4 → Fin 4 → ℝ := fun x y ↦ if s(x, y) = s(0, 1) then 3 else 2
    ∃ (N : ℕ) (H' : SimpleGraph (Fin N)) (w' : Fin N → Fin N → ℝ) (u₀ : Fin N)
      (c' : H'.Walk u₀ u₀), 3 ≤ N ∧ N ≤ 16 ∧ IsUnitWeightSpanningCycle w' c' ∧
      (((9 / 5 : ℝ) : EReal) < H'.weightedGirth w') ∧
      (1 / 4 : ℝ) * (⊤ : SimpleGraph (Fin 4)).selfLightness w ≤ H'.selfLightness w' := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  have hacyc : ¬ K4.IsAcyclic := fun ha ↦ ha (Walk.cons (v := 1) (by decide)
    (Walk.cons (v := 2) (by decide) (Walk.cons (v := 0) (by decide) .nil)) : K4.Walk 0 0)
    ((Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.cons (Walk.IsPath.of_adj _) (by decide),
      by decide⟩)
  have hw : K4.IsPosEdgeWeight kFourNonunifWeight :=
    ⟨fun x y _ ↦ by dsimp [kFourNonunifWeight]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [kFourNonunifWeight]; rw [Sym2.eq_swap]⟩
  have hgirth : (((9 / 5 : ℝ) : EReal) < K4.weightedGirth kFourNonunifWeight) := by
    rw [K4.coe_lt_weightedGirth_iff]; intro u C hC
    have h6 : (6 : ℝ) ≤ C.weight kFourNonunifWeight := by
      linarith [two_mul_length_le_weight_kFour C,
        show (3 : ℝ) ≤ C.length by exact_mod_cast hC.three_le_length]
    obtain ⟨e, -, hmax_eq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw.symm
      (fun _ _ h ↦ hw.nonneg h) hC.not_nil
    have hmax_pos := Walk.maxEdgeWeight_pos hw hC.not_nil
    have hmax_le : Walk.maxEdgeWeight kFourNonunifWeight C ≤ 3 := by
      rw [← hmax_eq]; induction e using Sym2.ind with
      | _ x y => rw [hw.sym2EdgeWeight_mk]; dsimp [kFourNonunifWeight]; split_ifs <;> norm_num
    rw [Walk.normalizedWeight_def, lt_div_iff₀ hmax_pos]; linarith
  exact exists_unitWeightSpanningCycle_reduction hacyc hw hgirth

end Papers.arxiv_2305_18647
