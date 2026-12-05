module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceLabeling
public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Radio Labelings, Span, and Radio Number on Canonical Graph Carriers

This module bridges Definition 1.1 and the elementary properties of radio labelings from Section 1
of Bantva and Vihol, *Some techniques to find large lower bound trees for the radio number*
(`arXiv:2303.06432`), directly onto the canonical `PaperLib` carriers
`SimpleGraph.IsRadioLabeling`, `SimpleGraph.radioNumber`, `SimpleGraph.IsL21Labeling`,
`SimpleGraph.labelSpan`, and `SimpleGraph.lambdaNumber`:

1. **Connected-graph distance bridge and symmetries (`isRadioLabeling_diam_iff_dist`,
   `isRadioLabeling_add_const`, `isRadioLabeling_sub_const`, `isRadioLabeling_reflect`,
   `iso_isRadioLabeling_diam_iff`, `iso_radioNumber_diam_eq`)**: equates `G.IsRadioLabeling G.diam`
   on connected graphs with the `G.dist` condition `G.diam + 1 ≤ G.dist u v + |f u - f v|`, and
   records translation, reflection, and isomorphism invariance.
2. **Nonnegative `maxLabel` span and optimal labelings (`maxLabel`, `IsOptimalRadioLabeling`)**:
   the `0`-based span `max_{v ∈ V} f(v)` used in Section 2 and Figure 1, matching
   `G.radioNumber G.diam`, existence of optimal labelings vanishing at some vertex, and the
   relation to `SimpleGraph.labelSpan`.
3. **Induced strict vertex ordering (`isRadioLabeling_injective`,
   `exists_sorted_equiv_of_isRadioLabeling`)**: on a finite connected graph, every radio labeling
   is injective and induces a strictly increasing enumeration `u₀, u₁, …, u_{n-1}` of `V` with
   `maxLabel f = f u_{n-1}`.
4. **$L(2,1)$-labelings (`isRadioLabeling_diam_iff_isL21Labeling_of_diam_eq_two`,
   `radioNumber_diam_eq_lambdaNumber_of_diam_eq_two`)**: shows `G.radioNumber G.diam =
   G.lambdaNumber` whenever `G.diam = 2`.

## Main declarations

- `Papers.arxiv_2303_06432.isRadioLabeling_diam_iff_dist`,
  `Papers.arxiv_2303_06432.dist_add_natAbs_ge_of_isRadioLabeling`,
  `Papers.arxiv_2303_06432.isRadioLabeling_add_const`,
  `Papers.arxiv_2303_06432.isRadioLabeling_sub_const`,
  `Papers.arxiv_2303_06432.isRadioLabeling_reflect`,
  `Papers.arxiv_2303_06432.iso_diam_eq`,
  `Papers.arxiv_2303_06432.iso_isRadioLabeling_diam_iff`,
  `Papers.arxiv_2303_06432.iso_radioNumber_diam_eq`,
  `Papers.arxiv_2303_06432.isRadioLabeling_injective`
- `Papers.arxiv_2303_06432.maxLabel`, `Papers.arxiv_2303_06432.maxLabel_def`,
  `Papers.arxiv_2303_06432.radioNumber_le_maxLabel`,
  `Papers.arxiv_2303_06432.IsOptimalRadioLabeling`,
  `Papers.arxiv_2303_06432.exists_isOptimalRadioLabeling`,
  `Papers.arxiv_2303_06432.IsOptimalRadioLabeling.exists_apply_eq_zero`
- `Papers.arxiv_2303_06432.exists_sorted_equiv_of_isRadioLabeling`,
  `Papers.arxiv_2303_06432.maxLabel_eq_apply_last`
- `Papers.arxiv_2303_06432.isRadioLabeling_diam_iff_isL21Labeling_of_diam_eq_two`,
  `Papers.arxiv_2303_06432.radioNumber_diam_eq_lambdaNumber_of_diam_eq_two`

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 1:
  Definition 1.1, the `L(2,1)`-labeling remark, and the induced ordering remarks.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

section TreeCentroidDefs

variable {V W : Type*}

/-- Distance weight `w_G(v) = ∑ u, G.dist v u` of a vertex `v` in a finite graph `G`. -/
noncomputable def distWeight [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u : V, G.dist v u

/-- Definitional expansion of `distWeight`. -/
theorem distWeight_def [Fintype V] (G : SimpleGraph V) (v : V) :
    G.distWeight v = ∑ u : V, G.dist v u := by rfl

/-- On a subsingleton vertex type, `distWeight` is identically `0`. -/
@[simp]
theorem distWeight_eq_zero_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V)
    (v : V) : G.distWeight v = 0 := by
  rw [G.distWeight_def]
  exact Finset.sum_eq_zero fun u _ ↦ by rw [Subsingleton.elim u v, dist_self]

/-- Graph weight `w(G) = inf_v w_G(v)` of a finite graph `G`. -/
noncomputable def graphWeight [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range G.distWeight)

/-- Every vertex has distance weight at least `G.graphWeight`. -/
theorem graphWeight_le_distWeight [Fintype V] (G : SimpleGraph V) (v : V) :
    G.graphWeight ≤ G.distWeight v :=
  Nat.sInf_le ⟨v, rfl⟩

/-- On a nonempty finite graph, some vertex attains `G.graphWeight`. -/
theorem exists_distWeight_eq_graphWeight [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, G.distWeight v = G.graphWeight :=
  Nat.sInf_mem (Set.range_nonempty G.distWeight)

/-- The set of weight centers (distance-weight minimizers) of `G`. -/
def weightCenterSet [Fintype V] (G : SimpleGraph V) : Set V :=
  {v | G.distWeight v = G.graphWeight}

/-- Membership characterization of `weightCenterSet`. -/
theorem mem_weightCenterSet_iff [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ G.weightCenterSet ↔ G.distWeight v = G.graphWeight := by rfl

/-- Any vertex outside `G.weightCenterSet` has strictly greater distance weight than
`G.graphWeight`. -/
theorem graphWeight_lt_distWeight_of_notMem [Fintype V] (G : SimpleGraph V) {v : V}
    (hv : v ∉ G.weightCenterSet) : G.graphWeight < G.distWeight v :=
  lt_of_le_of_ne (G.graphWeight_le_distWeight v) fun h ↦ hv h.symm

/-- Every nonempty finite graph has a nonempty `weightCenterSet`. -/
theorem nonempty_weightCenterSet [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.weightCenterSet.Nonempty :=
  G.exists_distWeight_eq_graphWeight

/-- Centroid distance (level) `L_G(v) = min_{x ∈ W(G)} G.dist v x`. -/
noncomputable def centroidDist [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  sInf {k : ℕ | ∃ x ∈ G.weightCenterSet, G.dist v x = k}

/-- Definitional expansion of `centroidDist`. -/
theorem centroidDist_def [Fintype V] (G : SimpleGraph V) (v : V) :
    G.centroidDist v = sInf {k : ℕ | ∃ x ∈ G.weightCenterSet, G.dist v x = k} := by rfl

/-- Every weight center has centroid distance `0`. -/
theorem centroidDist_eq_zero_of_mem [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : v ∈ G.weightCenterSet) : G.centroidDist v = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨v, hv, dist_self⟩)

/-- Total centroid distance `L(G) = ∑ v, G.centroidDist v`. -/
noncomputable def totalCentroidDist [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, G.centroidDist v

/-- Definitional expansion of `totalCentroidDist`. -/
theorem totalCentroidDist_def [Fintype V] (G : SimpleGraph V) :
    G.totalCentroidDist = ∑ v : V, G.centroidDist v := by rfl

/-- Graph isomorphisms preserve `distWeight`. -/
theorem Iso.distWeight_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.distWeight (e v) = G.distWeight v := by
  rw [H.distWeight_def, G.distWeight_def]
  rw [← Equiv.sum_comp e.toEquiv (fun u ↦ H.dist (e v) u)]
  exact Finset.sum_congr rfl fun u _ ↦ e.dist_eq v u

/-- Graph isomorphisms preserve `graphWeight`. -/
theorem Iso.graphWeight_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.graphWeight = G.graphWeight := by
  unfold graphWeight
  congr 1
  ext k
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e.symm w, by rw [← e.distWeight_eq (e.symm w), e.apply_symm_apply]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨e v, e.distWeight_eq v⟩

/-- Graph isomorphisms preserve `weightCenterSet`. -/
theorem Iso.mem_weightCenterSet_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} : e v ∈ H.weightCenterSet ↔ v ∈ G.weightCenterSet := by
  rw [H.mem_weightCenterSet_iff, G.mem_weightCenterSet_iff, e.distWeight_eq, e.graphWeight_eq]

/-- Graph isomorphisms preserve `centroidDist`. -/
theorem Iso.centroidDist_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.centroidDist (e v) = G.centroidDist v := by
  rw [H.centroidDist_def, G.centroidDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨y, hy, hk⟩
    refine ⟨e.symm y, (e.mem_weightCenterSet_iff).mp (by rwa [e.apply_symm_apply]), ?_⟩
    rw [← e.dist_eq v (e.symm y), e.apply_symm_apply]
    exact hk
  · rintro ⟨x, hx, hk⟩
    exact ⟨e x, e.mem_weightCenterSet_iff.mpr hx, (e.dist_eq v x).trans hk⟩

/-- Graph isomorphisms preserve `totalCentroidDist`. -/
theorem Iso.totalCentroidDist_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.totalCentroidDist = G.totalCentroidDist := by
  rw [H.totalCentroidDist_def, G.totalCentroidDist_def]
  rw [← Equiv.sum_comp e.toEquiv H.centroidDist]
  exact Finset.sum_congr rfl fun v _ ↦ e.centroidDist_eq v

/-- Every vertex of the complete graph `⊤` is a weight center. -/
theorem weightCenterSet_top [Fintype V] : (⊤ : SimpleGraph V).weightCenterSet = Set.univ := by
  classical
  have hwt : ∀ v : V, (⊤ : SimpleGraph V).distWeight v = Fintype.card V - 1 := fun v ↦ by
    rw [distWeight_def]
    have hcongr : ∑ u : V, (⊤ : SimpleGraph V).dist v u =
        ∑ u : V, if u = v then 0 else 1 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with h
      · subst h; exact dist_self
      · exact dist_eq_one_iff_adj.mpr (Ne.symm h)
    rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  ext v
  simp only [Set.mem_univ, iff_true, mem_weightCenterSet_iff]
  have : Nonempty V := ⟨v⟩
  obtain ⟨m, hm⟩ := (⊤ : SimpleGraph V).exists_distWeight_eq_graphWeight
  rw [← hm, hwt v, hwt m]

/-- Across an edge `u ~ v` in a finite tree `T`,
`T.distWeight u + (T.edgeSide u v).card = T.distWeight v + (T.edgeSide v u).card`. -/
theorem IsTree.distWeight_add_card_edgeSide [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    T.distWeight u + (T.edgeSide u v).card = T.distWeight v + (T.edgeSide v u).card := by
  classical
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
  have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hdisj : Disjoint (T.edgeSide u v) (T.edgeSide v u) := hbr.disjoint_edgeSide
  have hunion : T.edgeSide u v ∪ T.edgeSide v u = Finset.univ := by
    rw [← hbr.compl_edgeSide hT.connected.preconnected, Finset.union_compl]
  have hd_uv : ∀ z ∈ T.edgeSide u v, T.dist v z = T.dist u z + 1 := fun z hz ↦ by
    have hz' : z ∈ T.bridgeReachSet u v := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hz
    have hdist := hbr'.dist_eq_add_one_add_of_adj huv.symm (T.self_mem_bridgeReachSet v u) hz'
    rw [dist_self, zero_add] at hdist
    omega
  have hd_vu : ∀ z ∈ T.edgeSide v u, T.dist u z = T.dist v z + 1 := fun z hz ↦ by
    have hz' : z ∈ T.bridgeReachSet v u := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hz
    have hdist := hbr.dist_eq_add_one_add_of_adj huv (T.self_mem_bridgeReachSet u v) hz'
    rw [dist_self, zero_add] at hdist
    omega
  have hwu : T.distWeight u =
      (∑ z ∈ T.edgeSide u v, T.dist u z) + (∑ z ∈ T.edgeSide v u, T.dist v z) +
        (T.edgeSide v u).card := by
    have hsplit : T.distWeight u =
        (∑ z ∈ T.edgeSide u v, T.dist u z) + (∑ z ∈ T.edgeSide v u, T.dist u z) := by
      rw [T.distWeight_def, ← Finset.sum_union hdisj, hunion]
    have hvu : ∑ z ∈ T.edgeSide v u, T.dist u z =
        (∑ z ∈ T.edgeSide v u, T.dist v z) + (T.edgeSide v u).card := by
      have hcongr : ∑ z ∈ T.edgeSide v u, T.dist u z =
          ∑ z ∈ T.edgeSide v u, (T.dist v z + 1) :=
        Finset.sum_congr rfl fun z hz ↦ hd_vu z hz
      rw [hcongr, Finset.sum_add_distrib]
      simp
    omega
  have hwv : T.distWeight v =
      (∑ z ∈ T.edgeSide u v, T.dist u z) + (∑ z ∈ T.edgeSide v u, T.dist v z) +
        (T.edgeSide u v).card := by
    have hsplit : T.distWeight v =
        (∑ z ∈ T.edgeSide u v, T.dist v z) + (∑ z ∈ T.edgeSide v u, T.dist v z) := by
      rw [T.distWeight_def, ← Finset.sum_union hdisj, hunion]
    have huv_s : ∑ z ∈ T.edgeSide u v, T.dist v z =
        (∑ z ∈ T.edgeSide u v, T.dist u z) + (T.edgeSide u v).card := by
      have hcongr : ∑ z ∈ T.edgeSide u v, T.dist v z =
          ∑ z ∈ T.edgeSide u v, (T.dist u z + 1) :=
        Finset.sum_congr rfl fun z hz ↦ hd_uv z hz
      rw [hcongr, Finset.sum_add_distrib]
      simp
    omega
  omega

private theorem edgeSide_ssubset_of_adj [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {q p x : V} (hqp : T.Adj q p) (hpx : T.Adj p x) (hqx : x ≠ q) :
    T.edgeSide x p ⊂ T.edgeSide p q := by
  have hss : T.edgeSide x p ⊆ T.edgeSide p q := by
    intro z hz
    have hz' : z ∈ T.bridgeReachSet x p := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hz
    have hmem : z ∈ T.bridgeReachSet p q := by
      rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hqp.symm]
      right
      simp only [Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
      exact ⟨x, ⟨hpx, hqx⟩, hz'⟩
    simpa [← coe_edgeSide_eq_bridgeReachSet] using hmem
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hss, fun heq ↦ ?_⟩
  have hp_in : p ∈ T.edgeSide p q := by simp
  rw [← heq] at hp_in
  have hp_in' : p ∈ T.bridgeReachSet x p := by
    simpa [← coe_edgeSide_eq_bridgeReachSet] using hp_in
  exact (hT.isBridge_of_adj hpx.symm).notMem_bridgeReachSet hp_in'

/-- Every finite tree has either a unique weight center or two adjacent weight centers. -/
theorem IsTree.exists_eq_singleton_or_pair_weightCenterSet [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (∃ w : V, T.weightCenterSet = {w}) ∨
      (∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ T.Adj w₁ w₂ ∧ T.weightCenterSet = {w₁, w₂}) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨w₁, hw₁⟩ := T.nonempty_weightCenterSet
  have hw₁_eq : T.distWeight w₁ = T.graphWeight := T.mem_weightCenterSet_iff.mp hw₁
  have hnb_le : ∀ {x : V}, T.Adj w₁ x → 2 * (T.edgeSide x w₁).card ≤ Fintype.card V := by
    intro x hwx
    have hstep := hT.distWeight_add_card_edgeSide hwx
    have hsum := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hwx)
    have hle : T.distWeight w₁ ≤ T.distWeight x := hw₁_eq.symm ▸ T.graphWeight_le_distWeight x
    omega
  have hhalf : ∀ (k : ℕ) (y : V), T.dist w₁ y = k → 1 ≤ k →
      2 * (T.edgeSide y (hT.treeParent w₁ y)).card ≤ Fintype.card V := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ r ihr =>
      intro y hdy _
      have hy_ne : y ≠ w₁ := fun h ↦ by subst h; simp at hdy
      have hpy_adj : T.Adj (hT.treeParent w₁ y) y := hT.adj_treeParent hy_ne
      have hdpy : T.dist w₁ (hT.treeParent w₁ y) = r := by
        have := hT.vertexLength_treeParent_add_one hy_ne
        simp only [vertexLength_def] at this
        omega
      by_cases hr0 : r = 0
      · have hpy_eq : hT.treeParent w₁ y = w₁ :=
          (hT.connected.dist_eq_zero_iff.mp (hdpy.trans hr0)).symm
        rw [hpy_eq]
        exact hnb_le (hpy_eq ▸ hpy_adj)
      · have hprev := ihr (hT.treeParent w₁ y) hdpy (by omega)
        have hpy_ne : hT.treeParent w₁ y ≠ w₁ := fun h ↦ by rw [h, dist_self] at hdpy; omega
        have hqy_adj : T.Adj (hT.treeParent w₁ (hT.treeParent w₁ y)) (hT.treeParent w₁ y) :=
          hT.adj_treeParent hpy_ne
        have hne_qy : y ≠ hT.treeParent w₁ (hT.treeParent w₁ y) := by
          intro heq
          have hdq := hT.vertexLength_treeParent_add_one hpy_ne
          simp only [vertexLength_def, ← heq] at hdq
          omega
        have hlt := Finset.card_lt_card (edgeSide_ssubset_of_adj hT hqy_adj hpy_adj hne_qy)
        omega
  have hdist_gt_one : ∀ v : V, 2 ≤ T.dist w₁ v → v ∉ T.weightCenterSet := by
    intro v hv_dist
    have hstrict : ∀ (n : ℕ) (x : V),
        T.dist w₁ x = n → 2 ≤ n → T.distWeight w₁ < T.distWeight x := by
      intro n
      induction n with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro x hdx hm
        have hx_ne : x ≠ w₁ := fun h ↦ by subst h; simp at hdx
        have hpx : T.Adj (hT.treeParent w₁ x) x := hT.adj_treeParent hx_ne
        have hdp : T.dist w₁ (hT.treeParent w₁ x) = m := by
          have := hT.vertexLength_treeParent_add_one hx_ne
          simp only [vertexLength_def] at this
          omega
        have hp_ne : hT.treeParent w₁ x ≠ w₁ := fun h ↦ by rw [h, dist_self] at hdp; omega
        have hqp : T.Adj (hT.treeParent w₁ (hT.treeParent w₁ x)) (hT.treeParent w₁ x) :=
          hT.adj_treeParent hp_ne
        have hne_qx : x ≠ hT.treeParent w₁ (hT.treeParent w₁ x) := by
          intro heq
          have hdq := hT.vertexLength_treeParent_add_one hp_ne
          simp only [vertexLength_def, ← heq] at hdq
          omega
        have hcard_lt := Finset.card_lt_card (edgeSide_ssubset_of_adj hT hqp hpx hne_qx)
        have hstep_px := hT.distWeight_add_card_edgeSide hpx
        have hsum_px := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hpx)
        have hle_pq := hhalf m (hT.treeParent w₁ x) hdp (by omega)
        have hp_ge : T.distWeight w₁ ≤ T.distWeight (hT.treeParent w₁ x) :=
          hw₁_eq.symm ▸ T.graphWeight_le_distWeight _
        omega
    intro hv
    have hlt := hstrict (T.dist w₁ v) v rfl hv_dist
    have hv_eq := T.mem_weightCenterSet_iff.mp hv
    omega
  by_cases hex : ∃ w₂ : V, w₂ ≠ w₁ ∧ w₂ ∈ T.weightCenterSet
  · obtain ⟨w₂, hne, hw₂⟩ := hex
    have hd1 : T.dist w₁ w₂ = 1 := by
      have hpos : 0 < T.dist w₁ w₂ :=
        Nat.pos_of_ne_zero fun h ↦ hne (hT.connected.dist_eq_zero_iff.mp h).symm
      have hlt2 : T.dist w₁ w₂ < 2 := by
        by_contra hge
        exact hdist_gt_one w₂ (by omega) hw₂
      omega
    have hadj : T.Adj w₁ w₂ := dist_eq_one_iff_adj.mp hd1
    right
    refine ⟨w₁, w₂, hne.symm, hadj, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hx1 : x = w₁
      · exact Or.inl hx1
      · right
        have hdx1 : T.dist w₁ x = 1 := by
          have hpos : 0 < T.dist w₁ x :=
            Nat.pos_of_ne_zero fun h ↦ hx1 (hT.connected.dist_eq_zero_iff.mp h).symm
          have hlt2 : T.dist w₁ x < 2 := by
            by_contra hge
            exact hdist_gt_one x (by omega) hx
          omega
        have hadjx : T.Adj w₁ x := dist_eq_one_iff_adj.mp hdx1
        by_contra hx2
        have hstep2 := hT.distWeight_add_card_edgeSide hadj
        have hsum2 := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hadj)
        have hstepx := hT.distWeight_add_card_edgeSide hadjx
        have hsumx := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hadjx)
        have hw2_eq := T.mem_weightCenterSet_iff.mp hw₂
        have hwx_eq := T.mem_weightCenterSet_iff.mp hx
        have hdisj : Disjoint (T.edgeSide w₂ w₁) (T.edgeSide x w₁) := by
          rw [Finset.disjoint_left]
          intro z hz2 hzx
          have hz2' : z ∈ T.bridgeReachSet w₂ w₁ := by
            simpa [← coe_edgeSide_eq_bridgeReachSet] using hz2
          have hzx' : z ∈ T.bridgeReachSet x w₁ := by
            simpa [← coe_edgeSide_eq_bridgeReachSet] using hzx
          exact Set.disjoint_left.mp
            (hT.pairwise_disjoint_bridgeReachSet_neighborSet w₁
              (i := ⟨w₂, hadj⟩) (j := ⟨x, hadjx⟩) (fun h ↦ hx2 (congrArg Subtype.val h).symm))
            hz2' hzx'
        have hw1_not2 : w₁ ∉ T.edgeSide w₂ w₁ := by
          simpa [← coe_edgeSide_eq_bridgeReachSet] using
            (hT.isBridge_of_adj hadj.symm).notMem_bridgeReachSet
        have hw1_notx : w₁ ∉ T.edgeSide x w₁ := by
          simpa [← coe_edgeSide_eq_bridgeReachSet] using
            (hT.isBridge_of_adj hadjx.symm).notMem_bridgeReachSet
        have hsub_erase : T.edgeSide w₂ w₁ ∪ T.edgeSide x w₁ ⊆ Finset.univ.erase w₁ := by
          intro z hz
          rw [Finset.mem_erase]
          refine ⟨fun hzw ↦ ?_, Finset.mem_univ z⟩
          subst hzw
          rcases Finset.mem_union.mp hz with h | h
          · exact hw1_not2 h
          · exact hw1_notx h
        have hcard_u : (T.edgeSide w₂ w₁).card + (T.edgeSide x w₁).card ≤ Fintype.card V - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj]
          calc (T.edgeSide w₂ w₁ ∪ T.edgeSide x w₁).card
              ≤ (Finset.univ.erase w₁).card := Finset.card_le_card hsub_erase
            _ = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ w₁)
        have hposV : 0 < Fintype.card V := Fintype.card_pos
        omega
    · rintro (rfl | rfl)
      · exact hw₁
      · exact hw₂
  · left
    refine ⟨w₁, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hx ↦ by_contra fun hne ↦ hex ⟨x, hne, hx⟩, fun h ↦ h ▸ hw₁⟩

private theorem dist_pathGraph_eq (n : ℕ) (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  have hle : ∀ (d : ℕ) (a b : Fin n), a.1 ≤ b.1 → b.1 - a.1 = d → (pathGraph n).dist a b ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro a b hab hd
      let a' : Fin n := ⟨a.1 + 1, by omega⟩
      have hadj : (pathGraph n).Adj a a' := by rw [pathGraph_adj]; left; rfl
      have h1 : (pathGraph n).dist a a' = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 := ih a' b (by dsimp [a']; omega) (by dsimp [a']; omega)
      have htri := (isTree_pathGraph.mpr (by omega : n ≠ 0)).connected.dist_triangle
        (u := a) (v := a') (w := b)
      omega
  have hge : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) ≤ (pathGraph n).dist i j := by
    have hconn : (pathGraph n).Connected :=
      (isTree_pathGraph.mpr (by have := i.2; omega)).connected
    obtain ⟨p, -, hp⟩ := hconn.exists_path_of_dist i j
    rw [← hp]
    clear hp hconn
    induction p with
    | nil => simp
    | @cons a b c hadj r ih =>
      rw [pathGraph_adj] at hadj
      simp only [Walk.length_cons]
      omega
  by_cases hij : i.1 ≤ j.1
  · have := hle (j.1 - i.1) i j hij rfl; omega
  · have := hle (i.1 - j.1) j i (by omega) rfl
    rw [dist_comm] at this; omega

/-- The unique weight center of `P₃ = pathGraph 3` is `1`. -/
theorem pathGraph_three_weightCenterSet : (pathGraph 3).weightCenterSet = {1} := by
  have hwt : ∀ v : Fin 3, (pathGraph 3).distWeight v =
      ∑ u : Fin 3, Int.natAbs ((v.1 : ℤ) - (u.1 : ℤ)) := fun v ↦ by
    rw [distWeight_def]
    exact Finset.sum_congr rfl fun u _ ↦ dist_pathGraph_eq 3 v u
  have h0 : (pathGraph 3).distWeight 0 = 3 := by rw [hwt]; decide
  have h1 : (pathGraph 3).distWeight 1 = 2 := by rw [hwt]; decide
  have h2 : (pathGraph 3).distWeight 2 = 3 := by rw [hwt]; decide
  have hgw : (pathGraph 3).graphWeight = 2 := by
    obtain ⟨m, hm⟩ := (pathGraph 3).exists_distWeight_eq_graphWeight
    have hle := (pathGraph 3).graphWeight_le_distWeight 1
    fin_cases m <;> [change (pathGraph 3).distWeight 0 = _ at hm;
      change (pathGraph 3).distWeight 1 = _ at hm;
      change (pathGraph 3).distWeight 2 = _ at hm] <;> omega
  ext v
  rw [mem_weightCenterSet_iff, Set.mem_singleton_iff, hgw]
  fin_cases v <;> [change (pathGraph 3).distWeight 0 = 2 ↔ (0 : Fin 3) = 1;
    change (pathGraph 3).distWeight 1 = 2 ↔ (1 : Fin 3) = 1;
    change (pathGraph 3).distWeight 2 = 2 ↔ (2 : Fin 3) = 1] <;>
    simp [h0, h1, h2]

/-- The weight centers of `P₄ = pathGraph 4` are `1` and `2`. -/
theorem pathGraph_four_weightCenterSet : (pathGraph 4).weightCenterSet = {1, 2} := by
  have hwt : ∀ v : Fin 4, (pathGraph 4).distWeight v =
      ∑ u : Fin 4, Int.natAbs ((v.1 : ℤ) - (u.1 : ℤ)) := fun v ↦ by
    rw [distWeight_def]
    exact Finset.sum_congr rfl fun u _ ↦ dist_pathGraph_eq 4 v u
  have h0 : (pathGraph 4).distWeight 0 = 6 := by rw [hwt]; decide
  have h1 : (pathGraph 4).distWeight 1 = 4 := by rw [hwt]; decide
  have h2 : (pathGraph 4).distWeight 2 = 4 := by rw [hwt]; decide
  have h3 : (pathGraph 4).distWeight 3 = 6 := by rw [hwt]; decide
  have hgw : (pathGraph 4).graphWeight = 4 := by
    obtain ⟨m, hm⟩ := (pathGraph 4).exists_distWeight_eq_graphWeight
    have hle := (pathGraph 4).graphWeight_le_distWeight 1
    fin_cases m <;> [change (pathGraph 4).distWeight 0 = _ at hm;
      change (pathGraph 4).distWeight 1 = _ at hm;
      change (pathGraph 4).distWeight 2 = _ at hm;
      change (pathGraph 4).distWeight 3 = _ at hm] <;> omega
  ext v
  rw [mem_weightCenterSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hgw]
  fin_cases v <;> [change (pathGraph 4).distWeight 0 = 4 ↔ (0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2;
    change (pathGraph 4).distWeight 1 = 4 ↔ (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2;
    change (pathGraph 4).distWeight 2 = 4 ↔ (2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2;
    change (pathGraph 4).distWeight 3 = 4 ↔ (3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2] <;>
    simp [h0, h1, h2, h3]

end TreeCentroidDefs

end SimpleGraph

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Connected Distance Bridge and Labeling Invariance -/

section RadioLabelingBridge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- On a connected graph `G`, `G.IsRadioLabeling G.diam f` holds if and only if
`G.diam + 1 ≤ G.dist u v + |f u - f v|` for all distinct `u ≠ v`. -/
theorem isRadioLabeling_diam_iff_dist (hG : G.Connected) {f : V → ℕ} :
    G.IsRadioLabeling G.diam f ↔
      ∀ ⦃u v : V⦄, u ≠ v → G.diam + 1 ≤ G.dist u v + Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
  rw [SimpleGraph.isRadioLabeling_iff]
  refine ⟨fun hf u v huv ↦ ?_, fun hf u v huv ↦ ?_⟩
  · have h := hf huv
    rw [← (hG u v).coe_dist_eq_edist] at h
    exact_mod_cast h
  · rw [← (hG u v).coe_dist_eq_edist]
    exact_mod_cast hf huv

/-- On a connected graph `G`, extract `k + 1 ≤ G.dist u v + |f u - f v|` from
`G.IsRadioLabeling k f` for distinct `u ≠ v`. -/
theorem dist_add_natAbs_ge_of_isRadioLabeling (hG : G.Connected) {k : ℕ} {f : V → ℕ}
    (hf : G.IsRadioLabeling k f) {u v : V} (huv : u ≠ v) :
    k + 1 ≤ G.dist u v + Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
  have h := SimpleGraph.isRadioLabeling_iff.mp hf huv
  rw [← (hG u v).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- Shifting every label upward by `c : ℕ` preserves `G.IsRadioLabeling k`. -/
theorem isRadioLabeling_add_const {k : ℕ} {f : V → ℕ} (hf : G.IsRadioLabeling k f) (c : ℕ) :
    G.IsRadioLabeling k (fun v ↦ f v + c) := by
  rw [SimpleGraph.isRadioLabeling_iff] at hf ⊢
  intro u v huv
  have hdiff : ((f u + c : ℕ) : ℤ) - ((f v + c : ℕ) : ℤ) = (f u : ℤ) - (f v : ℤ) := by
    push_cast
    omega
  rw [hdiff]
  exact hf huv

/-- Shifting every label downward by `c : ℕ` when `∀ v, c ≤ f v` preserves
`G.IsRadioLabeling k`. -/
theorem isRadioLabeling_sub_const {k : ℕ} {f : V → ℕ} (hf : G.IsRadioLabeling k f) (c : ℕ)
    (hc : ∀ v, c ≤ f v) : G.IsRadioLabeling k (fun v ↦ f v - c) := by
  rw [SimpleGraph.isRadioLabeling_iff] at hf ⊢
  intro u v huv
  have hdiff : ((f u - c : ℕ) : ℤ) - ((f v - c : ℕ) : ℤ) = (f u : ℤ) - (f v : ℤ) := by
    have hu := hc u
    have hv := hc v
    omega
  rw [hdiff]
  exact hf huv

/-- Reflecting labels around `M` (`v ↦ M - f v`) preserves `G.IsRadioLabeling k` when
`∀ v, f v ≤ M`. -/
theorem isRadioLabeling_reflect {k : ℕ} {f : V → ℕ} (hf : G.IsRadioLabeling k f) (M : ℕ)
    (hM : ∀ v, f v ≤ M) : G.IsRadioLabeling k (fun v ↦ M - f v) := by
  rw [SimpleGraph.isRadioLabeling_iff] at hf ⊢
  intro u v huv
  have hdiff : Int.natAbs (((M - f u : ℕ) : ℤ) - ((M - f v : ℕ) : ℤ)) =
      Int.natAbs ((f u : ℤ) - (f v : ℤ)) := by
    have hu := hM u
    have hv := hM v
    omega
  rw [hdiff]
  exact hf huv

/-- Graph isomorphisms preserve diameter `SimpleGraph.diam`. -/
theorem iso_diam_eq (e : G ≃g H) : G.diam = H.diam := by
  simp only [SimpleGraph.diam]
  congr 1
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist, SimpleGraph.ediam_eq_iSup_iSup_edist]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
    rw [← e.edist_eq]
    exact le_iSup_of_le (e u) (le_iSup (fun y ↦ H.edist (e u) y) (e v))
  · refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
    rw [← e.symm.edist_eq]
    exact le_iSup_of_le (e.symm u) (le_iSup (fun y ↦ G.edist (e.symm u) y) (e.symm v))

/-- Graph isomorphisms preserve and reflect `IsRadioLabeling k`. -/
theorem iso_isRadioLabeling_iff (e : G ≃g H) (k : ℕ) (f : W → ℕ) :
    G.IsRadioLabeling k (f ∘ e) ↔ H.IsRadioLabeling k f := by
  rw [SimpleGraph.isRadioLabeling_iff, SimpleGraph.isRadioLabeling_iff]
  refine ⟨fun hf u v huv ↦ ?_, fun hf u v huv ↦ ?_⟩
  · have h := hf (e.symm.injective.ne huv)
    simp only [Function.comp_apply, e.apply_symm_apply, e.symm.edist_eq] at h
    exact h
  · have h := hf (e.injective.ne huv)
    simpa only [Function.comp_apply, e.edist_eq] using h

/-- Graph isomorphisms preserve and reflect `G.IsRadioLabeling G.diam`. -/
theorem iso_isRadioLabeling_diam_iff (e : G ≃g H) (f : W → ℕ) :
    G.IsRadioLabeling G.diam (f ∘ e) ↔ H.IsRadioLabeling H.diam f := by
  rw [iso_diam_eq e]
  exact iso_isRadioLabeling_iff e H.diam f

/-- Graph isomorphisms preserve `G.radioNumber G.diam`. -/
theorem iso_radioNumber_diam_eq [Fintype V] [Fintype W] (e : G ≃g H) :
    G.radioNumber G.diam = H.radioNumber H.diam := by
  rw [iso_diam_eq e]
  exact SimpleGraph.Iso.radioNumber_eq e H.diam

/-- On a finite connected graph, every `G.diam`-radio labeling is injective. -/
theorem isRadioLabeling_injective [Finite V] (hG : G.Connected) {f : V → ℕ}
    (hf : G.IsRadioLabeling G.diam f) : Function.Injective f := by
  intro u v heq
  by_contra huv
  have : Nonempty V := ⟨u⟩
  have h1 := dist_add_natAbs_ge_of_isRadioLabeling hG hf huv
  have h2 : G.dist u v ≤ G.diam := G.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)
  simp [heq] at h1
  omega

end RadioLabelingBridge

/-! ### 2. Nonnegative Span `maxLabel` and Optimal Radio Labelings -/

section MaxLabelAndOptimal

variable {V W : Type*}

/-- The `0`-based span `max {f v | v ∈ V}` of a vertex labeling `f : V → ℕ`, agreeing with
`SimpleGraph.labelSpan f` whenever `f` vanishes at some vertex. -/
def maxLabel [Fintype V] (f : V → ℕ) : ℕ :=
  Finset.univ.sup f

/-- Definitional expansion of `maxLabel`. -/
theorem maxLabel_def [Fintype V] (f : V → ℕ) : maxLabel f = Finset.univ.sup f := by rfl

/-- Every vertex label is at most `maxLabel f`. -/
theorem apply_le_maxLabel [Fintype V] (f : V → ℕ) (v : V) : f v ≤ maxLabel f :=
  Finset.le_sup (Finset.mem_univ v)

/-- Upper-bound characterization of `maxLabel`. -/
theorem maxLabel_le_iff [Fintype V] {f : V → ℕ} {k : ℕ} :
    maxLabel f ≤ k ↔ ∀ v : V, f v ≤ k := by
  simp [maxLabel_def]

/-- On a nonempty finite vertex type, some vertex attains `maxLabel f`. -/
theorem exists_apply_eq_maxLabel [Fintype V] [Nonempty V] (f : V → ℕ) :
    ∃ v : V, f v = maxLabel f := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  exact ⟨v, hv.symm⟩

/-- Precomposing a labeling with an equivalence preserves `maxLabel`. -/
@[simp]
theorem maxLabel_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℕ) :
    maxLabel (f ∘ e) = maxLabel f := by
  apply le_antisymm
  · rw [maxLabel_le_iff]
    intro v
    exact apply_le_maxLabel f (e v)
  · rw [maxLabel_le_iff]
    intro w
    simpa using apply_le_maxLabel (f ∘ e) (e.symm w)

/-- If `f` vanishes at some vertex, its reflection `v ↦ M - f v` has `maxLabel` equal to `M`. -/
theorem maxLabel_reflect [Fintype V] {f : V → ℕ} {M : ℕ} (hzero : ∃ v, f v = 0) :
    maxLabel (fun v ↦ M - f v) = M := by
  apply le_antisymm
  · rw [maxLabel_le_iff]
    intro v
    omega
  · obtain ⟨v₀, hv₀⟩ := hzero
    calc
      M = M - f v₀ := by omega
      _ ≤ maxLabel (fun v ↦ M - f v) := apply_le_maxLabel (fun v ↦ M - f v) v₀

/-- Every `k`-radio labeling `f` bounds `G.radioNumber k ≤ maxLabel f`. -/
theorem radioNumber_le_maxLabel [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsRadioLabeling k f) : G.radioNumber k ≤ maxLabel f :=
  SimpleGraph.radioNumber_le_iff.mpr ⟨f, hf, fun v ↦ apply_le_maxLabel f v⟩

/-- `SimpleGraph.labelSpan f` is bounded above by `maxLabel f`. -/
theorem labelSpan_le_maxLabel [Fintype V] (f : V → ℕ) :
    SimpleGraph.labelSpan f ≤ maxLabel f :=
  SimpleGraph.labelSpan_le_of_le (apply_le_maxLabel f)

/-- If `f` vanishes at some vertex, `SimpleGraph.labelSpan f = maxLabel f`. -/
theorem labelSpan_eq_maxLabel_of_exists_zero [Fintype V] {f : V → ℕ} (h0 : ∃ v, f v = 0) :
    SimpleGraph.labelSpan f = maxLabel f := by
  obtain ⟨v₀, hv₀⟩ := h0
  have : Nonempty V := ⟨v₀⟩
  rw [SimpleGraph.labelSpan_eq_finset_sup'_sub_inf']
  have hinf : Finset.univ.inf' Finset.univ_nonempty f = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.inf'_le f (Finset.mem_univ v₀)).trans_eq hv₀)
  have hsup : Finset.univ.sup' Finset.univ_nonempty f = maxLabel f := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro v _
      exact apply_le_maxLabel f v
    · obtain ⟨v₁, hv₁⟩ := exists_apply_eq_maxLabel f
      rw [← hv₁]
      exact Finset.le_sup' f (Finset.mem_univ v₁)
  rw [hinf, Nat.sub_zero, hsup]

/-- A radio labeling `f` of `G` is **optimal** (in the `0`-based convention of Bantva–Vihol)
if `G.IsRadioLabeling G.diam f` and `maxLabel f = G.radioNumber G.diam`. -/
def IsOptimalRadioLabeling [Fintype V] (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  G.IsRadioLabeling G.diam f ∧ maxLabel f = G.radioNumber G.diam

/-- Definitional expansion of `IsOptimalRadioLabeling`. -/
theorem isOptimalRadioLabeling_def [Fintype V] (G : SimpleGraph V) (f : V → ℕ) :
    IsOptimalRadioLabeling G f ↔
      G.IsRadioLabeling G.diam f ∧ maxLabel f = G.radioNumber G.diam := by rfl

/-- Every finite simple graph admits an optimal radio labeling. -/
theorem exists_isOptimalRadioLabeling [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsOptimalRadioLabeling G f := by
  obtain ⟨f, hf, hle⟩ := G.exists_optimal_isRadioLabeling G.diam
  exact ⟨f, hf, le_antisymm (maxLabel_le_iff.mpr hle) (radioNumber_le_maxLabel hf)⟩

/-- Any optimal radio labeling on a nonempty finite graph assigns `0` to some vertex. -/
theorem IsOptimalRadioLabeling.exists_apply_eq_zero [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {f : V → ℕ} (hf : IsOptimalRadioLabeling G f) :
    ∃ v : V, f v = 0 := by
  by_contra hall
  push Not at hall
  have hpos : ∀ v : V, 1 ≤ f v := fun v ↦ Nat.one_le_iff_ne_zero.mpr (hall v)
  have hf' : G.IsRadioLabeling G.diam (fun v ↦ f v - 1) :=
    isRadioLabeling_sub_const hf.1 1 hpos
  obtain ⟨vmax, hvmax⟩ := exists_apply_eq_maxLabel (fun v ↦ f v - 1)
  have hle1 : G.radioNumber G.diam ≤ f vmax - 1 := hvmax ▸ radioNumber_le_maxLabel hf'
  have hle2 : f vmax ≤ G.radioNumber G.diam := hf.2 ▸ apply_le_maxLabel f vmax
  have hge1 : 1 ≤ f vmax := hpos vmax
  omega

end MaxLabelAndOptimal

/-! ### 3. Linear Order Induced by a Radio Labeling -/

section SortedOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every radio labeling `f` of a finite connected graph `G` induces a bijection
`u : Fin (Fintype.card V) ≃ V` ordering the vertices strictly increasingly by label:
`f (u 0) < f (u 1) < … < f (u (n - 1))`. -/
theorem exists_sorted_equiv_of_isRadioLabeling (hG : G.Connected) {f : V → ℕ}
    (hf : G.IsRadioLabeling G.diam f) :
    ∃ u : Fin (Fintype.card V) ≃ V, StrictMono (f ∘ u) := by
  classical
  have hinj : Function.Injective f := isRadioLabeling_injective hG hf
  let S : Finset ℕ := Finset.univ.image f
  have hcard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let eSort : Fin (Fintype.card V) ≃o S := S.orderIsoOfFin hcard
  have hbij : Function.Bijective (fun v : V ↦
      (⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩ : S)) := by
    refine ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨v, rfl⟩
  let eVert : V ≃ S := Equiv.ofBijective _ hbij
  let u : Fin (Fintype.card V) ≃ V := eSort.toEquiv.trans eVert.symm
  refine ⟨u, fun i j hij ↦ ?_⟩
  have hval : ∀ k : Fin (Fintype.card V), f (u k) = (eSort k).1 := by
    intro k
    have h1 : eVert (u k) = eSort k := Equiv.apply_symm_apply eVert (eSort k)
    exact congrArg Subtype.val h1
  simp only [Function.comp_apply, hval]
  exact eSort.strictMono hij

/-- In a strictly increasing enumeration `u : Fin n ≃ V` of `f` on a nonempty vertex type,
the last vertex `u ⟨n - 1, _⟩` achieves `maxLabel f`. -/
theorem maxLabel_eq_apply_last [Nonempty V] {f : V → ℕ} {u : Fin (Fintype.card V) ≃ V}
    (hu : StrictMono (f ∘ u)) :
    maxLabel f = f (u ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  apply le_antisymm
  · rw [maxLabel_le_iff]
    intro v
    have hle : u.symm v ≤ last := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (u.symm v).isLt)
    have hmono := hu.monotone hle
    simpa [Function.comp_apply] using hmono
  · exact apply_le_maxLabel f (u last)

end SortedOrder

/-! ### 4. Diameter-Two Equivalence with `SimpleGraph.lambdaNumber` -/

section L21Equivalence

variable {V : Type*}

/-- When `G.diam = 2`, `G.IsRadioLabeling G.diam f` holds if and only if `f` is an
`L(2,1)`-labeling (`G.IsL21Labeling f`). -/
theorem isRadioLabeling_diam_iff_isL21Labeling_of_diam_eq_two [Finite V] {G : SimpleGraph V}
    (hd : G.diam = 2) (f : V → ℕ) :
    G.IsRadioLabeling G.diam f ↔ G.IsL21Labeling f := by
  have : Nontrivial V := G.nontrivial_of_diam_ne_zero (by omega)
  have hconn : G.Connected :=
    SimpleGraph.connected_iff_ediam_ne_top.mpr (G.ediam_ne_top_of_diam_ne_zero (by omega))
  rw [isRadioLabeling_diam_iff_dist hconn, SimpleGraph.isL21Labeling_iff_dist]
  refine ⟨fun hf ↦ ⟨fun u v hd1 ↦ ?_, fun u v hd2 ↦ ?_⟩, fun hf u v huv ↦ ?_⟩
  · have hne : u ≠ v := fun heq ↦ by simp [heq] at hd1
    have h := hf hne
    omega
  · have hne : u ≠ v := fun heq ↦ by simp [heq] at hd2
    have h := hf hne
    omega
  · have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
    have hle : G.dist u v ≤ G.diam := G.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
    have hcases : G.dist u v = 1 ∨ G.dist u v = 2 := by omega
    rcases hcases with hd1 | hd2
    · have := hf.1 hd1; omega
    · have := hf.2 hd2; omega

/-- For any finite simple graph `G` of diameter `G.diam = 2`,
`G.radioNumber G.diam = G.lambdaNumber`. -/
theorem radioNumber_diam_eq_lambdaNumber_of_diam_eq_two [Fintype V] {G : SimpleGraph V}
    (hd : G.diam = 2) : G.radioNumber G.diam = G.lambdaNumber := by
  apply le_antisymm
  · obtain ⟨f, hf, hle⟩ := SimpleGraph.hasL21Span_iff_exists.mp G.lambdaNumber_spec
    exact SimpleGraph.radioNumber_le_iff.mpr
      ⟨f, (isRadioLabeling_diam_iff_isL21Labeling_of_diam_eq_two hd f).mpr hf, hle⟩
  · obtain ⟨g, hg_opt⟩ := exists_isOptimalRadioLabeling G
    have hg_l21 : G.IsL21Labeling g :=
      (isRadioLabeling_diam_iff_isL21Labeling_of_diam_eq_two hd g).mp hg_opt.1
    exact SimpleGraph.lambdaNumber_le_of_isL21Labeling hg_l21
      (fun v ↦ hg_opt.2 ▸ apply_le_maxLabel g v)

end L21Equivalence

end Papers.arxiv_2303_06432
