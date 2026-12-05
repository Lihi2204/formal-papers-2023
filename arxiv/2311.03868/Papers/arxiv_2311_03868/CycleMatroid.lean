module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_03868.LocalEstimation

/-!
# Cycle Matroid Rank of a Graphing

This module formalizes the cycle matroid rank function of a bounded-degree Borel graphing on a
standard Borel space, its re-randomizing component partitions, its edge-measure sandwich bounds, and
its submodularity and smoothness properties, following Sections 4.1–4.2 of László Lovász, *The
matroid of a graphing* (`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024).

## Main declarations

- `Papers.arxiv_2311_03868.edgeMeasure_subgraphing_eq_div_averageDegree`,
  `Papers.arxiv_2311_03868.edgeMeasure_subgraphing_eq_div_averageDegree_of_subset`.
- `Papers.arxiv_2311_03868.hasRerandomizingProperty_reachableSetoid`,
  `Papers.arxiv_2311_03868.isBorelPartition_and_hasRerandomizingProperty_reachableSetoid`.
- `Papers.arxiv_2311_03868.spanSubgraph`, `Papers.arxiv_2311_03868.compPartition`,
  `Papers.arxiv_2311_03868.isBorelPartition_compPartition`,
  `Papers.arxiv_2311_03868.hasRerandomizingProperty_compPartition`,
  `Papers.arxiv_2311_03868.matroidRank`,
  `Papers.arxiv_2311_03868.subgraphing_matroidRank_eq`,
  `Papers.arxiv_2311_03868.ofFiniteGraph_matroidRank_eq_finiteTotalRank`,
  `Papers.arxiv_2311_03868.ofFiniteGraph_matroidRank_eq_one_sub_components`.
- `Papers.arxiv_2311_03868.matroidRank_bounds_unnorm`,
  `Papers.arxiv_2311_03868.matroidRank_bounds`,
  `Papers.arxiv_2311_03868.matroidRank_bounds_of_symm`,
  `Papers.arxiv_2311_03868.matroidRank_le_degree_mul_edgeMeasure`.
- `Papers.arxiv_2311_03868.IsStronglyBounded`,
  `Papers.arxiv_2311_03868.IsContinuousFromAbove`,
  `Papers.arxiv_2311_03868.IsAbsolutelyContinuousEdge`,
  `Papers.arxiv_2311_03868.isAbsolutelyContinuousEdge_iff_toReal`,
  `Papers.arxiv_2311_03868.psi_compPartition_supermod`,
  `Papers.arxiv_2311_03868.matroidRank_mono`, `Papers.arxiv_2311_03868.matroidRank_submod`,
  `Papers.arxiv_2311_03868.matroidRank_subadd`,
  `Papers.arxiv_2311_03868.matroidRank_diff_le`,
  `Papers.arxiv_2311_03868.isStronglyBounded_matroidRank`,
  `Papers.arxiv_2311_03868.isContinuousFromAbove_matroidRank`,
  `Papers.arxiv_2311_03868.isAbsolutelyContinuousEdge_matroidRank`,
  `Papers.arxiv_2311_03868.matroidRank_properties`.
- `Papers.arxiv_2311_03868.completeThreeGraphing`, `Papers.arxiv_2311_03868.treeOneK3`,
  `Papers.arxiv_2311_03868.treeTwoK3`,
  `Papers.arxiv_2311_03868.strict_submod_matroidRank_completeThreeGraphing`,
  `Papers.arxiv_2311_03868.edge01P3`, `Papers.arxiv_2311_03868.edge12P3`,
  `Papers.arxiv_2311_03868.add_matroidRank_pathThreeGraphing`.

## Source correspondence

Formalizes Sections 4.1–4.2 ("Graphing basics" and "The rank function") of László Lovász, "The
matroid of a graphing" (`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- `EQ:AB-BA` and `EQ:ETA-PI2`: `SimpleGraph.Graphing.measure_preserving_integral` and
  `SimpleGraph.Graphing.edgeMeasure_toReal_eq_inv_averageDegree_mul_integral` (from
  `PaperLib.Combinatorics.Graphing.Basic`).
- `EQ:EDGE-SUB`: `SimpleGraph.Graphing.averageDegree_mul_edgeMeasure_subgraphing` (from
  `PaperLib.Combinatorics.Graphing.Basic`),
  `Papers.arxiv_2311_03868.edgeMeasure_subgraphing_eq_div_averageDegree`,
  `Papers.arxiv_2311_03868.edgeMeasure_subgraphing_eq_div_averageDegree_of_subset`.
- `EQ:RHO-EXPECT`: `Papers.arxiv_2311_03868.ofFiniteGraph_matroidRank_eq_finiteTotalRank`,
  `Papers.arxiv_2311_03868.ofFiniteGraph_matroidRank_eq_one_sub_components`.
- `EQ:PSI-GRAPHING`: `Papers.arxiv_2311_03868.spanSubgraph`,
  `Papers.arxiv_2311_03868.compPartition`, `Papers.arxiv_2311_03868.matroidRank`,
  `Papers.arxiv_2311_03868.subgraphing_matroidRank_eq`.
- `LEM:RESAMPLE`: `Papers.arxiv_2311_03868.isBorelPartition_reachableSetoid` (from
  `Papers.arxiv_2311_03868.LocalEstimation`),
  `Papers.arxiv_2311_03868.hasRerandomizingProperty_reachableSetoid`,
  `Papers.arxiv_2311_03868.isBorelPartition_and_hasRerandomizingProperty_reachableSetoid`.
- `LEM:RHO-ETA`: `Papers.arxiv_2311_03868.matroidRank_bounds_unnorm`,
  `Papers.arxiv_2311_03868.matroidRank_bounds`,
  `Papers.arxiv_2311_03868.matroidRank_bounds_of_symm`,
  `Papers.arxiv_2311_03868.matroidRank_le_degree_mul_edgeMeasure`.
- `EQ:GR-SUPER` and `COR:PSI-SUPERMOD`: `Papers.arxiv_2311_03868.IsStronglyBounded`,
  `Papers.arxiv_2311_03868.IsContinuousFromAbove`,
  `Papers.arxiv_2311_03868.IsAbsolutelyContinuousEdge`,
  `Papers.arxiv_2311_03868.psi_compPartition_supermod`,
  `Papers.arxiv_2311_03868.matroidRank_mono`, `Papers.arxiv_2311_03868.matroidRank_submod`,
  `Papers.arxiv_2311_03868.matroidRank_subadd`,
  `Papers.arxiv_2311_03868.matroidRank_diff_le`,
  `Papers.arxiv_2311_03868.isStronglyBounded_matroidRank`,
  `Papers.arxiv_2311_03868.isContinuousFromAbove_matroidRank`,
  `Papers.arxiv_2311_03868.isAbsolutelyContinuousEdge_matroidRank`,
  `Papers.arxiv_2311_03868.matroidRank_properties`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03868

/-! ### Reachability setoid helpers on simple graphs -/

section ReachableSetoidHelpers

variable {V : Type*}

private lemma reachableSetoid_bot : (⊥ : SimpleGraph V).reachableSetoid = ⊥ := by
  ext u v
  change (⊥ : SimpleGraph V).Reachable u v ↔ u = v
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ Reachable.refl u⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

private lemma reachableSetoid_mono {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) :
    H₁.reachableSetoid ≤ H₂.reachableSetoid :=
  fun _ _ hr ↦ hr.mono h

private lemma reachableSetoid_sup (H₁ H₂ : SimpleGraph V) :
    (H₁ ⊔ H₂).reachableSetoid = H₁.reachableSetoid ⊔ H₂.reachableSetoid := by
  refine le_antisymm ?_ (sup_le (reachableSetoid_mono le_sup_left)
    (reachableSetoid_mono le_sup_right))
  intro u v ⟨p⟩
  induction p with
  | nil => exact (H₁.reachableSetoid ⊔ H₂.reachableSetoid).refl' _
  | @cons a b _ hadj _ ih =>
    rw [SimpleGraph.sup_adj] at hadj
    have hab : (H₁.reachableSetoid ⊔ H₂.reachableSetoid) a b :=
      hadj.elim (fun h1 ↦ (le_sup_left : H₁.reachableSetoid ≤ _) h1.reachable)
        (fun h2 ↦ (le_sup_right : H₂.reachableSetoid ≤ _) h2.reachable)
    exact (H₁.reachableSetoid ⊔ H₂.reachableSetoid).trans' hab ih

private lemma equivClass_reachableSetoid_singleton_of_neighborSet_empty {H : SimpleGraph V} {u : V}
    (hnb : H.neighborSet u = ∅) : equivClass H.reachableSetoid u = {u} := by
  ext w
  rw [mem_equivClass_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨p⟩ ↦ ?_, ?_⟩
  · cases p with
    | nil => rfl
    | @cons _ v _ hadj _ =>
      have hv : v ∈ H.neighborSet u := hadj
      rw [hnb] at hv
      exact False.elim hv
  · rintro rfl
    exact Reachable.refl _

end ReachableSetoidHelpers

/-! ### Subgraphing edge-measure scaling (`EQ:EDGE-SUB`) -/

section SubgraphingEdgeMeasure

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- Average-degree ratio formula for the normalized edge measure of a subgraphing (`EQ:EDGE-SUB`):
when `0 < (G.subgraphing F hF).averageDegree`, evaluating `(G.subgraphing F hF).edgeMeasure` on any
set `X ⊆ J × J` gives `(G.averageDegree / (G.subgraphing F hF).averageDegree)` times
`(G.edgeMeasure (X ∩ F)).toReal`. -/
theorem edgeMeasure_subgraphing_eq_div_averageDegree (G : Graphing J) {F : Set (J × J)}
    (hF : G.IsBorelEdgeSet F) (hpos : 0 < (G.subgraphing F hF).averageDegree)
    (X : Set (J × J)) :
    ((G.subgraphing F hF).edgeMeasure X).toReal =
      G.averageDegree / (G.subgraphing F hF).averageDegree *
        (G.edgeMeasure (X ∩ F)).toReal := by
  have hmul := G.averageDegree_mul_edgeMeasure_subgraphing F hF X
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm]
  exact hmul

/-- Specialization of `edgeMeasure_subgraphing_eq_div_averageDegree` to subsets `X ⊆ F` of the
subgraphing's edge set (`EQ:EDGE-SUB`). -/
theorem edgeMeasure_subgraphing_eq_div_averageDegree_of_subset (G : Graphing J) {F : Set (J × J)}
    (hF : G.IsBorelEdgeSet F) (hpos : 0 < (G.subgraphing F hF).averageDegree)
    {X : Set (J × J)} (hXF : X ⊆ F) :
    ((G.subgraphing F hF).edgeMeasure X).toReal =
      G.averageDegree / (G.subgraphing F hF).averageDegree * (G.edgeMeasure X).toReal := by
  rw [edgeMeasure_subgraphing_eq_div_averageDegree G hF hpos X, Set.inter_eq_left.mpr hXF]

end SubgraphingEdgeMeasure

/-! ### Re-randomizing property of connected components (`LEM:RESAMPLE`) -/

section Resample

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- On a standard Borel space, the connected-component partition `G.graph.reachableSetoid` of a
graphing `G` has the re-randomizing property with respect to `G.measure` (`LEM:RESAMPLE`). -/
theorem hasRerandomizingProperty_reachableSetoid (G : Graphing J) :
    HasRerandomizingProperty G.graph.reachableSetoid G.measure := by
  let P := G.graph.reachableSetoid
  have hP : IsBorelPartition P := isBorelPartition_reachableSetoid G
  let B := finiteClassUnion P
  have hB : MeasurableSet B := hP.measurableSet_finiteClassUnion
  intro A hA
  change ∫⁻ x, rerandMeasure P x A ∂G.measure = G.measure A
  let A₁ := A ∩ B
  let A₂ := A \ B
  have hA₁ : MeasurableSet A₁ := hA.inter hB
  have hA₂ : MeasurableSet A₂ := hA.diff hB
  have hdisj : Disjoint A₁ A₂ := disjoint_inf_sdiff
  have hunion : A₁ ∪ A₂ = A := Set.inter_union_sdiff A B
  have hfin_part : ∫⁻ x, rerandMeasure P x A₁ ∂G.measure = G.measure A₁ := by
    let f : J × J → ℝ≥0∞ :=
      (B ×ˢ A₁).indicator fun q ↦ ((equivClass P q.1).ncard : ℝ≥0∞)⁻¹
    have hf : Measurable f :=
      ((((measurable_from_top (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
        hP.measurable_ncard_equivClass).comp measurable_fst).inv).indicator (hB.prod hA₁)
    have hout : ∀ x : J,
        (∑' y : G.graph.reachableComponent x, f (x, y.1)) = rerandMeasure P x A₁ := by
      intro x
      by_cases hx : (equivClass P x).Finite
      · have hxB : x ∈ B := hx
        have hcomp_fin : (G.graph.reachableComponent x).Finite := hx
        let _ : Fintype (G.graph.reachableComponent x) := hcomp_fin.fintype
        classical
        rw [tsum_fintype, rerandMeasure_apply_of_finite hx A₁]
        have hterm : ∀ y : G.graph.reachableComponent x,
            f (x, y.1) = if y.1 ∈ A₁ then ((equivClass P x).ncard : ℝ≥0∞)⁻¹ else 0 := fun y ↦ by
          by_cases hy : y.1 ∈ A₁
          · have hmem : (x, y.1) ∈ B ×ˢ A₁ := ⟨hxB, hy⟩
            simp [f, hmem, hy]
          · have hmem : (x, y.1) ∉ B ×ˢ A₁ := fun h ↦ hy h.2
            simp [f, hmem, hy]
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        congr 1
        have himg : ((Finset.univ.filter (fun y : G.graph.reachableComponent x ↦ y.1 ∈ A₁)).image
            Subtype.val : Set J) = equivClass P x ∩ A₁ := by
          ext z
          simp only [Finset.coe_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_image, Subtype.exists, Set.mem_inter_iff]
          exact ⟨fun ⟨w, hw, hyA, hwz⟩ ↦ hwz ▸ ⟨hw, hyA⟩, fun ⟨hzP, hzA⟩ ↦ ⟨z, hzP, hzA, rfl⟩⟩
        have hncard := Set.ncard_coe_finset
          ((Finset.univ.filter (fun y : G.graph.reachableComponent x ↦ y.1 ∈ A₁)).image
            Subtype.val)
        rw [himg, Finset.card_image_of_injective _ Subtype.val_injective] at hncard
        exact congrArg Nat.cast hncard.symm
      · have hxB : x ∉ B := hx
        have hxA₁ : x ∉ A₁ := fun h ↦ hxB h.2
        have hzero : ∀ y : G.graph.reachableComponent x, f (x, y.1) = 0 := fun y ↦
          Set.indicator_of_notMem (fun h : (x, y.1) ∈ B ×ˢ A₁ ↦ hxB h.1) _
        simp_rw [hzero, tsum_zero]
        rw [rerandMeasure_apply_of_infinite hx A₁, Set.indicator_of_notMem hxA₁]
    have hin : ∀ y : J,
        (∑' x : G.graph.reachableComponent y, f (x.1, y)) = A₁.indicator 1 y := by
      intro y
      by_cases hy : y ∈ A₁
      · have hyfin : (equivClass P y).Finite := hy.2
        have hcomp_fin : (G.graph.reachableComponent y).Finite := hyfin
        let _ : Fintype (G.graph.reachableComponent y) := hcomp_fin.fintype
        classical
        rw [tsum_fintype, Set.indicator_of_mem hy, Pi.one_apply]
        have hterm : ∀ x : G.graph.reachableComponent y,
            f (x.1, y) = ((equivClass P y).ncard : ℝ≥0∞)⁻¹ := fun x ↦ by
          have hcls : equivClass P x.1 = equivClass P y :=
            (equivClass_eq_iff.mpr x.2).symm
          have hxB : x.1 ∈ B := mem_finiteClassUnion_iff.mpr (hcls ▸ hyfin)
          have hmem : (x.1, y) ∈ B ×ˢ A₁ := ⟨hxB, hy⟩
          dsimp only [f]
          rw [Set.indicator_of_mem hmem, hcls]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have himg : ((Finset.univ : Finset (G.graph.reachableComponent y)).image
            Subtype.val : Set J) = equivClass P y := by
          ext z
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subtype.range_coe_subtype]
          rfl
        have hncard := Set.ncard_coe_finset
          ((Finset.univ : Finset (G.graph.reachableComponent y)).image Subtype.val)
        rw [himg, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_univ] at hncard
        have hpos : 0 < (equivClass P y).ncard :=
          (Set.ncard_pos hyfin).mpr (equivClass_nonempty P y)
        rw [← hncard]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hncard ▸ hpos.ne'))
          (ENNReal.natCast_ne_top _)
      · have hzero : ∀ x : G.graph.reachableComponent y, f (x.1, y) = 0 := fun x ↦
          Set.indicator_of_notMem (fun h : (x.1, y) ∈ B ×ˢ A₁ ↦ hy h.2) _
        simp_rw [hzero, tsum_zero]
        rw [Set.indicator_of_notMem hy]
    calc ∫⁻ x, rerandMeasure P x A₁ ∂G.measure
        = ∫⁻ x, (∑' y : G.graph.reachableComponent x, f (x, y.1)) ∂G.measure := by
          simp_rw [hout]
      _ = ∫⁻ y, (∑' x : G.graph.reachableComponent y, f (x.1, y)) ∂G.measure :=
          G.massTransportPrinciple hf
      _ = ∫⁻ y, A₁.indicator 1 y ∂G.measure := by simp_rw [hin]
      _ = G.measure A₁ := lintegral_indicator_one hA₁
  have hinf_part : ∫⁻ x, rerandMeasure P x A₂ ∂G.measure = G.measure A₂ := by
    have hpt : ∀ x : J, rerandMeasure P x A₂ = A₂.indicator 1 x := fun x ↦ by
      by_cases hx : (equivClass P x).Finite
      · have hxA₂ : x ∉ A₂ := fun h ↦ h.2 hx
        have hemp : equivClass P x ∩ A₂ = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxz, hzA₂⟩
          rw [mem_equivClass_iff] at hxz
          exact hzA₂.2 (mem_finiteClassUnion_iff.mpr
            ((equivClass_eq_iff.mpr hxz) ▸ hx))
        rw [rerandMeasure_apply_of_finite hx A₂, hemp, Set.ncard_empty, Nat.cast_zero,
          ENNReal.zero_div, Set.indicator_of_notMem hxA₂]
      · exact rerandMeasure_apply_of_infinite hx A₂
    simp_rw [hpt]
    exact lintegral_indicator_one hA₂
  have hadd : ∀ x : J, rerandMeasure P x A = rerandMeasure P x A₁ + rerandMeasure P x A₂ :=
    fun x ↦ by rw [← hunion, measure_union hdisj hA₂]
  simp_rw [hadd]
  rw [lintegral_add_left (hP.measurable_rerandMeasure_apply hA₁), hfin_part, hinf_part,
    ← measure_union hdisj hA₂, hunion]

/-- Combined Borel-partition and re-randomization theorem for connected components of a graphing on
a standard Borel space (`LEM:RESAMPLE`). -/
theorem isBorelPartition_and_hasRerandomizingProperty_reachableSetoid (G : Graphing J) :
    IsBorelPartition G.graph.reachableSetoid ∧
      HasRerandomizingProperty G.graph.reachableSetoid G.measure :=
  ⟨isBorelPartition_reachableSetoid G, hasRerandomizingProperty_reachableSetoid G⟩

end Resample

/-! ### Spanning subgraphs, component partitions `𝒫^X`, and cycle matroid rank `ρ_G(X)` -/

section RankDef

variable {J : Type*} [MeasurableSpace J]

/-- Spanning simple subgraph of `G.graph` generated by a pair set `X ⊆ J × J`, retaining all edges
`{u, v}` of `G.graph` for which `(u, v) ∈ X` or `(v, u) ∈ X`. For symmetric Borel edge sets
`hX : G.IsBorelEdgeSet X`, this coincides with `G.edgeSubgraph X hX`. -/
def spanSubgraph (G : Graphing J) (X : Set (J × J)) : SimpleGraph J where
  Adj u v := G.graph.Adj u v ∧ ((u, v) ∈ X ∨ (v, u) ∈ X)
  symm := ⟨fun _ _ ⟨hadj, hX⟩ ↦ ⟨hadj.symm, hX.symm⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.graph.loopless.irrefl u hadj⟩

theorem spanSubgraph_def (G : Graphing J) (X : Set (J × J)) :
    (spanSubgraph G X).Adj =
      fun u v : J ↦ G.graph.Adj u v ∧ ((u, v) ∈ X ∨ (v, u) ∈ X) := rfl

@[simp, grind =] theorem spanSubgraph_adj (G : Graphing J) (X : Set (J × J)) {u v : J} :
    (spanSubgraph G X).Adj u v ↔ G.graph.Adj u v ∧ ((u, v) ∈ X ∨ (v, u) ∈ X) := Iff.rfl
/-- Every `G.spanSubgraph X` is a spanning subgraph of `G.graph`. -/
theorem spanSubgraph_le (G : Graphing J) (X : Set (J × J)) : spanSubgraph G X ≤ G.graph :=
  fun _ _ h ↦ h.1
/-- Monotonicity of `G.spanSubgraph` with respect to edge-set inclusion. -/
theorem spanSubgraph_mono (G : Graphing J) {X Y : Set (J × J)} (hXY : X ⊆ Y) :
    spanSubgraph G X ≤ spanSubgraph G Y :=
  fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj, h.imp (fun h1 ↦ hXY h1) (fun h2 ↦ hXY h2)⟩
@[simp, grind =] theorem spanSubgraph_empty (G : Graphing J) : spanSubgraph G ∅ = ⊥ := by
  ext u v; simp
@[simp, grind =] theorem spanSubgraph_adjSet (G : Graphing J) :
    spanSubgraph G G.graph.adjSet = G.graph := by
  ext u v; simp only [spanSubgraph_adj, SimpleGraph.mem_adjSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩
@[simp, grind =] theorem spanSubgraph_univ (G : Graphing J) :
    spanSubgraph G Set.univ = G.graph := by ext u v; simp
@[simp, grind =] theorem spanSubgraph_inter_adjSet (G : Graphing J) (X : Set (J × J)) :
    spanSubgraph G (X ∩ G.graph.adjSet) = spanSubgraph G X := by
  ext u v; simp only [spanSubgraph_adj, Set.mem_inter_iff, SimpleGraph.mem_adjSet]
  exact ⟨fun ⟨hadj, h⟩ ↦ ⟨hadj, h.imp And.left And.left⟩,
    fun ⟨hadj, h⟩ ↦ ⟨hadj, h.imp (fun h1 ↦ ⟨h1, hadj⟩) (fun h2 ↦ ⟨h2, hadj.symm⟩)⟩⟩
@[simp, grind =] theorem spanSubgraph_union (G : Graphing J) (X Y : Set (J × J)) :
    spanSubgraph G (X ∪ Y) = spanSubgraph G X ⊔ spanSubgraph G Y := by
  ext u v; simp only [spanSubgraph_adj, Set.mem_union, SimpleGraph.sup_adj]; tauto

/-- On a symmetric Borel edge set `hX : G.IsBorelEdgeSet X`, `G.spanSubgraph X` coincides with
`G.edgeSubgraph X hX`. -/
theorem spanSubgraph_eq_edgeSubgraph (G : Graphing J) {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : spanSubgraph G X = G.edgeSubgraph X hX := by
  ext u v; simp only [spanSubgraph_adj, Graphing.edgeSubgraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun hvu ↦ hX.symm hvu,
    fun huv ↦ ⟨hX.subset_adjSet huv, Or.inl huv⟩⟩

/-- Partition `𝒫^X` of `J` into the connected components of `G.spanSubgraph X`. -/
def compPartition (G : Graphing J) (X : Set (J × J)) : Setoid J :=
  (spanSubgraph G X).reachableSetoid

theorem compPartition_def (G : Graphing J) (X : Set (J × J)) :
    compPartition G X = (spanSubgraph G X).reachableSetoid := rfl
@[simp, grind =] theorem compPartition_empty (G : Graphing J) : compPartition G ∅ = ⊥ := by
  rw [compPartition_def, spanSubgraph_empty, reachableSetoid_bot]
@[simp, grind =] theorem compPartition_adjSet (G : Graphing J) :
    compPartition G G.graph.adjSet = G.graph.reachableSetoid := by
  rw [compPartition_def, spanSubgraph_adjSet]
@[simp, grind =] theorem compPartition_univ (G : Graphing J) :
    compPartition G Set.univ = G.graph.reachableSetoid := by
  rw [compPartition_def, spanSubgraph_univ]
@[simp, grind =] theorem compPartition_inter_adjSet (G : Graphing J) (X : Set (J × J)) :
    compPartition G (X ∩ G.graph.adjSet) = compPartition G X := by
  rw [compPartition_def, spanSubgraph_inter_adjSet, ← compPartition_def]
/-- Monotonicity of `G.compPartition` under edge-set inclusion: enlarging `X` coarsens `𝒫^X`. -/
theorem compPartition_mono (G : Graphing J) {X Y : Set (J × J)} (hXY : X ⊆ Y) :
    compPartition G X ≤ compPartition G Y :=
  reachableSetoid_mono (spanSubgraph_mono G hXY)
@[simp, grind =] theorem compPartition_union (G : Graphing J) (X Y : Set (J × J)) :
    compPartition G (X ∪ Y) = compPartition G X ⊔ compPartition G Y := by
  rw [compPartition_def, spanSubgraph_union, reachableSetoid_sup, ← compPartition_def,
    ← compPartition_def]

/-- Normalized cycle matroid rank `ρ_G(X) = 1 - ψ(𝒫^X)` of an edge set `X ⊆ J × J` in a graphing
`G` (`EQ:PSI-GRAPHING`). -/
noncomputable def matroidRank (G : Graphing J) (X : Set (J × J)) : ℝ :=
  1 - psi G.measure (compPartition G X)

theorem matroidRank_def (G : Graphing J) (X : Set (J × J)) :
    matroidRank G X = 1 - psi G.measure (compPartition G X) := rfl
/-- Explicit integral formula `ρ_G(X) = 1 - ∫ u, |(𝒫^X)_u|⁻¹ dλ(u)` (`EQ:PSI-GRAPHING`). -/
theorem matroidRank_eq_integral (G : Graphing J) (X : Set (J × J)) :
    matroidRank G X = 1 - ∫ u, invClassCard (compPartition G X) u ∂G.measure := rfl
/-- The cycle matroid rank `G.matroidRank X` is always nonnegative. -/
theorem matroidRank_nonneg (G : Graphing J) (X : Set (J × J)) : 0 ≤ matroidRank G X := by
  rw [matroidRank_def, sub_nonneg]; exact psi_le_one G.measure (compPartition G X)
/-- The cycle matroid rank `G.matroidRank X` is always at most `1`. -/
theorem matroidRank_le_one (G : Graphing J) (X : Set (J × J)) : matroidRank G X ≤ 1 := by
  rw [matroidRank_def, sub_le_self_iff]; exact psi_nonneg G.measure (compPartition G X)
@[simp, grind =] theorem matroidRank_empty (G : Graphing J) : matroidRank G ∅ = 0 := by
  rw [matroidRank_def, compPartition_empty, psi_bot, sub_self]
@[simp, grind =] theorem matroidRank_adjSet (G : Graphing J) :
    matroidRank G G.graph.adjSet = totalRank G := by
  rw [matroidRank_def, compPartition_adjSet, psi_def, totalRank_def]; rfl
@[simp, grind =] theorem matroidRank_univ (G : Graphing J) :
    matroidRank G Set.univ = totalRank G := by
  rw [matroidRank_def, compPartition_univ, psi_def, totalRank_def]; rfl
@[simp, grind =] theorem matroidRank_inter_adjSet (G : Graphing J) (X : Set (J × J)) :
    matroidRank G (X ∩ G.graph.adjSet) = matroidRank G X := by
  rw [matroidRank_def, compPartition_inter_adjSet, ← matroidRank_def]

end RankDef

section SubgraphingAndFiniteRank

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- For a symmetric Borel edge set `hX : G.IsBorelEdgeSet X`, `G.compPartition X` is the
connected-component partition of `G.subgraphing X hX`. -/
theorem compPartition_eq_subgraphing (G : Graphing J) {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) :
    compPartition G X = (G.subgraphing X hX).graph.reachableSetoid := by
  rw [compPartition_def, spanSubgraph_eq_edgeSubgraph G hX, Graphing.subgraphing_graph]

/-- For a symmetric Borel edge set `hX : G.IsBorelEdgeSet X` on a standard Borel space,
`G.compPartition X` is a Borel partition. -/
theorem isBorelPartition_compPartition (G : Graphing J) {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : IsBorelPartition (compPartition G X) := by
  rw [compPartition_eq_subgraphing G hX]
  exact isBorelPartition_reachableSetoid (G.subgraphing X hX)

/-- For a symmetric Borel edge set `hX : G.IsBorelEdgeSet X` on a standard Borel space,
`G.compPartition X` has the re-randomizing property with respect to `G.measure`. -/
theorem hasRerandomizingProperty_compPartition (G : Graphing J) {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : HasRerandomizingProperty (compPartition G X) G.measure := by
  rw [compPartition_eq_subgraphing G hX, ← G.subgraphing_measure X hX]
  exact hasRerandomizingProperty_reachableSetoid (G.subgraphing X hX)

/-- For a symmetric Borel edge set `hX : G.IsBorelEdgeSet X`, `G.matroidRank X` coincides with the
total rank `(G.subgraphing X hX).totalRank`. -/
theorem matroidRank_eq_subgraphing_totalRank (G : Graphing J) {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : matroidRank G X = totalRank (G.subgraphing X hX) := by
  rw [matroidRank_def, compPartition_eq_subgraphing G hX, psi_def, totalRank_def,
    Graphing.subgraphing_measure]
  rfl

/-- Intrinsicness of `matroidRank` (`EQ:PSI-GRAPHING`): if `H = G.subgraphing F hF` is a
subgraphing of `G` and `X ⊆ F`, then `H.matroidRank X = G.matroidRank X`. -/
theorem subgraphing_matroidRank_eq (G : Graphing J) {F : Set (J × J)}
    (hF : G.IsBorelEdgeSet F) {X : Set (J × J)} (hXF : X ⊆ F) :
    matroidRank (G.subgraphing F hF) X = matroidRank G X := by
  have hsub : spanSubgraph (G.subgraphing F hF) X = spanSubgraph G X := by
    ext u v
    simp only [spanSubgraph_adj, Graphing.subgraphing_graph, Graphing.edgeSubgraph_adj]
    refine ⟨fun ⟨huvF, h⟩ ↦ ⟨hF.subset_adjSet huvF, h⟩, fun ⟨_, h⟩ ↦ ⟨?_, h⟩⟩
    exact h.elim (fun huv ↦ hXF huv) (fun hvu ↦ hF.symm (hXF hvu))
  rw [matroidRank_def, matroidRank_def, compPartition_def, compPartition_def, hsub,
    Graphing.subgraphing_measure]

end SubgraphingAndFiniteRank

section FiniteGraphRank

variable {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- On a uniform finite graphing `Graphing.ofFiniteGraph H`, `matroidRank X` equals the normalized
total rank `((Graphing.ofFiniteGraph H).spanSubgraph X).finiteTotalRank` (`EQ:RHO-EXPECT`). -/
theorem ofFiniteGraph_matroidRank_eq_finiteTotalRank (H : SimpleGraph V) (X : Set (V × V)) :
    matroidRank (Graphing.ofFiniteGraph H) X =
      finiteTotalRank (spanSubgraph (Graphing.ofFiniteGraph H) X) := by
  rw [finiteTotalRank_eq_one_sub_components (spanSubgraph (Graphing.ofFiniteGraph H) X),
    matroidRank_def, Graphing.ofFiniteGraph_measure, compPartition_def, psi_finite_uniform]
  rfl

/-- Component-counting formula on a uniform finite graphing (`EQ:RHO-EXPECT`):
`(ofFiniteGraph H).matroidRank X = 1 - c(V, X) / |V|`. -/
theorem ofFiniteGraph_matroidRank_eq_one_sub_components (H : SimpleGraph V) (X : Set (V × V)) :
    matroidRank (Graphing.ofFiniteGraph H) X =
      1 - (Nat.card (spanSubgraph (Graphing.ofFiniteGraph H) X).ConnectedComponent : ℝ) /
        (Fintype.card V : ℝ) := by
  rw [ofFiniteGraph_matroidRank_eq_finiteTotalRank,
    finiteTotalRank_eq_one_sub_components]

end FiniteGraphRank

/-! ### Edge-measure sandwich bounds (`LEM:RHO-ETA`) -/

section RankBounds

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- Unnormalized edge-measure sandwich bounds for `matroidRank` (`LEM:RHO-ETA`): for a graphing `G`
of degree at most `D` and any symmetric Borel edge set `hX : G.IsBorelEdgeSet X`,
`(G.unnormEdgeMeasure X).toReal / (1 + D) ≤ G.matroidRank X ≤ (G.unnormEdgeMeasure X).toReal`. -/
theorem matroidRank_bounds_unnorm (G : Graphing J) {D : ℕ} (hD : G.graph.HasBoundedDegree D)
    {X : Set (J × J)} (hX : G.IsBorelEdgeSet X) :
    (G.unnormEdgeMeasure X).toReal / (1 + (D : ℝ)) ≤ matroidRank G X ∧
      matroidRank G X ≤ (G.unnormEdgeMeasure X).toReal := by
  let P := compPartition G X
  have hP : IsBorelPartition P := isBorelPartition_compPartition G hX
  have hint_one_sub : Integrable (fun u : J ↦ 1 - invClassCard P u) G.measure :=
    (integrable_const 1).sub hP.integrable_invClassCard
  have hint_deg : Integrable (fun u : J ↦ (degEdge X u : ℝ)) G.measure :=
    G.integrable_degEdge hX.measurableSet hX.subset_adjSet
  have hrank_eq : matroidRank G X = ∫ u, (1 - invClassCard P u) ∂G.measure := by
    rw [integral_sub (integrable_const 1) hP.integrable_invClassCard, integral_const]
    simp [matroidRank_def, psi_def, P]
  have hunnorm_eq : (G.unnormEdgeMeasure X).toReal = ∫ u, (degEdge X u : ℝ) ∂G.measure :=
    G.unnormEdgeMeasure_toReal_eq_integral_degEdge hX.measurableSet hX.subset_adjSet
  have hnb_eq : ∀ u : J, (spanSubgraph G X).neighborSet u = Descriptive.verticalSection X u :=
    fun u ↦ by rw [spanSubgraph_eq_edgeSubgraph G hX]; rfl
  have hpt_low : ∀ u : J,
      (degEdge X u : ℝ) / (1 + (D : ℝ)) ≤ 1 - invClassCard P u := fun u ↦ by
    have hd_le : degEdge X u ≤ D :=
      (degEdge_le_of_subset hX.subset_adjSet (G.finite_neighborSet u)).trans
        (hD.ncard_neighborSet_le u)
    have hD1_pos : (0 : ℝ) < 1 + (D : ℝ) := by positivity
    by_cases hfin : (equivClass P u).Finite
    · have hfin_sec : (Descriptive.verticalSection X u).Finite :=
        (G.finite_neighborSet u).subset fun _ hz ↦ hX.subset_adjSet hz
      have hu_not : u ∉ Descriptive.verticalSection X u := fun huu ↦
        G.graph.loopless.irrefl u (hX.subset_adjSet huu)
      have hsub : insert u (Descriptive.verticalSection X u) ⊆ equivClass P u := by
        rintro z (rfl | hz)
        · exact self_mem_equivClass P _
        · have hadj : (spanSubgraph G X).Adj u z := by
            rw [spanSubgraph_eq_edgeSubgraph G hX, Graphing.edgeSubgraph_adj]; exact hz
          exact hadj.reachable
      have hcard_ge : degEdge X u + 1 ≤ (equivClass P u).ncard := by
        rw [degEdge_def, ← Set.ncard_insert_of_notMem hu_not hfin_sec]
        exact Set.ncard_le_ncard hsub hfin
      have hd1_pos : (0 : ℝ) < 1 + (degEdge X u : ℝ) := by positivity
      have hinv_le : invClassCard P u ≤ (1 + (degEdge X u : ℝ))⁻¹ := by
        rw [invClassCard_of_finite hfin]
        exact inv_anti₀ hd1_pos (by exact_mod_cast (by omega : 1 + degEdge X u ≤ _))
      have heq_div : 1 - (1 + (degEdge X u : ℝ))⁻¹ =
          (degEdge X u : ℝ) / (1 + (degEdge X u : ℝ)) := by field_simp; ring
      have hdiv_le : (degEdge X u : ℝ) / (1 + (D : ℝ)) ≤
          (degEdge X u : ℝ) / (1 + (degEdge X u : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd1_pos
          (by linarith [show (degEdge X u : ℝ) ≤ D from Nat.cast_le.mpr hd_le])
      linarith
    · rw [invClassCard_of_infinite hfin, sub_zero]
      exact div_le_one_of_le₀
        (by linarith [show (degEdge X u : ℝ) ≤ D from Nat.cast_le.mpr hd_le]) hD1_pos.le
  have hpt_high : ∀ u : J, 1 - invClassCard P u ≤ (degEdge X u : ℝ) := fun u ↦ by
    by_cases hd0 : degEdge X u = 0
    · have hfin_sec : (Descriptive.verticalSection X u).Finite :=
        (G.finite_neighborSet u).subset fun _ hz ↦ hX.subset_adjSet hz
      have hemp : (spanSubgraph G X).neighborSet u = ∅ := by
        rw [hnb_eq u]; exact (Set.ncard_eq_zero hfin_sec).mp hd0
      have hsing : equivClass P u = {u} :=
        equivClass_reachableSetoid_singleton_of_neighborSet_empty hemp
      rw [invClassCard_eq_one_iff.mpr hsing, hd0, Nat.cast_zero, sub_self]
    · have hd1 : (1 : ℝ) ≤ degEdge X u := by exact_mod_cast Nat.pos_of_ne_zero hd0
      linarith [invClassCard_nonneg P u]
  rw [hrank_eq, hunnorm_eq]
  refine ⟨?_, integral_mono hint_one_sub hint_deg hpt_high⟩
  rw [← integral_div]
  exact integral_mono (hint_deg.div_const _) hint_one_sub hpt_low

/-- **Lovász Lemma (`LEM:RHO-ETA`)**: for a graphing `G` on a standard Borel space with vertex
degrees bounded by `D` and every symmetric Borel edge set `hX : G.IsBorelEdgeSet X`,
`(G.averageDegree / (1 + D)) * (G.edgeMeasure X).toReal ≤ G.matroidRank X ≤
  G.averageDegree * (G.edgeMeasure X).toReal`. -/
theorem matroidRank_bounds (G : Graphing J) {D : ℕ} (hD : G.graph.HasBoundedDegree D)
    {X : Set (J × J)} (hX : G.IsBorelEdgeSet X) :
    G.averageDegree / (1 + (D : ℝ)) * (G.edgeMeasure X).toReal ≤ matroidRank G X ∧
      matroidRank G X ≤ G.averageDegree * (G.edgeMeasure X).toReal := by
  have hb := matroidRank_bounds_unnorm G hD hX
  rw [← G.averageDegree_mul_edgeMeasure_toReal X] at hb
  rwa [div_mul_eq_mul_div]

/-- Generalization of `matroidRank_bounds` (`LEM:RHO-ETA`) to arbitrary swap-invariant measurable
subsets `X ⊆ J × J` (not necessarily contained in `G.graph.adjSet`). -/
theorem matroidRank_bounds_of_symm (G : Graphing J) {D : ℕ} (hD : G.graph.HasBoundedDegree D)
    {X : Set (J × J)} (hXm : MeasurableSet X) (hXsymm : Prod.swap ⁻¹' X = X) :
    G.averageDegree / (1 + (D : ℝ)) * (G.edgeMeasure X).toReal ≤ matroidRank G X ∧
      matroidRank G X ≤ G.averageDegree * (G.edgeMeasure X).toReal := by
  have hXE : G.IsBorelEdgeSet (X ∩ G.graph.adjSet) :=
    ⟨hXm.inter G.isBorelGraph.measurableSet_adjSet, Set.inter_subset_right,
      by rw [Set.preimage_inter, hXsymm, G.isBorelEdgeSet_adjSet.preimage_swap]⟩
  have hunnorm : G.unnormEdgeMeasure (X ∩ G.graph.adjSet) = G.unnormEdgeMeasure X := by
    rw [G.unnormEdgeMeasure_apply hXE.measurableSet, G.unnormEdgeMeasure_apply hXm,
      Set.inter_assoc, Set.inter_self]
  have hedge : G.edgeMeasure (X ∩ G.graph.adjSet) = G.edgeMeasure X := by
    rw [Graphing.edgeMeasure_def]; split_ifs with h0
    · rfl
    · simp only [smul_apply, hunnorm]
  simpa only [matroidRank_inter_adjSet G X, hedge] using matroidRank_bounds G hD hXE

/-- Coarse upper bound `G.matroidRank X ≤ D * (G.edgeMeasure X).toReal` under a degree bound `D`. -/
theorem matroidRank_le_degree_mul_edgeMeasure (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) {X : Set (J × J)} (hX : G.IsBorelEdgeSet X) :
    matroidRank G X ≤ (D : ℝ) * (G.edgeMeasure X).toReal :=
  (matroidRank_bounds G hD hX).2.trans
    (mul_le_mul_of_nonneg_right (G.averageDegree_le_of_hasBoundedDegree hD) ENNReal.toReal_nonneg)

end RankBounds

/-! ### Smoothness predicates, supermodularity of `ψ(𝒫^X)`, and submodularity of `ρ_G` -/

section RegularityPredicates

variable {J : Type*} [MeasurableSpace J]

/-- A set function `φ : Set (J × J) → ℝ` on the symmetric Borel edge sets of `G` is **strongly
bounded** if there exists a finite measure `α` on `J × J` dominating `φ` on every symmetric Borel
edge set of `G`. -/
def IsStronglyBounded (G : Graphing J) (φ : Set (J × J) → ℝ) : Prop :=
  ∃ α : Measure (J × J), IsFiniteMeasure α ∧
    ∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → φ X ≤ (α X).toReal
theorem isStronglyBounded_def (G : Graphing J) (φ : Set (J × J) → ℝ) :
    IsStronglyBounded G φ =
      (∃ α : Measure (J × J), IsFiniteMeasure α ∧
        ∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → φ X ≤ (α X).toReal) := rfl
@[simp, grind =] theorem isStronglyBounded_iff {G : Graphing J} {φ : Set (J × J) → ℝ} :
    IsStronglyBounded G φ ↔
      ∃ α : Measure (J × J), IsFiniteMeasure α ∧
        ∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → φ X ≤ (α X).toReal := Iff.rfl

/-- A set function `φ : Set (J × J) → ℝ` on the symmetric Borel edge sets of `G` is **continuous
from above** if `φ (A n) → φ (⋂ n, A n)` along every antitone sequence `A` of symmetric Borel edge
sets of `G`. -/
def IsContinuousFromAbove (G : Graphing J) (φ : Set (J × J) → ℝ) : Prop :=
  ∀ ⦃A : ℕ → Set (J × J)⦄, (∀ n, G.IsBorelEdgeSet (A n)) → Antitone A →
    Tendsto (fun n ↦ φ (A n)) atTop (nhds (φ (⋂ n, A n)))
theorem isContinuousFromAbove_def (G : Graphing J) (φ : Set (J × J) → ℝ) :
    IsContinuousFromAbove G φ =
      (∀ ⦃A : ℕ → Set (J × J)⦄, (∀ n, G.IsBorelEdgeSet (A n)) → Antitone A →
        Tendsto (fun n ↦ φ (A n)) atTop (nhds (φ (⋂ n, A n)))) := rfl
@[simp, grind =] theorem isContinuousFromAbove_iff {G : Graphing J} {φ : Set (J × J) → ℝ} :
    IsContinuousFromAbove G φ ↔
      ∀ ⦃A : ℕ → Set (J × J)⦄, (∀ n, G.IsBorelEdgeSet (A n)) → Antitone A →
        Tendsto (fun n ↦ φ (A n)) atTop (nhds (φ (⋂ n, A n))) := Iff.rfl

/-- A set function `φ : Set (J × J) → ℝ` on the symmetric Borel edge sets of `G` is **absolutely
continuous** with respect to a measure `μ : Measure (J × J)` if for every `ε > 0` there exists
`δ > 0` such that `|φ S| < ε` for every symmetric Borel edge set `S` of `G` with
`μ S < ENNReal.ofReal δ`. -/
def IsAbsolutelyContinuousEdge (G : Graphing J) (φ : Set (J × J) → ℝ)
    (μ : Measure (J × J)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃S : Set (J × J)⦄,
    G.IsBorelEdgeSet S → μ S < ENNReal.ofReal δ → |φ S| < ε
theorem isAbsolutelyContinuousEdge_def (G : Graphing J) (φ : Set (J × J) → ℝ)
    (μ : Measure (J × J)) :
    IsAbsolutelyContinuousEdge G φ μ =
      (∀ ε > 0, ∃ δ > 0, ∀ ⦃S : Set (J × J)⦄,
        G.IsBorelEdgeSet S → μ S < ENNReal.ofReal δ → |φ S| < ε) := rfl
@[simp, grind =] theorem isAbsolutelyContinuousEdge_iff {G : Graphing J} {φ : Set (J × J) → ℝ}
    {μ : Measure (J × J)} :
    IsAbsolutelyContinuousEdge G φ μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃S : Set (J × J)⦄,
        G.IsBorelEdgeSet S → μ S < ENNReal.ofReal δ → |φ S| < ε := Iff.rfl

/-- For any finite measure `μ` on `J × J`, `G.IsAbsolutelyContinuousEdge φ μ` is equivalent to the
real-valued `(μ S).toReal < δ` formulation. -/
theorem isAbsolutelyContinuousEdge_iff_toReal (G : Graphing J) (φ : Set (J × J) → ℝ)
    (μ : Measure (J × J)) [IsFiniteMeasure μ] :
    IsAbsolutelyContinuousEdge G φ μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃S : Set (J × J)⦄,
        G.IsBorelEdgeSet S → (μ S).toReal < δ → |φ S| < ε := by
  rw [isAbsolutelyContinuousEdge_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun hδ ↦ ?_
  refine forall₂_congr fun S _ ↦ imp_congr_left ?_
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top μ S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le]

end RegularityPredicates

section SupermodularityAndSmoothness

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- Supermodularity of `X ↦ ψ(𝒫^X)` on symmetric Borel edge sets of a graphing (`EQ:GR-SUPER`):
`ψ(𝒫^X) + ψ(𝒫^Y) ≤ ψ(𝒫^{X ∩ Y}) + ψ(𝒫^{X ∪ Y})`. -/
theorem psi_compPartition_supermod (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) :
    psi G.measure (compPartition G X) + psi G.measure (compPartition G Y) ≤
      psi G.measure (compPartition G (X ∩ Y)) +
        psi G.measure (compPartition G (X ∪ Y)) := by
  rw [compPartition_union G X Y]
  exact psi_supermod (isBorelPartition_compPartition G hX)
    (isBorelPartition_compPartition G hY) (isBorelPartition_compPartition G (hX.inter hY))
    (hasRerandomizingProperty_compPartition G hX)
    (hasRerandomizingProperty_compPartition G hY)
    (compPartition_mono G Set.inter_subset_left) (compPartition_mono G Set.inter_subset_right)

/-- Monotonicity of `G.matroidRank` on symmetric Borel edge sets (`COR:PSI-SUPERMOD`). -/
theorem matroidRank_mono (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) (hXY : X ⊆ Y) :
    matroidRank G X ≤ matroidRank G Y := by
  rw [matroidRank_def, matroidRank_def]
  linarith [psi_anti (π := G.measure) (compPartition_mono G hXY)
    (isBorelPartition_compPartition G hX) (isBorelPartition_compPartition G hY)]

/-- Submodularity of `G.matroidRank` on symmetric Borel edge sets (`COR:PSI-SUPERMOD`):
`ρ_G(X ∪ Y) + ρ_G(X ∩ Y) ≤ ρ_G(X) + ρ_G(Y)`. -/
theorem matroidRank_submod (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) :
    matroidRank G (X ∪ Y) + matroidRank G (X ∩ Y) ≤ matroidRank G X + matroidRank G Y := by
  simp only [matroidRank_def]
  linarith [psi_compPartition_supermod G hX hY]

/-- Subadditivity of `G.matroidRank` on symmetric Borel edge sets:
`ρ_G(X ∪ Y) ≤ ρ_G(X) + ρ_G(Y)`. -/
theorem matroidRank_subadd (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) :
    matroidRank G (X ∪ Y) ≤ matroidRank G X + matroidRank G Y := by
  linarith [matroidRank_submod G hX hY, matroidRank_nonneg G (X ∩ Y)]

/-- Set-difference subadditivity `ρ_G(X) - ρ_G(Y) ≤ ρ_G(X \ Y)` on symmetric Borel edge sets. -/
theorem matroidRank_diff_le (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) :
    matroidRank G X - matroidRank G Y ≤ matroidRank G (X \ Y) := by
  have hsub_union : X ⊆ Y ∪ (X \ Y) :=
    fun p hp ↦ (Classical.em (p ∈ Y)).imp id fun hpY ↦ ⟨hp, hpY⟩
  have hmono := matroidRank_mono G hX (hY.union (hX.sdiff hY)) hsub_union
  have hsub := matroidRank_subadd G hY (hX.sdiff hY)
  linarith

/-- `G.matroidRank` is strongly bounded on symmetric Borel edge sets (`COR:PSI-SUPERMOD`), witnessed
by `G.unnormEdgeMeasure`. -/
theorem isStronglyBounded_matroidRank (G : Graphing J) :
    IsStronglyBounded G (matroidRank G) := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  exact ⟨G.unnormEdgeMeasure, inferInstance, fun _ hX ↦ (matroidRank_bounds_unnorm G hD hX).2⟩

/-- `G.matroidRank` is continuous from above on symmetric Borel edge sets (`COR:PSI-SUPERMOD`). -/
theorem isContinuousFromAbove_matroidRank (G : Graphing J) :
    IsContinuousFromAbove G (matroidRank G) := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  intro A hA hanti
  let A_inf : Set (J × J) := ⋂ n, A n
  have hA_inf : G.IsBorelEdgeSet A_inf := G.isBorelEdgeSet_iInter hA
  let B : ℕ → Set (J × J) := fun n ↦ A n \ A_inf
  have hB_meas : ∀ n, NullMeasurableSet (B n) G.unnormEdgeMeasure := fun n ↦
    ((hA n).sdiff hA_inf).measurableSet.nullMeasurableSet
  have hB_anti : Antitone B := fun _ _ hmn _ hp ↦ ⟨hanti hmn hp.1, hp.2⟩
  have hB_inter : (⋂ n, B n) = ∅ := by
    ext p
    simp only [B, Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ (h 0).2 (Set.mem_iInter.mpr fun n ↦ (h n).1)
  have htend_meas : Tendsto (fun n ↦ G.unnormEdgeMeasure (B n)) atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hB_inter, measure_empty] using ht
  have htend_real : Tendsto (fun n ↦ (G.unnormEdgeMeasure (B n)).toReal) atTop (nhds 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have hlow : ∀ n, matroidRank G A_inf ≤ matroidRank G (A n) := fun n ↦
    matroidRank_mono G hA_inf (hA n) (Set.iInter_subset A n)
  have hhigh : ∀ n, matroidRank G (A n) ≤
      matroidRank G A_inf + (G.unnormEdgeMeasure (B n)).toReal := fun n ↦ by
    have hd := matroidRank_diff_le G (hA n) hA_inf
    have hb := (matroidRank_bounds_unnorm G hD ((hA n).sdiff hA_inf)).2
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hhigh
  simpa only [add_zero] using tendsto_const_nhds.add htend_real

/-- `G.matroidRank` is absolutely continuous with respect to `G.edgeMeasure` (`COR:PSI-SUPERMOD`).
-/
theorem isAbsolutelyContinuousEdge_matroidRank (G : Graphing J) :
    IsAbsolutelyContinuousEdge G (matroidRank G) G.edgeMeasure := by
  rw [isAbsolutelyContinuousEdge_iff_toReal G (matroidRank G) G.edgeMeasure]
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  intro ε hε
  have hd_pos : 0 < G.averageDegree + 1 := by linarith [G.averageDegree_nonneg]
  refine ⟨ε / (G.averageDegree + 1), div_pos hε hd_pos, fun S hS hlt ↦ ?_⟩
  rw [abs_of_nonneg (matroidRank_nonneg G S)]
  calc matroidRank G S
      ≤ G.averageDegree * (G.edgeMeasure S).toReal := (matroidRank_bounds G hD hS).2
    _ ≤ (G.averageDegree + 1) * (G.edgeMeasure S).toReal :=
        mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ < (G.averageDegree + 1) * (ε / (G.averageDegree + 1)) :=
        mul_lt_mul_of_pos_left hlt hd_pos
    _ = ε := mul_div_cancel₀ ε hd_pos.ne'

/-- **Lovász Theorem (`COR:PSI-SUPERMOD`)**: on the symmetric Borel edge sets of a graphing `G` on
a standard Borel space, `G.matroidRank` is monotone, submodular, strongly bounded, continuous from
above, and absolutely continuous with respect to `G.edgeMeasure`. -/
theorem matroidRank_properties (G : Graphing J) :
    (∀ ⦃X Y : Set (J × J)⦄, G.IsBorelEdgeSet X → G.IsBorelEdgeSet Y → X ⊆ Y →
      matroidRank G X ≤ matroidRank G Y) ∧
    (∀ ⦃X Y : Set (J × J)⦄, G.IsBorelEdgeSet X → G.IsBorelEdgeSet Y →
      matroidRank G (X ∪ Y) + matroidRank G (X ∩ Y) ≤ matroidRank G X + matroidRank G Y) ∧
    IsStronglyBounded G (matroidRank G) ∧
    IsContinuousFromAbove G (matroidRank G) ∧
    IsAbsolutelyContinuousEdge G (matroidRank G) G.edgeMeasure :=
  ⟨fun _ _ hX hY hXY ↦ matroidRank_mono G hX hY hXY,
    fun _ _ hX hY ↦ matroidRank_submod G hX hY,
    isStronglyBounded_matroidRank G,
    isContinuousFromAbove_matroidRank G,
    isAbsolutelyContinuousEdge_matroidRank G⟩

end SupermodularityAndSmoothness

/-! ### Concrete evaluations and strict submodularity / forest additivity witnesses -/

section Witnesses

/-- Complete `3`-vertex graphing `K₃` on `Fin 3` with the uniform vertex measure. -/
noncomputable def completeThreeGraphing : Graphing (Fin 3) :=
  Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 3))
theorem completeThreeGraphing_def :
    completeThreeGraphing = Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 3)) := rfl

/-- First `2`-edge spanning tree `{0—1, 1—2}` of `K₃`. -/
def treeOneK3 : Set (Fin 3 × Fin 3) := Graphing.pathThreeGraph.adjSet
theorem treeOneK3_def : treeOneK3 = Graphing.pathThreeGraph.adjSet := rfl

/-- Second `2`-edge spanning tree `{1—2, 2—0}` of `K₃`. -/
def treeTwoK3 : Set (Fin 3 × Fin 3) :=
  {p : Fin 3 × Fin 3 |
    (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 2)}
theorem treeTwoK3_def :
    treeTwoK3 =
      {p : Fin 3 × Fin 3 |
        (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
          (p.1 = 2 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 2)} := rfl

private lemma isBorelEdgeSet_treeOneK3 : completeThreeGraphing.IsBorelEdgeSet treeOneK3 := by
  refine ⟨(Set.toFinite _).measurableSet, ?_, ?_⟩
  · rintro ⟨i, j⟩ hij
    simp only [completeThreeGraphing_def, Graphing.ofFiniteGraph_graph, SimpleGraph.mem_adjSet,
      SimpleGraph.top_adj]
    exact Graphing.pathThreeGraph.ne_of_adj hij
  · ext ⟨i, j⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, treeOneK3_def, SimpleGraph.mem_adjSet]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩

private lemma isBorelEdgeSet_treeTwoK3 : completeThreeGraphing.IsBorelEdgeSet treeTwoK3 :=
  ⟨(Set.toFinite _).measurableSet,
    by rintro ⟨i, j⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
         simp [completeThreeGraphing_def],
    by ext ⟨i, j⟩; simp [treeTwoK3_def]; tauto⟩

private lemma card_connectedComponent_single_edge {H : SimpleGraph (Fin 3)}
    {a b c : Fin 3} (hab : H.Adj a b) (hiso : ∀ v : Fin 3, ¬ H.Adj c v)
    (hcover : ∀ v : Fin 3, v = c ∨ v = a ∨ v = b) :
    Nat.card H.ConnectedComponent = 2 := by
  have hnot_reach : ¬ H.Reachable c a := by
    rintro ⟨p⟩; cases p with
    | nil => exact hiso b hab
    | @cons _ w _ hadj _ => exact hiso w hadj
  let f : Bool → H.ConnectedComponent := fun b' ↦
    if b' then H.connectedComponentMk a else H.connectedComponentMk c
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, ConnectedComponent.ind fun v ↦ ?_⟩
    · cases x <;> cases y
      · rfl
      · exact False.elim (hnot_reach (ConnectedComponent.eq.mp hxy))
      · exact False.elim (hnot_reach (ConnectedComponent.eq.mp hxy.symm))
      · rfl
    · rcases hcover v with rfl | rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
      · exact ⟨true, ConnectedComponent.eq.mpr hab.reachable⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Strict submodularity witness on `K₃`: the two `2`-edge spanning trees `treeOneK3` and
`treeTwoK3` of `completeThreeGraphing` each have rank `2 / 3`, their union (`K₃`) has rank `2 / 3`,
and their single-edge intersection has rank `1 / 3`, so
`ρ(X ∪ Y) + ρ(X ∩ Y) = 1 < 4 / 3 = ρ(X) + ρ(Y)`. -/
theorem strict_submod_matroidRank_completeThreeGraphing :
    completeThreeGraphing.IsBorelEdgeSet treeOneK3 ∧
    completeThreeGraphing.IsBorelEdgeSet treeTwoK3 ∧
    matroidRank completeThreeGraphing treeOneK3 = 2 / 3 ∧
    matroidRank completeThreeGraphing treeTwoK3 = 2 / 3 ∧
    matroidRank completeThreeGraphing (treeOneK3 ∪ treeTwoK3) = 2 / 3 ∧
    matroidRank completeThreeGraphing (treeOneK3 ∩ treeTwoK3) = 1 / 3 ∧
    matroidRank completeThreeGraphing (treeOneK3 ∪ treeTwoK3) +
        matroidRank completeThreeGraphing (treeOneK3 ∩ treeTwoK3) <
      matroidRank completeThreeGraphing treeOneK3 +
        matroidRank completeThreeGraphing treeTwoK3 := by
  have hr1 : matroidRank completeThreeGraphing treeOneK3 = 2 / 3 := by
    have hsub : spanSubgraph completeThreeGraphing treeOneK3 = Graphing.pathThreeGraph := by
      ext i j; simp only [spanSubgraph_adj, completeThreeGraphing_def,
        Graphing.ofFiniteGraph_graph, SimpleGraph.top_adj, treeOneK3_def, SimpleGraph.mem_adjSet]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim id SimpleGraph.Adj.symm,
        fun h ↦ ⟨Graphing.pathThreeGraph.ne_of_adj h, Or.inl h⟩⟩
    rw [completeThreeGraphing_def, ofFiniteGraph_matroidRank_eq_finiteTotalRank,
      ← completeThreeGraphing_def, hsub, finiteTotalRank_eq_ofFiniteGraph_totalRank,
      ← pathThreeGraphing_def, totalRank_pathThreeGraphing]
  have hr2 : matroidRank completeThreeGraphing treeTwoK3 = 2 / 3 := by
    rw [completeThreeGraphing_def, ofFiniteGraph_matroidRank_eq_one_sub_components]
    let H₂ := spanSubgraph (Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 3))) treeTwoK3
    have h12 : H₂.Reachable 1 2 := ((spanSubgraph_adj _ _).mpr
      ⟨(SimpleGraph.top_adj _ _).mpr (by decide), Or.inl (Or.inl ⟨rfl, rfl⟩)⟩).reachable
    have h20 : H₂.Reachable 2 0 := ((spanSubgraph_adj _ _).mpr
      ⟨(SimpleGraph.top_adj _ _).mpr (by decide),
        Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩).reachable
    have hreach1 : ∀ v : Fin 3, H₂.Reachable 1 v := fun v ↦ by
      fin_cases v; exacts [h12.trans h20, Reachable.refl 1, h12]
    have hconn : H₂.Connected :=
      { preconnected := fun u v ↦ (hreach1 u).symm.trans (hreach1 v), nonempty := inferInstance }
    rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]; norm_num
  have hru : matroidRank completeThreeGraphing (treeOneK3 ∪ treeTwoK3) = 2 / 3 := by
    have hunion : treeOneK3 ∪ treeTwoK3 = completeThreeGraphing.graph.adjSet := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [treeOneK3_def, treeTwoK3_def, completeThreeGraphing_def]
    rw [hunion, matroidRank_adjSet, completeThreeGraphing_def,
      ← finiteTotalRank_eq_ofFiniteGraph_totalRank, finiteTotalRank_eq_one_sub_components]
    have hconn : (⊤ : SimpleGraph (Fin 3)).Connected :=
      { preconnected := fun u v ↦ if h : u = v then h ▸ Reachable.refl u
          else ((SimpleGraph.top_adj u v).mpr h).reachable, nonempty := inferInstance }
    rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]; norm_num
  have hri : matroidRank completeThreeGraphing (treeOneK3 ∩ treeTwoK3) = 1 / 3 := by
    rw [completeThreeGraphing_def, ofFiniteGraph_matroidRank_eq_one_sub_components]
    let Hᵢ := spanSubgraph (Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 3)))
      (treeOneK3 ∩ treeTwoK3)
    have hadj12 : Hᵢ.Adj 1 2 :=
      (spanSubgraph_adj _ _).mpr ⟨(SimpleGraph.top_adj _ _).mpr (by decide),
        Or.inl ⟨by simp [treeOneK3_def], Or.inl ⟨rfl, rfl⟩⟩⟩
    have hiso0 : ∀ v : Fin 3, ¬ Hᵢ.Adj 0 v := fun v ↦ by
      fin_cases v <;> simp [Hᵢ, treeOneK3_def, treeTwoK3_def]
    rw [card_connectedComponent_single_edge hadj12 hiso0 (fun v ↦ by fin_cases v <;> simp)]
    norm_num
  exact ⟨isBorelEdgeSet_treeOneK3, isBorelEdgeSet_treeTwoK3, hr1, hr2, hru, hri, by linarith⟩

/-- First edge `{0—1}` of the `3`-vertex path graphing `P₃`. -/
def edge01P3 : Set (Fin 3 × Fin 3) :=
  {p : Fin 3 × Fin 3 | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)}
theorem edge01P3_def :
    edge01P3 = {p : Fin 3 × Fin 3 | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)} := rfl

/-- Second edge `{1—2}` of the `3`-vertex path graphing `P₃`. -/
def edge12P3 : Set (Fin 3 × Fin 3) :=
  {p : Fin 3 × Fin 3 | (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1)}
theorem edge12P3_def :
    edge12P3 = {p : Fin 3 × Fin 3 | (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1)} := rfl

/-- Forest additivity witness on `P₃`: the disjoint symmetric Borel edge sets `edge01P3` and
`edge12P3` each have rank `1 / 3` in `pathThreeGraphing`, and their union has rank
`2 / 3 = 1 / 3 + 1 / 3`. -/
theorem add_matroidRank_pathThreeGraphing :
    pathThreeGraphing.IsBorelEdgeSet edge01P3 ∧
    pathThreeGraphing.IsBorelEdgeSet edge12P3 ∧
    Disjoint edge01P3 edge12P3 ∧
    matroidRank pathThreeGraphing edge01P3 = 1 / 3 ∧
    matroidRank pathThreeGraphing edge12P3 = 1 / 3 ∧
    matroidRank pathThreeGraphing (edge01P3 ∪ edge12P3) =
      matroidRank pathThreeGraphing edge01P3 + matroidRank pathThreeGraphing edge12P3 := by
  have hb01 : pathThreeGraphing.IsBorelEdgeSet edge01P3 :=
    ⟨(Set.toFinite _).measurableSet,
      by rintro ⟨i, j⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [pathThreeGraphing_def],
      by ext ⟨i, j⟩; simp [edge01P3_def]; tauto⟩
  have hb12 : pathThreeGraphing.IsBorelEdgeSet edge12P3 :=
    ⟨(Set.toFinite _).measurableSet,
      by rintro ⟨i, j⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [pathThreeGraphing_def],
      by ext ⟨i, j⟩; simp [edge12P3_def]; tauto⟩
  have hdisj : Disjoint edge01P3 edge12P3 := by
    rw [Set.disjoint_iff]
    rintro ⟨i, j⟩ ⟨h1, h2⟩
    fin_cases i <;> fin_cases j <;> simp [edge01P3_def, edge12P3_def] at h1 h2
  have hr01 : matroidRank pathThreeGraphing edge01P3 = 1 / 3 := by
    rw [pathThreeGraphing_def, ofFiniteGraph_matroidRank_eq_one_sub_components]
    let H₀₁ := spanSubgraph (Graphing.ofFiniteGraph Graphing.pathThreeGraph) edge01P3
    have hadj : H₀₁.Adj 0 1 :=
      (spanSubgraph_adj _ _).mpr ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    have hiso2 : ∀ v : Fin 3, ¬ H₀₁.Adj 2 v := fun v ↦ by fin_cases v <;> simp [H₀₁, edge01P3_def]
    rw [card_connectedComponent_single_edge hadj hiso2 (fun v ↦ by fin_cases v <;> simp)]
    norm_num
  have hr12 : matroidRank pathThreeGraphing edge12P3 = 1 / 3 := by
    rw [pathThreeGraphing_def, ofFiniteGraph_matroidRank_eq_one_sub_components]
    let H₁₂ := spanSubgraph (Graphing.ofFiniteGraph Graphing.pathThreeGraph) edge12P3
    have hadj : H₁₂.Adj 1 2 :=
      (spanSubgraph_adj _ _).mpr ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    have hiso0 : ∀ v : Fin 3, ¬ H₁₂.Adj 0 v := fun v ↦ by fin_cases v <;> simp [H₁₂, edge12P3_def]
    rw [card_connectedComponent_single_edge hadj hiso0 (fun v ↦ by fin_cases v <;> simp)]
    norm_num
  have hunion : edge01P3 ∪ edge12P3 = pathThreeGraphing.graph.adjSet := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [edge01P3_def, edge12P3_def, pathThreeGraphing_def]
  have hru : matroidRank pathThreeGraphing (edge01P3 ∪ edge12P3) = 2 / 3 := by
    rw [hunion, matroidRank_adjSet, totalRank_pathThreeGraphing]
  exact ⟨hb01, hb12, hdisj, hr01, hr12, by linarith⟩

end Witnesses

end Papers.arxiv_2311_03868
