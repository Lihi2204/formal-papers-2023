module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Graphing.MassTransport
public import Papers.arxiv_2311_03868.PartitionSupermod

import Mathlib.Probability.Moments.Variance

/-!
# Total Rank, Local Estimability, and Benjamini–Schramm Convergence

This module formalizes the limit theory of the total matroid rank of bounded-degree Borel graphings
and finite simple graphs, following Section 4.4 ("Beginnings of a limit theory") of László Lovász,
*The matroid of a graphing* (`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

1. **Inverse component cardinalities and total rank (`EQ:RK-DEF`)**:
   - Borel-partition status `Papers.arxiv_2311_03868.isBorelPartition_reachableSetoid` of
     `G.graph.reachableSetoid`.
   - `Papers.arxiv_2311_03868.invCompCard`, `Papers.arxiv_2311_03868.totalRank`, and
     `Papers.arxiv_2311_03868.finiteTotalRank`, with measurability, integrability, `[0, 1]`
     bounds, the component-counting formula
     `Papers.arxiv_2311_03868.finiteTotalRank_eq_one_sub_components` on finite graphs, and
     compatibility `Papers.arxiv_2311_03868.finiteTotalRank_eq_ofFiniteGraph_totalRank` with
     `SimpleGraph.Graphing.ofFiniteGraph`.
2. **Closed-ball approximation of inverse component cardinality**:
   - Deterministic geodesic prefix inequalities
     `Papers.arxiv_2311_03868.closedBallSet_subset_reachableComponent`,
     `Papers.arxiv_2311_03868.closedBallSet_eq_or_card_ge`, and
     `Papers.arxiv_2311_03868.invCompCard_le_inv_closedBallSet_and_le` for locally finite simple
     graphs.
   - Expected closed-`k`-ball rank approximations `Papers.arxiv_2311_03868.ballRankApprox` and
     `Papers.arxiv_2311_03868.finiteBallRankApprox`, their expansions as finite weighted sums over
     `(SimpleGraph.finite_finiteBallClassesOfDegreeLe D k).toFinset`, and uniform `(k : ℝ)⁻¹` error
     bounds against `totalRank` and `finiteTotalRank`.
3. **Local estimability (`EQ:RANK-EST`) and `THM:LOC-EST` (a)–(b)**:
   - `Papers.arxiv_2311_03868.IsLocallyEstimable`: uniform estimability of a graphing parameter
     from `N` independent random rooted `r`-ball isomorphism classes under the product measure
     `MeasureTheory.Measure.pi (fun _ : Fin N ↦ G.measure)`.
   - `Papers.arxiv_2311_03868.isLocallyEstimable_totalRank` (`THM:LOC-EST` (a)), proved via
     closed-`r`-ball truncation and Chebyshev's inequality on `MeasureTheory.Measure.pi`.
   - `Papers.arxiv_2311_03868.tendsto_finiteTotalRank_of_locallyConvergesTo` (`THM:LOC-EST` (b)):
     convergence `(H n).finiteTotalRank → G.totalRank` along any uniformly bounded-degree sequence
     locally converging to `G`.
4. **Concrete evaluations and witnesses**:
   - Exact evaluations `Papers.arxiv_2311_03868.totalRank_completeTwoGraphing` (`1 / 2`) and
     `Papers.arxiv_2311_03868.totalRank_pathThreeGraphing` (`2 / 3`), plus the limit witness
     `Papers.arxiv_2311_03868.tendsto_finiteTotalRank_completeTwo_witness`.

## Main declarations

- `Papers.arxiv_2311_03868.isBorelPartition_reachableSetoid`,
  `Papers.arxiv_2311_03868.invCompCard`,
  `Papers.arxiv_2311_03868.invCompCard_eq_setoid_invClassCard`,
  `Papers.arxiv_2311_03868.measurable_invCompCard`,
  `Papers.arxiv_2311_03868.integrable_invCompCard`,
  `Papers.arxiv_2311_03868.totalRank`, `Papers.arxiv_2311_03868.totalRank_nonneg`,
  `Papers.arxiv_2311_03868.totalRank_le_one`.
- `Papers.arxiv_2311_03868.finiteTotalRank`,
  `Papers.arxiv_2311_03868.finiteTotalRank_nonneg`,
  `Papers.arxiv_2311_03868.finiteTotalRank_le_one`,
  `Papers.arxiv_2311_03868.finiteTotalRank_eq_one_sub_components`,
  `Papers.arxiv_2311_03868.finiteTotalRank_eq_ofFiniteGraph_totalRank`.
- `Papers.arxiv_2311_03868.closedBallSet_subset_reachableComponent`,
  `Papers.arxiv_2311_03868.closedBallSet_eq_or_card_ge`,
  `Papers.arxiv_2311_03868.invCompCard_le_inv_closedBallSet_and_le`.
- `Papers.arxiv_2311_03868.ballRankApprox`,
  `Papers.arxiv_2311_03868.ballRankApprox_eq_sum_ballProb`,
  `Papers.arxiv_2311_03868.ballRankApprox_bounds`,
  `Papers.arxiv_2311_03868.finiteBallRankApprox`,
  `Papers.arxiv_2311_03868.finiteBallRankApprox_eq_sum_finiteBallProb`,
  `Papers.arxiv_2311_03868.finiteBallRankApprox_bounds`.
- `Papers.arxiv_2311_03868.IsLocallyEstimable`,
  `Papers.arxiv_2311_03868.isLocallyEstimable_totalRank`,
  `Papers.arxiv_2311_03868.tendsto_finiteTotalRank_of_locallyConvergesTo`.
- `Papers.arxiv_2311_03868.totalRank_completeTwoGraphing`,
  `Papers.arxiv_2311_03868.totalRank_pathThreeGraphing`,
  `Papers.arxiv_2311_03868.tendsto_finiteTotalRank_completeTwo_witness`.

## Source correspondence

Formalizes Section 4.4 ("Beginnings of a limit theory") of László Lovász, "The matroid of a
graphing" (`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- `EQ:RK-DEF` and `REM:GRAPHING`:
  `Papers.arxiv_2311_03868.isBorelPartition_reachableSetoid`,
  `Papers.arxiv_2311_03868.invCompCard`,
  `Papers.arxiv_2311_03868.totalRank`, `Papers.arxiv_2311_03868.finiteTotalRank`,
  `Papers.arxiv_2311_03868.finiteTotalRank_eq_one_sub_components`,
  `Papers.arxiv_2311_03868.finiteTotalRank_eq_ofFiniteGraph_totalRank`.
- `EQ:RANK-EST`: `Papers.arxiv_2311_03868.IsLocallyEstimable`.
- `THM:LOC-EST` (a): `Papers.arxiv_2311_03868.closedBallSet_subset_reachableComponent`,
  `Papers.arxiv_2311_03868.closedBallSet_eq_or_card_ge`,
  `Papers.arxiv_2311_03868.invCompCard_le_inv_closedBallSet_and_le`,
  `Papers.arxiv_2311_03868.ballRankApprox`,
  `Papers.arxiv_2311_03868.ballRankApprox_eq_sum_ballProb`,
  `Papers.arxiv_2311_03868.ballRankApprox_bounds`,
  `Papers.arxiv_2311_03868.isLocallyEstimable_totalRank`.
- `THM:LOC-EST` (b): `Papers.arxiv_2311_03868.finiteBallRankApprox`,
  `Papers.arxiv_2311_03868.finiteBallRankApprox_eq_sum_finiteBallProb`,
  `Papers.arxiv_2311_03868.finiteBallRankApprox_bounds`,
  `Papers.arxiv_2311_03868.tendsto_finiteTotalRank_of_locallyConvergesTo`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03868

/-! ### Total rank of a graphing and of a finite graph (`EQ:RK-DEF`) -/


section TotalRank

variable {J : Type*} [MeasurableSpace J]

/-- Reciprocal `(|V(G_x)| : ℝ)⁻¹` of the connected-component size of `x` in a graphing `G` when the
component is finite, and `0` when the component is infinite. -/
noncomputable def invCompCard (G : Graphing J) (x : J) : ℝ :=
  @ite _ (G.graph.reachableComponent x).Finite (Classical.propDecidable _)
    (((G.graph.reachableComponent x).ncard : ℝ)⁻¹) 0

theorem invCompCard_def (G : Graphing J) (x : J) :
    invCompCard G x =
      @ite _ (G.graph.reachableComponent x).Finite (Classical.propDecidable _)
        (((G.graph.reachableComponent x).ncard : ℝ)⁻¹) 0 := rfl

/-- `G.invCompCard` coincides with `G.graph.reachableSetoid.invClassCard` since the equivalence
classes of `G.graph.reachableSetoid` are precisely the connected components
`G.graph.reachableComponent x`. -/
theorem invCompCard_eq_setoid_invClassCard (G : Graphing J) (x : J) :
    invCompCard G x = invClassCard G.graph.reachableSetoid x := rfl

/-- `G.invCompCard x` equals `((G.graph.reachableComponent x).ncard : ℝ)⁻¹`. -/
theorem invCompCard_eq_inv_ncard (G : Graphing J) (x : J) :
    invCompCard G x = ((G.graph.reachableComponent x).ncard : ℝ)⁻¹ := by
  rw [invCompCard_def]
  by_cases hx : (G.graph.reachableComponent x).Finite
  · simp [hx]
  · simp [hx, Set.Infinite.ncard hx]

/-- Every `G.invCompCard x` is nonnegative. -/
theorem invCompCard_nonneg (G : Graphing J) (x : J) : 0 ≤ invCompCard G x :=
  invClassCard_nonneg G.graph.reachableSetoid x

/-- Every `G.invCompCard x` is at most `1`. -/
theorem invCompCard_le_one (G : Graphing J) (x : J) : invCompCard G x ≤ 1 :=
  invClassCard_le_one G.graph.reachableSetoid x

/-- Total matroid rank `1 - ∫ x, G.invCompCard x ∂G.measure` of a graphing `G` (`EQ:RK-DEF`). -/
noncomputable def totalRank (G : Graphing J) : ℝ :=
  1 - ∫ x, invCompCard G x ∂G.measure

theorem totalRank_def (G : Graphing J) :
    totalRank G = 1 - ∫ x, invCompCard G x ∂G.measure := rfl

/-- The total rank of any graphing is nonnegative. -/
theorem totalRank_nonneg (G : Graphing J) : 0 ≤ (totalRank G) := by
  rw [totalRank_def, sub_nonneg]
  by_cases hint : Integrable (invCompCard G) G.measure
  · calc ∫ x, invCompCard G x ∂G.measure
        ≤ ∫ _x, (1 : ℝ) ∂G.measure :=
          integral_mono hint (integrable_const 1) (invCompCard_le_one G)
      _ = 1 := by simp
  · rw [integral_undef hint]
    exact zero_le_one

/-- The total rank of any graphing is at most `1`. -/
theorem totalRank_le_one (G : Graphing J) : totalRank G ≤ 1 := by
  rw [totalRank_def, sub_le_self_iff]
  exact integral_nonneg (invCompCard_nonneg G)

variable [StandardBorelSpace J]

/-- On a standard Borel space, the connected-component equivalence relation
`G.graph.reachableSetoid` of a graphing `G` is a Borel partition (`Setoid.IsBorelPartition`). -/
theorem isBorelPartition_reachableSetoid (G : Graphing J) :
    IsBorelPartition G.graph.reachableSetoid := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  intro A hA
  have hsat : saturation G.graph.reachableSetoid A =
      ⋃ k : ℕ, Prod.fst '' (G.graph.distRelSet k ∩ (Set.univ ×ˢ A)) := by
    ext y
    simp only [mem_saturation_iff, Set.mem_iUnion, Set.mem_image, Prod.exists,
      Set.mem_inter_iff, SimpleGraph.mem_distRelSet, Set.mem_prod, Set.mem_univ, true_and]
    refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ?_, fun ⟨k, _, z, ⟨hyz, hzA⟩, rfl⟩ ↦ ?_⟩
    · have hlt : G.graph.edist y x < ⊤ :=
        lt_top_iff_ne_top.mpr (G.graph.edist_ne_top_iff_reachable.mpr hxy.symm)
      cases hed : G.graph.edist y x with
      | top => rw [hed] at hlt; exact (lt_irrefl _ hlt).elim
      | coe k => exact ⟨k, y, x, ⟨hed.le, hxA⟩, rfl⟩
    · exact ⟨z, hzA, (G.graph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hyz)).symm⟩
  rw [hsat]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hRk_meas : MeasurableSet (G.graph.distRelSet k ∩ (Set.univ ×ˢ A)) :=
    (G.isLocallyFiniteBorelGraph.measurableSet_edist_le_nat k).inter (MeasurableSet.univ.prod hA)
  have hRk_sec : ∀ y : J,
      (Descriptive.verticalSection (G.graph.distRelSet k ∩ (Set.univ ×ˢ A)) y).encard ≤
        (D + 1) ^ k := fun y ↦
    (Set.encard_le_encard (show Descriptive.verticalSection
        (G.graph.distRelSet k ∩ (Set.univ ×ˢ A)) y ⊆
        Descriptive.verticalSection (G.graph.distRelSet k) y from
      fun _ hz ↦ hz.1)).trans
      (G.graph.encard_verticalSection_edist_le_pow hD.encard_neighborSet_le k y)
  exact hRk_meas.fst_image_of_encard_verticalSection_le hRk_sec

/-- On a standard Borel space, `G.invCompCard : J → ℝ` is measurable. -/
theorem measurable_invCompCard (G : Graphing J) : Measurable (invCompCard G) :=
  (isBorelPartition_reachableSetoid G).measurable_invClassCard

/-- On a standard Borel space, `G.invCompCard : J → ℝ` is integrable with respect to `G.measure`. -/
theorem integrable_invCompCard (G : Graphing J) : Integrable (invCompCard G) G.measure := by
  refine Integrable.of_bound (measurable_invCompCard G).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (invCompCard_nonneg G x)]
  exact invCompCard_le_one G x

end TotalRank


section FiniteTotalRank

/-- Normalized total matroid rank `1 - |V|⁻¹ * ∑ v : V, |V(H_v)|⁻¹` of a finite simple graph `H`. -/
noncomputable def finiteTotalRank {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  1 - (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹

theorem finiteTotalRank_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    finiteTotalRank H =
      1 - (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹ := rfl

/-- The normalized total rank of any finite simple graph is nonnegative. -/
theorem finiteTotalRank_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) :
    0 ≤ (finiteTotalRank H) := by
  rw [finiteTotalRank_def, sub_nonneg]
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hle : ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹ ≤ Fintype.card V := by
      calc ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹
          ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
            have hc : 1 ≤ (H.reachableComponent v).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr (H.reachableComponent_nonempty v)
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hc)
        _ = Fintype.card V := by simp
    calc (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹
        ≤ (Fintype.card V : ℝ)⁻¹ * Fintype.card V :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- The normalized total rank of any finite simple graph is at most `1`. -/
theorem finiteTotalRank_le_one {V : Type*} [Fintype V] (H : SimpleGraph V) :
    finiteTotalRank H ≤ 1 := by
  rw [finiteTotalRank_def, sub_le_self_iff]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- On a finite vertex type `V`, the normalized total rank of `H` equals the classical
graphic-matroid rank normalized by `|V|` (and `1` when `V` is empty):
`H.finiteTotalRank = 1 - (Nat.card H.ConnectedComponent : ℝ) / (Fintype.card V : ℝ)`. -/
theorem finiteTotalRank_eq_one_sub_components {V : Type*} [Fintype V]
    (H : SimpleGraph V) :
    finiteTotalRank H = 1 - (Nat.card H.ConnectedComponent : ℝ) / (Fintype.card V : ℝ) := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hsum_comp : ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹ =
      (Nat.card H.ConnectedComponent : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := H.connectedComponentMk) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hterm : ∀ c : H.ConnectedComponent,
        (∑ v ∈ Finset.univ.filter (fun v : V ↦ H.connectedComponentMk v = c),
          ((H.reachableComponent v).ncard : ℝ)⁻¹) = 1 := by
      intro c
      let F : Finset V := Finset.univ.filter (fun v : V ↦ H.connectedComponentMk v = c)
      have hF_coe : (F : Set V) = c.supp := by
        ext v; simp [F, ConnectedComponent.mem_supp_iff]
      have hcomp_eq : ∀ v ∈ F, H.reachableComponent v = (F : Set V) := by
        intro v hv
        have hvc : H.connectedComponentMk v = c := (Finset.mem_filter.mp hv).2
        rw [hF_coe]
        ext w
        simp [ConnectedComponent.mem_supp_iff, ← hvc, ConnectedComponent.eq, eq_comm]
      have hcard_pos : 0 < F.card := by
        obtain ⟨v, hv⟩ := c.nonempty_supp
        exact Finset.card_pos.mpr ⟨v, by simpa [F, ConnectedComponent.mem_supp_iff] using hv⟩
      calc ∑ v ∈ F, ((H.reachableComponent v).ncard : ℝ)⁻¹
          = ∑ _v ∈ F, ((F.card : ℝ))⁻¹ := Finset.sum_congr rfl fun v hv ↦ by
            rw [hcomp_eq v hv, Set.ncard_coe_finset]
        _ = (F.card : ℝ) * (F.card : ℝ)⁻¹ := by simp
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
    simp [Nat.card_eq_fintype_card]
  rw [finiteTotalRank_def, hsum_comp, div_eq_inv_mul, mul_comm]

/-- On a nonempty finite discrete measurable space `V`, `H.finiteTotalRank` coincides with the
graphing total rank `(Graphing.ofFiniteGraph H).totalRank`. -/
theorem finiteTotalRank_eq_ofFiniteGraph_totalRank {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (H : SimpleGraph V) :
    finiteTotalRank H = totalRank (Graphing.ofFiniteGraph H) := by
  rw [finiteTotalRank_def, totalRank_def, Graphing.ofFiniteGraph_measure,
    integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    invCompCard_eq_inv_ncard, Graphing.ofFiniteGraph_graph]

end FiniteTotalRank

/-! ### Closed-ball approximation of inverse component cardinality -/

section BallCardApproximation

variable {V : Type*}

/-- Every closed `k`-ball around `x` is contained in the connected component
`H.reachableComponent x`. -/
theorem closedBallSet_subset_reachableComponent (H : SimpleGraph V) (x : V) (k : ℕ) :
    H.closedBallSet x k ⊆ H.reachableComponent x := fun _ hy ↦
  H.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hy)

/-- In any locally finite simple graph `H`, for every vertex `x` and radius `k : ℕ`, either
`H.closedBallSet x k = H.reachableComponent x` or `k + 1 ≤ (H.closedBallSet x k).ncard`. -/
theorem closedBallSet_eq_or_card_ge {H : SimpleGraph V} (hH : H.IsLocallyFinite) (x : V) (k : ℕ) :
    H.closedBallSet x k = H.reachableComponent x ∨ k + 1 ≤ (H.closedBallSet x k).ncard := by
  by_cases heq : H.closedBallSet x k = H.reachableComponent x
  · exact Or.inl heq
  · right
    have hnot : ¬ H.reachableComponent x ⊆ H.closedBallSet x k := fun hsub ↦
      heq (Set.Subset.antisymm (closedBallSet_subset_reachableComponent H x k) hsub)
    obtain ⟨y, hy_reach, hy_not⟩ := Set.not_subset.mp hnot
    obtain ⟨p, hp_len⟩ := hy_reach.exists_walk_length_eq_dist
    have hk_lt_dist : k < H.dist x y := by
      by_contra hle
      have hed : H.edist x y ≤ k := by
        rw [← hy_reach.coe_dist_eq_edist]
        exact Nat.cast_le.mpr (not_lt.mp hle)
      exact hy_not hed
    have hk_lt_len : k < p.length := hp_len ▸ hk_lt_dist
    have hdist_vert : ∀ i : Fin (k + 1), H.dist x (p.getVert i.1) = i.1 := fun i ↦ by
      have hi_le : i.1 ≤ p.length := by omega
      have hsub : (p.take i.1).IsSubwalk p := p.isSubwalk_take i.1
      have hlen_eq : (p.take i.1).length = H.dist x (p.getVert i.1) :=
        H.length_eq_dist_of_subwalk hp_len hsub
      rw [← hlen_eq, Walk.take_length, Nat.min_eq_left hi_le]
    let f : Fin (k + 1) → V := fun i ↦ p.getVert i.1
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      ext
      rw [← hdist_vert i, ← hdist_vert j]
      exact congrArg (H.dist x) hij
    have hf_sub : Set.range f ⊆ H.closedBallSet x k := by
      rintro _ ⟨i, rfl⟩
      rw [mem_closedBallSet]
      have hreach_i : H.Reachable x (p.getVert i.1) := (p.take i.1).reachable
      rw [← hreach_i.coe_dist_eq_edist, hdist_vert i]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
    calc k + 1 = (Set.range f).ncard := by
          rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ (H.closedBallSet x k).ncard :=
          Set.ncard_le_ncard hf_sub (hH.finite_closedBallSet x k)

/-- Pointwise inverse-cardinality sandwich for locally finite simple graphs: for `1 ≤ k`,
`H.reachableSetoid.invClassCard x ≤ ((H.closedBallSet x k).ncard : ℝ)⁻¹ ≤
  H.reachableSetoid.invClassCard x + (k : ℝ)⁻¹`. -/
theorem invCompCard_le_inv_closedBallSet_and_le {H : SimpleGraph V} (hH : H.IsLocallyFinite)
    (x : V) {k : ℕ} (hk : 1 ≤ k) :
    invClassCard H.reachableSetoid x ≤ ((H.closedBallSet x k).ncard : ℝ)⁻¹ ∧
      ((H.closedBallSet x k).ncard : ℝ)⁻¹ ≤ invClassCard H.reachableSetoid x + (k : ℝ)⁻¹ := by
  have hcomp_eq : equivClass H.reachableSetoid x = H.reachableComponent x := rfl
  have hball_fin : (H.closedBallSet x k).Finite := hH.finite_closedBallSet x k
  have hball_pos : 0 < (H.closedBallSet x k).ncard :=
    (Set.ncard_pos hball_fin).mpr ⟨x, by simp⟩
  have hball_pos_real : (0 : ℝ) < (H.closedBallSet x k).ncard := Nat.cast_pos.mpr hball_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · by_cases hfin : (H.reachableComponent x).Finite
    · rw [invClassCard_of_finite (hcomp_eq ▸ hfin), hcomp_eq]
      exact inv_anti₀ hball_pos_real (Nat.cast_le.mpr
        (Set.ncard_le_ncard (closedBallSet_subset_reachableComponent H x k) hfin))
    · rw [invClassCard_of_infinite (hcomp_eq ▸ hfin)]
      positivity
  · rcases closedBallSet_eq_or_card_ge hH x k with heq | hge
    · have hfin : (H.reachableComponent x).Finite := heq ▸ hball_fin
      rw [invClassCard_of_finite (hcomp_eq ▸ hfin), hcomp_eq, ← heq]
      linarith [inv_nonneg.mpr hk_pos.le]
    · have hk_le : (k : ℝ) ≤ (H.closedBallSet x k).ncard := by exact_mod_cast (by omega : k ≤ _)
      have hinv_le : ((H.closedBallSet x k).ncard : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos hk_le
      linarith [invClassCard_nonneg H.reachableSetoid x]

end BallCardApproximation

/-! ### Expected closed-ball rank approximations on graphings and finite graphs -/


section BallRankApprox

variable {J : Type*} [MeasurableSpace J]

/-- Radius-`k` closed-ball approximation
`1 - ∫ x, ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ ∂G.measure` to the total rank of a graphing `G`.
-/
noncomputable def ballRankApprox (G : Graphing J) (k : ℕ) : ℝ :=
  1 - ∫ x, ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ ∂G.measure

theorem ballRankApprox_def (G : Graphing J) (k : ℕ) :
    ballRankApprox G k = 1 - ∫ x, ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ ∂G.measure := rfl

/-- Pointwise identity relating `(G.ballClass k x).vertCard.toNat` to
`(G.graph.closedBallSet x k).ncard`. -/
theorem vertCard_toNat_ballClass_eq_ncard (G : Graphing J) (k : ℕ) (x : J) :
    (G.ballClass k x).vertCard.toNat = (G.graph.closedBallSet x k).ncard := by
  rw [Graphing.ballClass_def, SimpleGraph.vertCard_ballClass_eq_encard]
  rfl

variable [StandardBorelSpace J]

/-- On a standard Borel space, the reciprocal closed-`k`-ball size map
`x ↦ ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹` is measurable. -/
theorem measurable_inv_ncard_closedBallSet (G : Graphing J) (k : ℕ) :
    Measurable fun x : J ↦ ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  let S := (finite_finiteBallClassesOfDegreeLe D k).toFinset
  have hpt : (fun x : J ↦ ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹) =
      fun x : J ↦ ∑ c ∈ S,
        {y : J | G.ballClass k y = c}.indicator (fun _ ↦ (c.vertCard.toNat : ℝ)⁻¹) x := by
    ext x
    have hmem : G.ballClass k x ∈ S :=
      (finite_finiteBallClassesOfDegreeLe D k).mem_toFinset.mpr
        (G.ballClass_mem_finiteBallClassesOfDegreeLe hD k x)
    rw [Finset.sum_eq_single (G.ballClass k x)
      (fun c _ hc ↦ Set.indicator_of_notMem (fun h : G.ballClass k x = c ↦ hc h.symm) _)
      (fun h ↦ (h hmem).elim),
      Set.indicator_of_mem rfl, vertCard_toNat_ballClass_eq_ncard G k x]
  rw [hpt]
  exact Finset.measurable_sum S fun c _ ↦
    measurable_const.indicator (G.measurableSet_ballClass_eq k c)

/-- On a standard Borel space, `x ↦ ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹` is integrable with
respect to `G.measure`. -/
theorem integrable_inv_ncard_closedBallSet (G : Graphing J) (k : ℕ) :
    Integrable (fun x : J ↦ ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹) G.measure := by
  refine Integrable.of_bound (measurable_inv_ncard_closedBallSet G k).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 1 ≤ (G.graph.closedBallSet x k).ncard :=
    (Set.ncard_pos (G.isLocallyFinite.finite_closedBallSet x k)).mpr ⟨x, by simp⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)

/-- Under a degree bound `D`, `G.ballRankApprox k` expands as a finite linear combination of the
rooted `k`-ball probabilities `G.ballProb k c`. -/
theorem ballRankApprox_eq_sum_ballProb (G : Graphing J) {D : ℕ} (hD : G.graph.HasBoundedDegree D)
    (k : ℕ) :
    ballRankApprox G k =
      1 - ∑ c ∈ (finite_finiteBallClassesOfDegreeLe D k).toFinset,
        G.ballProb k c * (c.vertCard.toNat : ℝ)⁻¹ := by
  let S := (finite_finiteBallClassesOfDegreeLe D k).toFinset
  have hpt : (fun x : J ↦ ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹) =
      fun x : J ↦ ∑ c ∈ S,
        {y : J | G.ballClass k y = c}.indicator (fun _ ↦ (c.vertCard.toNat : ℝ)⁻¹) x := by
    ext x
    have hmem : G.ballClass k x ∈ S :=
      (finite_finiteBallClassesOfDegreeLe D k).mem_toFinset.mpr
        (G.ballClass_mem_finiteBallClassesOfDegreeLe hD k x)
    rw [Finset.sum_eq_single (G.ballClass k x)
      (fun c _ hc ↦ Set.indicator_of_notMem (fun h : G.ballClass k x = c ↦ hc h.symm) _)
      (fun h ↦ (h hmem).elim),
      Set.indicator_of_mem rfl, vertCard_toNat_ballClass_eq_ncard G k x]
  rw [ballRankApprox_def, hpt, integral_finsetSum S fun c _ ↦
    (integrable_const _).indicator (G.measurableSet_ballClass_eq k c)]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_indicator_const _ (G.measurableSet_ballClass_eq k c), Measure.real,
    ← Graphing.ballProb_def, smul_eq_mul]

/-- Uniform `(k : ℝ)⁻¹` sandwich bounds between `G.ballRankApprox k` and `G.totalRank` for `1 ≤ k`.
-/
theorem ballRankApprox_bounds (G : Graphing J) {k : ℕ} (hk : 1 ≤ k) :
    totalRank G - (k : ℝ)⁻¹ ≤ ballRankApprox G k ∧ ballRankApprox G k ≤ (totalRank G) := by
  have hpt := fun x : J ↦ invCompCard_le_inv_closedBallSet_and_le G.isLocallyFinite x hk
  have hle1 : ∫ x, invCompCard G x ∂G.measure ≤
      ∫ x, ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ ∂G.measure :=
    integral_mono (integrable_invCompCard G) (integrable_inv_ncard_closedBallSet G k)
      fun x ↦ (hpt x).1
  have hle2 : ∫ x, ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ ∂G.measure ≤
      (∫ x, invCompCard G x ∂G.measure) + (k : ℝ)⁻¹ := by
    calc ∫ x, ((G.graph.closedBallSet x k).ncard : ℝ)⁻¹ ∂G.measure
        ≤ ∫ x, (invCompCard G x + (k : ℝ)⁻¹) ∂G.measure :=
          integral_mono (integrable_inv_ncard_closedBallSet G k)
            ((integrable_invCompCard G).add (integrable_const _)) fun x ↦ (hpt x).2
      _ = (∫ x, invCompCard G x ∂G.measure) + (k : ℝ)⁻¹ := by
          rw [integral_add (integrable_invCompCard G) (integrable_const _), integral_const]
          simp
  rw [totalRank_def, ballRankApprox_def]
  exact ⟨by linarith, by linarith⟩

end BallRankApprox


section FiniteBallRankApprox

/-- Empirical radius-`k` closed-ball rank approximation
`1 - |V|⁻¹ * ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹` on a finite simple graph `H`. -/
noncomputable def finiteBallRankApprox {V : Type*} [Fintype V] (H : SimpleGraph V) (k : ℕ) : ℝ :=
  1 - (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹

theorem finiteBallRankApprox_def {V : Type*} [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    finiteBallRankApprox H k =
      1 - (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹ := rfl

/-- On a nonempty finite discrete measurable space `V`, `H.finiteBallRankApprox k` agrees with
`(Graphing.ofFiniteGraph H).ballRankApprox k`. -/
theorem finiteBallRankApprox_eq_ofFiniteGraph {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (H : SimpleGraph V) (k : ℕ) :
    finiteBallRankApprox H k = ballRankApprox (Graphing.ofFiniteGraph H) k := by
  rw [finiteBallRankApprox_def, ballRankApprox_def, Graphing.ofFiniteGraph_measure,
    integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, Graphing.ofFiniteGraph_graph]

/-- Under a degree bound `D`, `H.finiteBallRankApprox k` expands as a finite linear combination of
the empirical `k`-ball probabilities `H.finiteBallProb k c`. -/
theorem finiteBallRankApprox_eq_sum_finiteBallProb {V : Type*} [Fintype V]
    (H : SimpleGraph V) {D : ℕ} (hD : H.HasBoundedDegree D) (k : ℕ) :
    finiteBallRankApprox H k =
      1 - ∑ c ∈ (finite_finiteBallClassesOfDegreeLe D k).toFinset,
        H.finiteBallProb k c * (c.vertCard.toNat : ℝ)⁻¹ := by
  classical
  let S := (finite_finiteBallClassesOfDegreeLe D k).toFinset
  let hH : H.IsLocallyFinite := IsLocallyFinite.of_finite H
  rw [finiteBallRankApprox_def]
  congr 1
  have hsum : ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹ =
      ∑ c ∈ S, ({v : V | H.ballClass hH k v = c}.ncard : ℝ) * (c.vertCard.toNat : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V ↦ H.ballClass hH k v) (t := S)
      (fun v _ ↦ (finite_finiteBallClassesOfDegreeLe D k).mem_toFinset.mpr
        (H.ballClass_mem_finiteBallClassesOfDegreeLe hH hD k v))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hval : ∀ v ∈ Finset.univ.filter (fun v : V ↦ H.ballClass hH k v = c),
        ((H.closedBallSet v k).ncard : ℝ)⁻¹ = (c.vertCard.toNat : ℝ)⁻¹ := by
      intro v hv
      have hvc : H.ballClass hH k v = c := (Finset.mem_filter.mp hv).2
      have hcard : c.vertCard.toNat = (H.closedBallSet v k).ncard := by
        rw [← hvc, vertCard_ballClass_eq_encard]; rfl
      rw [hcard]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hset : {v : V | H.ballClass hH k v = c} =
        ((Finset.univ.filter fun v : V ↦ H.ballClass hH k v = c : Finset V) : Set V) := by
      ext v; simp
    rw [hset, Set.ncard_coe_finset]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [finiteBallProb_def, div_eq_inv_mul, mul_assoc]

/-- Uniform `(k : ℝ)⁻¹` sandwich bounds between `H.finiteBallRankApprox k` and `H.finiteTotalRank`
for any finite simple graph `H` and `1 ≤ k`. -/
theorem finiteBallRankApprox_bounds {V : Type*} [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    finiteTotalRank H - (k : ℝ)⁻¹ ≤ finiteBallRankApprox H k ∧
      finiteBallRankApprox H k ≤ (finiteTotalRank H) := by
  by_cases hV : Nonempty V
  · let hH : H.IsLocallyFinite := IsLocallyFinite.of_finite H
    have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hpt := fun v : V ↦ invCompCard_le_inv_closedBallSet_and_le hH v hk
    have hcomp : ∀ v : V, invClassCard H.reachableSetoid v =
        ((H.reachableComponent v).ncard : ℝ)⁻¹ := fun v ↦
      invClassCard_eq_inv_ncard H.reachableSetoid v
    have hsum1 : ∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹ ≤
        ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹ :=
      Finset.sum_le_sum fun v _ ↦ by simpa [hcomp v] using (hpt v).1
    have hsum2 : ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹ ≤
        (∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹) + (Fintype.card V : ℝ) * (k : ℝ)⁻¹ := by
      calc ∑ v : V, ((H.closedBallSet v k).ncard : ℝ)⁻¹
          ≤ ∑ v : V, (((H.reachableComponent v).ncard : ℝ)⁻¹ + (k : ℝ)⁻¹) :=
            Finset.sum_le_sum fun v _ ↦ by simpa [hcomp v] using (hpt v).2
        _ = (∑ v : V, ((H.reachableComponent v).ncard : ℝ)⁻¹) +
              (Fintype.card V : ℝ) * (k : ℝ)⁻¹ := by
            rw [Finset.sum_add_distrib]; simp
    have hmul1 := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hpos.le)
    have hmul2 := mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.mpr hpos.le)
    rw [mul_add, inv_mul_cancel_left₀ hpos.ne'] at hmul2
    rw [finiteTotalRank_def, finiteBallRankApprox_def]
    exact ⟨by linarith, by linarith⟩
  · have hcard : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)
    have hk_nonneg : 0 ≤ (k : ℝ)⁻¹ := by positivity
    simp only [finiteTotalRank_def, finiteBallRankApprox_def, hcard, Nat.cast_zero, inv_zero,
      zero_mul, sub_zero]
    exact ⟨by linarith, le_rfl⟩

end FiniteBallRankApprox

/-! ### Local estimability (`EQ:RANK-EST`) and `THM:LOC-EST` (a)–(b) -/

section LocalEstimation

/-- **Local estimability (`EQ:RANK-EST`)**: a graphing parameter `f` (defined on all standard Borel
graphings) is locally estimable if for every `ε > 0` and degree bound `D : ℕ`, there exist sample
size `N ≥ 1`, radius `r ≥ 1`, and an estimator `est : (Fin N → RootedCountableClass) → ℝ` depending
only on `ε` and `D` such that for every standard Borel space `J` (`Type`) and every graphing
`G : Graphing J` of bounded degree `D`, sampling `N` independent vertices from `G.measure` yields an
observable estimate within `ε` of `f G` with probability at least `1 - ε`. -/
def IsLocallyEstimable
    (f : ∀ {J : Type} [MeasurableSpace J] [StandardBorelSpace J], Graphing J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℕ,
    ∃ (N r : ℕ), 1 ≤ N ∧ 1 ≤ r ∧
      ∃ est : (Fin N → RootedCountableClass) → ℝ,
        ∀ (J : Type) [MeasurableSpace J] [StandardBorelSpace J] (G : Graphing J),
          G.graph.HasBoundedDegree D →
          Measurable (fun x : Fin N → J ↦ est (fun i ↦ G.ballClass r (x i))) ∧
          (Measure.pi (fun _ : Fin N ↦ G.measure)
            {x : Fin N → J | ε ≤ |est (fun i ↦ G.ballClass r (x i)) - f G|}).toReal ≤ ε

theorem isLocallyEstimable_def
    (f : ∀ {J : Type} [MeasurableSpace J] [StandardBorelSpace J], Graphing J → ℝ) :
    IsLocallyEstimable f =
      (∀ ε : ℝ, 0 < ε → ∀ D : ℕ,
        ∃ (N r : ℕ), 1 ≤ N ∧ 1 ≤ r ∧
          ∃ est : (Fin N → RootedCountableClass) → ℝ,
            ∀ (J : Type) [MeasurableSpace J] [StandardBorelSpace J] (G : Graphing J),
              G.graph.HasBoundedDegree D →
              Measurable (fun x : Fin N → J ↦ est (fun i ↦ G.ballClass r (x i))) ∧
              (Measure.pi (fun _ : Fin N ↦ G.measure)
                {x : Fin N → J | ε ≤ |est (fun i ↦ G.ballClass r (x i)) - f G|}).toReal ≤ ε) :=
  rfl

private lemma measurable_est_comp_ballClass {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]
    (G : Graphing J) {D N r : ℕ} (hD : G.graph.HasBoundedDegree D)
    (est : (Fin N → RootedCountableClass) → ℝ) :
    Measurable (fun x : Fin N → J ↦ est (fun i ↦ G.ballClass r (x i))) := by
  classical
  let S : Set RootedCountableClass := finiteBallClassesOfDegreeLe D r
  let _ : Fintype S := (finite_finiteBallClassesOfDegreeLe D r).fintype
  let _ : MeasurableSpace S := ⊤
  let _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let g : J → S := fun y ↦ ⟨G.ballClass r y, G.ballClass_mem_finiteBallClassesOfDegreeLe hD r y⟩
  have hg_meas : Measurable g := by
    refine measurable_to_countable' fun c ↦ ?_
    have hpre : g ⁻¹' {c} = {y : J | G.ballClass r y = c.1} := by
      ext y; simp [g, Subtype.ext_iff]
    rw [hpre]
    exact G.measurableSet_ballClass_eq r c.1
  let G_map : (Fin N → J) → (Fin N → S) := fun x i ↦ g (x i)
  have hG_meas : Measurable G_map := Measurable.of_eval fun i ↦ hg_meas.comp (measurable_pi_apply i)
  let estS : (Fin N → S) → ℝ := fun b ↦ est (fun i ↦ (b i).1)
  have hestS_meas : Measurable estS := measurable_of_finite estS
  exact hestS_meas.comp hG_meas

/-- **Lovász Theorem (`THM:LOC-EST` (a))**: the total matroid rank `Graphing.totalRank` is locally
estimable. -/
theorem isLocallyEstimable_totalRank : IsLocallyEstimable (fun G ↦ totalRank G) := by
  intro ε hε D
  let r : ℕ := max 1 ⌈2 / ε⌉₊
  let N : ℕ := max 1 ⌈4 / ε ^ 3⌉₊
  have hr1 : 1 ≤ r := le_max_left _ _
  have hN1 : 1 ≤ N := le_max_left _ _
  let est : (Fin N → RootedCountableClass) → ℝ :=
    fun b ↦ 1 - (N : ℝ)⁻¹ * ∑ i : Fin N, ((b i).vertCard.toNat : ℝ)⁻¹
  refine ⟨N, r, hN1, hr1, est, ?_⟩
  intro J _ _ G hD
  refine ⟨measurable_est_comp_ballClass G hD est, ?_⟩
  let P : Measure (Fin N → J) := Measure.pi (fun _ : Fin N ↦ G.measure)
  let Y : J → ℝ := fun y ↦ ((G.graph.closedBallSet y r).ncard : ℝ)⁻¹
  have hY_meas : Measurable Y := measurable_inv_ncard_closedBallSet G r
  have hY_nonneg : ∀ y : J, 0 ≤ Y y := fun _ ↦ by positivity
  have hY_le_one : ∀ y : J, Y y ≤ 1 := fun y ↦ by
    have hpos : 1 ≤ (G.graph.closedBallSet y r).ncard :=
      (Set.ncard_pos (G.isLocallyFinite.finite_closedBallSet y r)).mpr ⟨y, by simp⟩
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
  have hY_memLp : MemLp Y 2 G.measure := by
    refine MemLp.of_bound hY_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hY_nonneg y)]
    exact hY_le_one y
  have hY_var_le : variance Y G.measure ≤ 1 := by
    have hbd := variance_le_sub_mul_sub (μ := G.measure) (a := 0) (b := 1)
      (ae_of_all _ fun y ↦ ⟨hY_nonneg y, hY_le_one y⟩) hY_meas.aemeasurable
    have hEY_nonneg : 0 ≤ G.measure[Y] := integral_nonneg hY_nonneg
    have hEY_le_one : G.measure[Y] ≤ 1 := by
      calc G.measure[Y] ≤ ∫ _y, (1 : ℝ) ∂G.measure :=
            integral_mono (hY_memLp.integrable one_le_two) (integrable_const 1) hY_le_one
        _ = 1 := by simp
    nlinarith
  let S_sum : (Fin N → J) → ℝ := ∑ i : Fin N, fun x : Fin N → J ↦ Y (x i)
  have hcoord_memLp : ∀ i : Fin N, MemLp (fun x : Fin N → J ↦ Y (x i)) 2 P :=
    fun i ↦ hY_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ G.measure) i)
  have hS_memLp : MemLp S_sum 2 P := memLp_finsetSum' Finset.univ fun i _ ↦ hcoord_memLp i
  have hS_mean : P[S_sum] = (N : ℝ) * G.measure[Y] := by
    have hfn : (fun x : Fin N → J ↦ S_sum x) = fun x ↦ ∑ i : Fin N, Y (x i) := by
      ext x; simp [S_sum]
    change ∫ x, S_sum x ∂P = (N : ℝ) * ∫ y, Y y ∂G.measure
    rw [hfn, integral_finsetSum Finset.univ fun i _ ↦ (hcoord_memLp i).integrable one_le_two]
    have hcoord_int : ∀ i : Fin N, (∫ x, Y (x i) ∂P) = ∫ y, Y y ∂G.measure := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin N ↦ G.measure) i).map_eq
      rw [← hmp, integral_map (measurable_pi_apply i).aemeasurable
        (hmp ▸ hY_meas.aestronglyMeasurable)]
    simp [hcoord_int]
  have hS_var : variance S_sum P = (N : ℝ) * variance Y G.measure := by
    have hv := variance_sum_pi (μ := fun _ : Fin N ↦ G.measure) (X := fun _ : Fin N ↦ Y)
      (fun _ ↦ hY_memLp)
    simpa [S_sum] using hv
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hr_ge : 2 / ε ≤ (r : ℝ) := by
    calc 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr_ge
  have hrinv_le : (r : ℝ)⁻¹ ≤ ε / 2 := by
    rw [inv_le_comm₀ hr_pos (by positivity), inv_div]
    exact hr_ge
  have hbds := ballRankApprox_bounds G hr1
  have hbias : |ballRankApprox G r - (totalRank G)| ≤ ε / 2 := by
    rw [abs_le]
    exact ⟨by linarith [hbds.1], by linarith [hbds.2]⟩
  have hest_eq : ∀ x : Fin N → J,
      est (fun i ↦ G.ballClass r (x i)) = 1 - (N : ℝ)⁻¹ * S_sum x := by
    intro x
    simp only [est, S_sum, Finset.sum_apply, vertCard_toNat_ballClass_eq_ncard G r, Y]
  have hsub_event :
      {x : Fin N → J | ε ≤ |est (fun i ↦ G.ballClass r (x i)) - (totalRank G)|} ⊆
        {x : Fin N → J | (N : ℝ) * (ε / 2) ≤ |S_sum x - P[S_sum]|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hmean_eq : 1 - (N : ℝ)⁻¹ * P[S_sum] = ballRankApprox G r := by
      rw [hS_mean, inv_mul_cancel_left₀ hN_pos.ne']
      rfl
    have htri : |est (fun i ↦ G.ballClass r (x i)) - (totalRank G)| ≤
        (N : ℝ)⁻¹ * |S_sum x - P[S_sum]| + |ballRankApprox G r - (totalRank G)| := by
      rw [hest_eq x]
      have hsplit : (1 - (N : ℝ)⁻¹ * S_sum x) - totalRank G =
          -((N : ℝ)⁻¹ * (S_sum x - P[S_sum])) + ((1 - (N : ℝ)⁻¹ * P[S_sum]) - totalRank G) := by
        ring
      rw [hsplit, hmean_eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hhalf : ε / 2 ≤ (N : ℝ)⁻¹ * |S_sum x - P[S_sum]| := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf hN_pos.le
    rwa [mul_inv_cancel_left₀ hN_pos.ne'] at hmul
  have hc_pos : 0 < (N : ℝ) * (ε / 2) := by positivity
  have hcheb := meas_ge_le_variance_div_sq hS_memLp hc_pos
  have hmeas_le : P {x : Fin N → J | ε ≤ |est (fun i ↦ G.ballClass r (x i)) - (totalRank G)|} ≤
      ENNReal.ofReal (variance S_sum P / ((N : ℝ) * (ε / 2)) ^ 2) :=
    (measure_mono hsub_event).trans hcheb
  have hN_ge : 4 / ε ^ 3 ≤ (N : ℝ) := by
    calc 4 / ε ^ 3 ≤ (⌈4 / ε ^ 3⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hquot_le : variance S_sum P / ((N : ℝ) * (ε / 2)) ^ 2 ≤ ε := by
    rw [hS_var]
    have h1 : (N : ℝ) * variance Y G.measure / ((N : ℝ) * (ε / 2)) ^ 2 ≤
        (N : ℝ) * 1 / ((N : ℝ) * (ε / 2)) ^ 2 := by gcongr
    have h2 : (N : ℝ) * 1 / ((N : ℝ) * (ε / 2)) ^ 2 = 4 / ((N : ℝ) * ε ^ 2) := by
      field_simp
      ring
    have h3 : 4 / ((N : ℝ) * ε ^ 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hN_ge (show 0 ≤ ε ^ 3 by positivity)
      rw [div_mul_cancel₀ 4 (by positivity)] at hmul
      nlinarith
    exact h1.trans (h2.le.trans h3)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at htoReal
  exact htoReal.trans hquot_le

/-- **Lovász Theorem (`THM:LOC-EST` (b))**: if `(H n)` is a sequence of finite simple
graphs with all vertex degrees bounded by `D` that locally converges to a graphing `G` on a standard
Borel space, then `(H n).finiteTotalRank` converges to `G.totalRank` as `n → ∞`. -/
theorem tendsto_finiteTotalRank_of_locallyConvergesTo
    {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {H : ∀ n, SimpleGraph (V n)} {G : Graphing J} {D : ℕ}
    (hHD : ∀ n, (H n).HasBoundedDegree D)
    (hconv : LocallyConvergesTo H G) :
    Tendsto (fun n ↦ finiteTotalRank (H n)) atTop (nhds (totalRank G)) := by
  obtain ⟨DG, hGD₀⟩ := G.exists_hasBoundedDegree
  let D' : ℕ := max D DG
  have hHD' : ∀ n, (H n).HasBoundedDegree D' := fun n v ↦
    ((hHD n) v).trans (Nat.cast_le.mpr (le_max_left D DG))
  have hGD' : G.graph.HasBoundedDegree D' := fun x ↦
    (hGD₀ x).trans (Nat.cast_le.mpr (le_max_right D DG))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let k : ℕ := max 1 (⌈3 / ε⌉₊ + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_gt : 3 / ε < (k : ℝ) := by
    calc 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈3 / ε⌉₊ : ℝ) + 1 := lt_add_one _
      _ = ((⌈3 / ε⌉₊ + 1 : ℕ) : ℝ) := (Nat.cast_add_one _).symm
      _ ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hk_pos : (0 : ℝ) < k := lt_trans (by positivity) hk_gt
  have hkinv : (k : ℝ)⁻¹ < ε / 3 := by
    rw [inv_lt_comm₀ hk_pos (by positivity), inv_div]
    exact hk_gt
  let S := (finite_finiteBallClassesOfDegreeLe D' k).toFinset
  have htend_approx : Tendsto (fun n ↦ finiteBallRankApprox (H n) k) atTop
      (nhds (ballRankApprox G k)) := by
    have hfun : (fun n ↦ finiteBallRankApprox (H n) k) =
        fun n ↦ 1 - ∑ c ∈ S, (H n).finiteBallProb k c * (c.vertCard.toNat : ℝ)⁻¹ :=
      funext fun n ↦ finiteBallRankApprox_eq_sum_finiteBallProb (H n) (hHD' n) k
    rw [hfun, ballRankApprox_eq_sum_ballProb G hGD' k]
    exact tendsto_const_nhds.sub
      (tendsto_finsetSum S fun c _ ↦ (hconv k hk1 c).mul_const _)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_approx (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hmid : |finiteBallRankApprox (H n) k - ballRankApprox G k| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ n hn
  have hbH := finiteBallRankApprox_bounds (H n) hk1
  have hbG := ballRankApprox_bounds G hk1
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hmid
  exact ⟨by linarith [hbH.1, hbG.2, hmid.1], by linarith [hbH.2, hbG.1, hmid.2]⟩

end LocalEstimation

/-! ### Concrete evaluations and limit witnesses -/

section Witnesses

/-- The complete `2`-vertex graphing `completeTwoGraphing` (`K₂`) has total rank `1 / 2`. -/
theorem totalRank_completeTwoGraphing : totalRank completeTwoGraphing = 1 / 2 := by
  rw [completeTwoGraphing_def, ← finiteTotalRank_eq_ofFiniteGraph_totalRank,
    finiteTotalRank_eq_one_sub_components]
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    { preconnected := fun x y ↦ by
        by_cases h : x = y
        · subst h; exact Reachable.refl x
        · exact ((SimpleGraph.top_adj x y).mpr h).reachable
      nonempty := inferInstance }
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]
  norm_num

/-- The `3`-vertex path graphing `pathThreeGraphing` (`P₃`) has total rank `2 / 3`. -/
theorem totalRank_pathThreeGraphing : totalRank pathThreeGraphing = 2 / 3 := by
  rw [pathThreeGraphing_def, ← finiteTotalRank_eq_ofFiniteGraph_totalRank,
    finiteTotalRank_eq_one_sub_components]
  have h01 : Graphing.pathThreeGraph.Reachable 0 1 :=
    (Graphing.pathThreeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)).reachable
  have h12 : Graphing.pathThreeGraph.Reachable 1 2 :=
    (Graphing.pathThreeGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).reachable
  have hreach0 : ∀ v : Fin 3, Graphing.pathThreeGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.refl 0
    · exact h01
    · exact h01.trans h12
  have hconn : Graphing.pathThreeGraph.Connected :=
    { preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
      nonempty := inferInstance }
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]
  norm_num

/-- Concrete witness for `THM:LOC-EST` (b): along the constant sequence of `K₂` graphs locally
converging to `completeTwoGraphing`, `finiteTotalRank` converges to `1 / 2`. -/
theorem tendsto_finiteTotalRank_completeTwo_witness :
    Tendsto (fun _ : ℕ ↦ finiteTotalRank (⊤ : SimpleGraph (Fin 2))) atTop (nhds (1 / 2)) := by
  rw [← totalRank_completeTwoGraphing]
  refine tendsto_finiteTotalRank_of_locallyConvergesTo (D := 2) (fun _ x ↦ ?_)
    locallyConvergesTo_completeTwoGraphing
  exact (Set.encard_le_encard (Set.subset_univ _)).trans
    (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin])

end Witnesses

end Papers.arxiv_2311_03868
