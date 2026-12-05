module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.NearOptimality
public import PaperLib.Geometry.Convex.Blaschke

import Mathlib.Topology.Sets.VietorisTopology

/-!
# Hausdorff Topology and Existence of Optimal Contours

Formalization of Sections 6.1, 6.2, and the discrete compactness corollary in Section 6.3 of Sande
and Wind, *"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`):

- **Hyperspace properties on `TopologicalSpace.NonemptyCompacts`**: compactness and completeness of
  `NonemptyCompacts X` when `X` is a compact metric space, closedness of the convex bodies locus,
  and closure of convexity under Hausdorff limits (`compactSpace_nonemptyCompacts_of_compactSpace`,
  `completeSpace_nonemptyCompacts_of_compactSpace`, `isClosed_convex_nonemptyCompacts`,
  `convex_of_tendsto_nonemptyCompacts`).
- **Hausdorff-metric Lipschitz regularity**: `1`-Lipschitz continuity of `K ↦ K.innerSupportFun u`
  at each unit vector `u` (`abs_innerSupportFun_sub_le_dist`,
  `lipschitzWith_one_innerSupportFun_at`, `continuous_innerSupportFun_at`) and of mean radius
  `K ↦ K.meanRadius` (`abs_meanRadius_sub_le_dist`, `lipschitzWith_one_meanRadius`,
  `continuous_meanRadius`).
- **Existence and compactness of continuous near-optimal solutions**: closedness of
  `contFeasible C`, compactness and nonemptiness of `contNearOpt C γ` for every `γ ≥ 0`, and
  existence of an exact minimizer for the continuous contour problem (`isClosed_contFeasible`,
  `isCompact_contNearOpt`, `nonempty_contNearOpt_of_pos`, `exists_contOptimal`,
  `nonempty_contNearOpt`).
- **Compactness and nonemptiness of discrete near-optimal solutions**: Lipschitz regularity and
  continuity of `discObj u w`, closedness of `discFeasible C S`, nonemptiness of `discNearOpt` for
  `γ ≥ 0`, and compactness of `discNearOpt` under `ε, δ ≤ 1 / (10 √N)` (`abs_discObj_sub_le`,
  `continuous_discObj`, `isClosed_discFeasible`, `nonempty_discNearOpt`, `isCompact_discNearOpt`).

## Main declarations

- `compactSpace_nonemptyCompacts_of_compactSpace`,
  `completeSpace_nonemptyCompacts_of_compactSpace`, `isClosed_convex_nonemptyCompacts`,
  `convex_of_tendsto_nonemptyCompacts`.
- `abs_innerSupportFun_sub_le_dist`, `lipschitzWith_one_innerSupportFun_at`,
  `continuous_innerSupportFun_at`, `abs_meanRadius_sub_le_dist`, `lipschitzWith_one_meanRadius`,
  `continuous_meanRadius`.
- `isClosed_contFeasible`, `isCompact_contNearOpt`, `nonempty_contNearOpt_of_pos`,
  `exists_contOptimal`, `nonempty_contNearOpt`.
- `abs_discObj_sub_le`, `continuous_discObj`, `isClosed_discFeasible`, `nonempty_discNearOpt`,
  `isCompact_discNearOpt`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`):

- Proposition 6.2: `compactSpace_nonemptyCompacts_of_compactSpace`,
  `completeSpace_nonemptyCompacts_of_compactSpace`, `isClosed_convex_nonemptyCompacts`,
  `convex_of_tendsto_nonemptyCompacts`.
- Theorem 6.3: `abs_innerSupportFun_sub_le_dist`,
  `lipschitzWith_one_innerSupportFun_at`, `continuous_innerSupportFun_at`,
  `abs_meanRadius_sub_le_dist`, `lipschitzWith_one_meanRadius`, `continuous_meanRadius`,
  `isClosed_contFeasible`, `isCompact_contNearOpt`, `nonempty_contNearOpt_of_pos`,
  `exists_contOptimal`, `nonempty_contNearOpt`.
- Corollary 6.4: `abs_discObj_sub_le`, `continuous_discObj`, `isClosed_discFeasible`,
  `nonempty_discNearOpt`, `isCompact_discNearOpt`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2308_01753

/-! ### 1. Hyperspace Properties of `TopologicalSpace.NonemptyCompacts` -/

section HyperspaceProperties

/-- If `X` is a compact metric space, then `TopologicalSpace.NonemptyCompacts X` equipped with the
Hausdorff metric is compact. -/
theorem compactSpace_nonemptyCompacts_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] : CompactSpace (NonemptyCompacts X) := by
  rw [← isCompact_univ_iff]
  simpa only [Set.subset_univ, Set.ofPred_true] using
    NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_univ : IsCompact (Set.univ : Set X))

/-- If `X` is a compact metric space, then `TopologicalSpace.NonemptyCompacts X` equipped with the
Hausdorff metric is complete. -/
theorem completeSpace_nonemptyCompacts_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] : CompleteSpace (NonemptyCompacts X) := by
  have : CompactSpace (NonemptyCompacts X) := compactSpace_nonemptyCompacts_of_compactSpace
  exact completeSpace_iff_isComplete_univ.mpr
    (isCompact_univ : IsCompact (Set.univ : Set (NonemptyCompacts X))).isComplete

/-- In a real normed space `V`, the locus of convex sets in
`TopologicalSpace.NonemptyCompacts V` is closed in the Hausdorff topology. -/
theorem isClosed_convex_nonemptyCompacts {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsClosed {A : NonemptyCompacts V | Convex ℝ (A : Set V)} :=
  NonemptyCompacts.isClosed_setOf_convex

/-- The Hausdorff limit of a sequence of convex nonempty compact subsets of a real normed space `V`
is convex. -/
theorem convex_of_tendsto_nonemptyCompacts {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℕ → NonemptyCompacts V} {B : NonemptyCompacts V} (hlim : Tendsto A atTop (𝓝 B))
    (hconv : ∀ n, Convex ℝ (A n : Set V)) : Convex ℝ (B : Set V) :=
  isClosed_convex_nonemptyCompacts.mem_of_tendsto hlim (Filter.Eventually.of_forall hconv)

end HyperspaceProperties

/-! ### 2. Lipschitz Regularity of Support Functions and Mean Radius -/

section SupportAndMeanRadiusRegularity

variable {N : ℕ}

/-- For every unit direction `u ∈ S^{N-1}`, the inner support function satisfies
`|H_K(u) - H_L(u)| ≤ d_H(K, L)`. -/
theorem abs_innerSupportFun_sub_le_dist (K L : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    |K.innerSupportFun u.1 - L.innerSupportFun u.1| ≤ dist K L := by
  let E := EuclideanSpace ℝ (Fin N)
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u.1
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
    rw [mem_closedBall_zero_iff]
    simp [f, norm_eq_of_mem_sphere u]
  have hbdd : BddAbove
      ((fun g : StrongDual ℝ E ↦ |K.supportFun g - L.supportFun g|) ''
        Metric.closedBall 0 1) := by
    refine ⟨K.circumradius + L.circumradius, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hg1 : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    have hK_le : |K.supportFun g| ≤ K.circumradius := by
      have h := K.abs_supportFun_sub_le g 0
      rw [K.supportFun_zero_right, sub_zero, sub_zero, ← ConvexBody.circumradius_def] at h
      exact h.trans (mul_le_of_le_one_right K.circumradius_nonneg hg1)
    have hL_le : |L.supportFun g| ≤ L.circumradius := by
      have h := L.abs_supportFun_sub_le g 0
      rw [L.supportFun_zero_right, sub_zero, sub_zero, ← ConvexBody.circumradius_def] at h
      exact h.trans (mul_le_of_le_one_right L.circumradius_nonneg hg1)
    exact (abs_sub _ _).trans (add_le_add hK_le hL_le)
  rw [K.innerSupportFun_eq_supportFun_toDual u.1, L.innerSupportFun_eq_supportFun_toDual u.1,
    ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  exact le_csSup hbdd ⟨f, hf_mem, rfl⟩

/-- At every unit direction `u ∈ S^{N-1}`, the map `K ↦ K.innerSupportFun u.1` is `1`-Lipschitz
with respect to the Hausdorff distance. -/
theorem lipschitzWith_one_innerSupportFun_at (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    LipschitzWith 1 fun K : ConvexBody (EuclideanSpace ℝ (Fin N)) ↦ K.innerSupportFun u.1 :=
  LipschitzWith.of_dist_le_mul fun K L ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      abs_innerSupportFun_sub_le_dist K L u

/-- At every unit direction `u ∈ S^{N-1}`, the map `K ↦ K.innerSupportFun u.1` is continuous with
respect to the Hausdorff metric. -/
theorem continuous_innerSupportFun_at (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    Continuous fun K : ConvexBody (EuclideanSpace ℝ (Fin N)) ↦ K.innerSupportFun u.1 :=
  (lipschitzWith_one_innerSupportFun_at u).continuous

/-- In positive dimension, the mean radius satisfies `|L(K) - L(L')| ≤ d_H(K, L')`. -/
theorem abs_meanRadius_sub_le_dist [NeZero N]
    (K L : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    |K.meanRadius - L.meanRadius| ≤ dist K L := by
  let E := EuclideanSpace ℝ (Fin N)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  rw [ConvexBody.meanRadius_def, ConvexBody.meanRadius_def,
    ← integral_sub K.integrable_innerSupportFun_uniformSphereMeasure
      L.integrable_innerSupportFun_uniformSphereMeasure]
  calc
    |∫ u : sphere (0 : E) 1, (K.innerSupportFun u.1 - L.innerSupportFun u.1) ∂μ|
      = ‖∫ u : sphere (0 : E) 1, (K.innerSupportFun u.1 - L.innerSupportFun u.1) ∂μ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : sphere (0 : E) 1, ‖K.innerSupportFun u.1 - L.innerSupportFun u.1‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : sphere (0 : E) 1, dist K L ∂μ := by
        refine integral_mono
          (K.integrable_innerSupportFun_uniformSphereMeasure.sub
            L.integrable_innerSupportFun_uniformSphereMeasure).norm
          (integrable_const (dist K L)) fun u ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_innerSupportFun_sub_le_dist K L u
    _ = dist K L := by rw [integral_const, probReal_univ, one_smul]

/-- In positive dimension, `ConvexBody.meanRadius` is `1`-Lipschitz with respect to the Hausdorff
distance. -/
theorem lipschitzWith_one_meanRadius [NeZero N] :
    LipschitzWith 1 (ConvexBody.meanRadius (E := EuclideanSpace ℝ (Fin N))) :=
  LipschitzWith.of_dist_le_mul fun K L ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_meanRadius_sub_le_dist K L

/-- In positive dimension, `ConvexBody.meanRadius` is continuous with respect to the Hausdorff
metric. -/
theorem continuous_meanRadius [NeZero N] :
    Continuous (ConvexBody.meanRadius (E := EuclideanSpace ℝ (Fin N))) :=
  lipschitzWith_one_meanRadius.continuous

end SupportAndMeanRadiusRegularity

/-! ### 3. Existence and Compactness of Continuous Near-Optimal Contours -/

section ContinuousExistence

variable {N : ℕ}

/-- The continuously feasible set `contFeasible C` is closed in the Hausdorff topology. -/
theorem isClosed_contFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) :
    IsClosed (contFeasible C) := by
  have heq : contFeasible C =
      ⋂ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        {K : ConvexBody (EuclideanSpace ℝ (Fin N)) | C u ≤ K.innerSupportFun u.1} := by
    ext K
    simp only [mem_contFeasible, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_le continuous_const (continuous_innerSupportFun_at u)

/-- Monotonicity of `contNearOpt C γ` in the tolerance parameter `γ`. -/
theorem contNearOpt_mono (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) : contNearOpt C γ₁ ⊆ contNearOpt C γ₂ := fun _ hK ↦
  mem_contNearOpt.mpr ⟨hK.1, hK.2.trans hγ⟩

/-- `contNearOpt C 0` is contained in `contNearOpt C γ` whenever `γ ≥ 0`. -/
theorem contNearOpt_zero_subset (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) : contNearOpt C 0 ⊆ contNearOpt C γ :=
  contNearOpt_mono C hγ

/-- Characterization of exact continuous optimality: `K ∈ contNearOpt C 0` if and only if
`K ∈ contFeasible C` and `K.meanRadius = contOptVal C`. -/
theorem mem_contNearOpt_zero_iff {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin N))} :
    K ∈ contNearOpt C 0 ↔ K ∈ contFeasible C ∧ K.meanRadius = contOptVal C := by
  rw [mem_contNearOpt]
  refine ⟨fun ⟨hK, hle⟩ ↦ ⟨hK, le_antisymm (by linarith) (contOptVal_le_meanRadius hK)⟩,
    fun ⟨hK, heq⟩ ↦ ⟨hK, by rw [heq, sub_self]⟩⟩

/-- In positive dimension, `contNearOpt C γ` is closed in the Hausdorff topology. -/
theorem isClosed_contNearOpt [NeZero N] (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (γ : ℝ) : IsClosed (contNearOpt C γ) := by
  have heq : contNearOpt C γ =
      contFeasible C ∩
        {K : ConvexBody (EuclideanSpace ℝ (Fin N)) | K.meanRadius - contOptVal C ≤ γ} := rfl
  rw [heq]
  exact (isClosed_contFeasible C).inter
    (isClosed_le (continuous_meanRadius.sub continuous_const) continuous_const)

/-- In positive dimension, for continuous `C` and `γ ≥ 0`, the near-optimal continuous solution set
`contNearOpt C γ` is compact in the Hausdorff topology. -/
theorem isCompact_contNearOpt [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {γ : ℝ} (hγ : 0 ≤ γ) : IsCompact (contNearOpt C γ) := by
  let R : ℝ := 4 * Real.sqrt N * (sphereSupNorm C + γ)
  have hsub : contNearOpt C γ ⊆
      {K : ConvexBody (EuclideanSpace ℝ (Fin N)) |
        (K : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall 0 R} := by
    intro K hK x hx
    rw [mem_closedBall_zero_iff]
    exact (K.norm_le_circumradius hx).trans (circumradius_le_of_mem_contNearOpt hC hγ hK)
  exact (ConvexBody.isCompact_setOf_subset_of_isClosed_of_isBounded
    isClosed_closedBall isBounded_closedBall).of_isClosed_subset
    (isClosed_contNearOpt C γ) hsub

/-- For continuous `C` and any strictly positive tolerance `γ > 0`, `contNearOpt C γ` is
nonempty. -/
theorem nonempty_contNearOpt_of_pos
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {γ : ℝ} (hγ : 0 < γ) : (contNearOpt C γ).Nonempty := by
  have hne : (ConvexBody.meanRadius '' contFeasible C).Nonempty :=
    (contFeasible_nonempty_of_continuous hC).image _
  obtain ⟨_, ⟨K, hK, rfl⟩, hK_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (contOptVal C) hγ)
  exact ⟨K, hK, by linarith⟩

/-- In positive dimension, for every continuous constraint function `C : S^{N-1} → ℝ`, the
continuous contour problem admits an optimal convex body `K ∈ contFeasible C` attaining
`K.meanRadius = contOptVal C`. -/
theorem exists_contOptimal [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C) :
    ∃ K ∈ contFeasible C, K.meanRadius = contOptVal C := by
  obtain ⟨K, hK_near, hK_min⟩ :=
    (isCompact_contNearOpt hC zero_le_one).exists_isMinOn
      (nonempty_contNearOpt_of_pos hC zero_lt_one) continuous_meanRadius.continuousOn
  refine ⟨K, hK_near.1, le_antisymm ?_ (contOptVal_le_meanRadius hK_near.1)⟩
  refine le_csInf ((contFeasible_nonempty_of_continuous hC).image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  by_cases hL_near : L ∈ contNearOpt C 1
  · exact hK_min hL_near
  · have hL_gt : contOptVal C + 1 < L.meanRadius := by
      have : ¬ (L.meanRadius - contOptVal C ≤ 1) := fun h ↦ hL_near ⟨hL, h⟩
      linarith
    have hK_le : K.meanRadius ≤ contOptVal C + 1 := by linarith [hK_near.2]
    exact hK_le.trans hL_gt.le

/-- In positive dimension, for continuous `C` and every `γ ≥ 0`, `contNearOpt C γ` is nonempty. -/
theorem nonempty_contNearOpt [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {γ : ℝ} (hγ : 0 ≤ γ) : (contNearOpt C γ).Nonempty := by
  obtain ⟨K, hK, hK_opt⟩ := exists_contOptimal hC
  exact ⟨K, hK, by rw [hK_opt, sub_self]; exact hγ⟩

end ContinuousExistence

/-! ### 4. Compactness and Nonemptiness of Discrete Near-Optimal Contours -/

section DiscreteExistence

variable {N m : ℕ}

/-- When weights `w` are nonnegative, the discrete objective `discObj u w` is Lipschitz with
constant `∑ i, w i` in the Hausdorff metric. -/
theorem abs_discObj_sub_le (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (K L : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    |discObj u w K - discObj u w L| ≤ (∑ i, w i) * dist K L := by
  simp only [discObj_def, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    |∑ i : Fin m, w i * (K.innerSupportFun (u i).1 - L.innerSupportFun (u i).1)|
      ≤ ∑ i : Fin m, |w i * (K.innerSupportFun (u i).1 - L.innerSupportFun (u i).1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, w i * |K.innerSupportFun (u i).1 - L.innerSupportFun (u i).1| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i : Fin m, w i * dist K L :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (abs_innerSupportFun_sub_le_dist K L (u i)) (hw i)
    _ = (∑ i : Fin m, w i) * dist K L := (Finset.sum_mul Finset.univ w (dist K L)).symm

/-- For nonnegative weights `w`, `discObj u w` is Lipschitz with constant `∑ i, w i`. -/
theorem lipschitzWith_discObj (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    LipschitzWith ⟨∑ i, w i, Finset.sum_nonneg fun i _ ↦ hw i⟩ (discObj u w) :=
  LipschitzWith.of_dist_le_mul fun K L ↦ by
    change |discObj u w K - discObj u w L| ≤ (∑ i, w i) * dist K L
    exact abs_discObj_sub_le u hw K L

/-- The discrete objective `discObj u w` is continuous in the Hausdorff topology. -/
theorem continuous_discObj (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) :
    Continuous (discObj u w) := by
  have hfn : discObj u w = fun K : ConvexBody (EuclideanSpace ℝ (Fin N)) ↦
      ∑ i : Fin m, w i * K.innerSupportFun (u i).1 := funext fun K ↦ discObj_def u w K
  rw [hfn]
  have hsum : ∀ s : Finset (Fin m),
      Continuous fun K : ConvexBody (EuclideanSpace ℝ (Fin N)) ↦
        ∑ i ∈ s, w i * K.innerSupportFun (u i).1 := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_innerSupportFun_at (u a))).add ih
  exact hsum Finset.univ

/-- The discretely feasible set `discFeasible C S` is closed in the Hausdorff topology. -/
theorem isClosed_discFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) : IsClosed (discFeasible C S) := by
  have heq : discFeasible C S =
      ⋂ u ∈ S, {K : ConvexBody (EuclideanSpace ℝ (Fin N)) | C u ≤ K.innerSupportFun u.1} := by
    ext K
    simp only [mem_discFeasible, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun u _ ↦ isClosed_le continuous_const (continuous_innerSupportFun_at u)

/-- Monotonicity of `discNearOpt C u w γ` in the tolerance parameter `γ`. -/
theorem discNearOpt_mono (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) : discNearOpt C u w γ₁ ⊆ discNearOpt C u w γ₂ := fun _ hK ↦
  mem_discNearOpt.mpr ⟨hK.1, hK.2.trans hγ⟩

/-- For any weights `w`, `discNearOpt C u w γ` is closed in the Hausdorff topology. -/
theorem isClosed_discNearOpt (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (w : Fin m → ℝ) (γ : ℝ) :
    IsClosed (discNearOpt C u w γ) := by
  have heq : discNearOpt C u w γ =
      discFeasible C (Set.range u) ∩
        {K : ConvexBody (EuclideanSpace ℝ (Fin N)) | discObj u w K - discOptVal C u w ≤ γ} := rfl
  rw [heq]
  exact (isClosed_discFeasible C (Set.range u)).inter
    (isClosed_le ((continuous_discObj u w).sub continuous_const) continuous_const)

/-- For nonnegative weights `w` and `m ≥ 1`, `discNearOpt C u w γ` is nonempty for all `γ ≥ 0`. -/
theorem nonempty_discNearOpt [NeZero m]
    (C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) {γ : ℝ} (hγ : 0 ≤ γ) : (discNearOpt C u w γ).Nonempty := by
  obtain ⟨p, _, hopt⟩ := exists_isLPOptimal C u hw
  exact ⟨BStar p, discNearOpt_mono C u w hγ (BStar_mem_discNearOpt_zero hopt)⟩

/-- For continuous `C`, positive dimension `N ≥ 1`, an `ε`-accurate quadrature with `m ≥ 1` and
`ε, δ ≤ 1 / (10 √N)`, and `γ ≥ 0`, `discNearOpt C u w γ` is compact in the Hausdorff topology. -/
theorem isCompact_discNearOpt [NeZero N] [NeZero m]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε γ : ℝ}
    (hq : IsEpsilonAccurate u w ε) (hε : ε ≤ 1 / (10 * Real.sqrt N))
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N)) (hγ : 0 ≤ γ) :
    IsCompact (discNearOpt C u w γ) := by
  let R : ℝ := 12 * Real.sqrt N * (sphereSupNorm C + γ)
  have hsub : discNearOpt C u w γ ⊆
      {K : ConvexBody (EuclideanSpace ℝ (Fin N)) |
        (K : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall 0 R} := by
    intro K hK x hx
    rw [mem_closedBall_zero_iff]
    exact (K.norm_le_circumradius hx).trans
      (circumradius_le_of_mem_discNearOpt hC hq hε hδ hγ hK)
  exact (ConvexBody.isCompact_setOf_subset_of_isClosed_of_isBounded
    isClosed_closedBall isBounded_closedBall).of_isClosed_subset
    (isClosed_discNearOpt C u w γ) hsub

end DiscreteExistence

end Papers.arxiv_2308_01753

end
