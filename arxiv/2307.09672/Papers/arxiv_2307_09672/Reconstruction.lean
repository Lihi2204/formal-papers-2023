module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Haider, Martin Ehler, Peter Balazs,
   "Convex Geometry of ReLU-layers, Injectivity on the Ball and Local Reconstruction",
   arXiv:2307.09672 (v1), https://arxiv.org/abs/2307.09672. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09672.FrameDefs
public import Papers.arxiv_2307_09672.PolytopeFacets
public import Papers.arxiv_2307_09672.PolytopeBiasEstimation

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Local Reconstruction via Facet Canonical Dual Left-Inverses

Formalization of affine canonical dual left-inverses associated with active subframes and polytope
facets, exact local reconstruction on conical facet pieces, repaired local reconstruction theorems
on closed balls and non-negative orthant balls via Polytope Bias Estimation (PBE), and a compiling
counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the unguarded reconstruction claim for
arbitrary `α`-rectifying biases from Haider, Ehler, and Balazs (`arXiv:2307.09672v1`), proved under
standard Lean axioms.

## Main declarations

* Subframe canonical dual left-inverses: `facetLeftInverse`, `facetLeftInverse_def`,
  `facetLeftInverse_apply`, `facetLeftInverse_eq_synthesisMap_canonicalDual`,
  `facetLeftInverse_reluLayer_eq_add_sum`, `facetLeftInverse_reluLayer_eq_self`,
  `facetLeftInverse_reluLayer_eq_self_iff_of_card_eq`,
  `leftInverse_canonicalDual_of_isAlphaRectifying`.
* Repaired facet-based local reconstruction on balls and non-negative orthant balls:
  `exists_isFacet_facetLeftInverse_reluLayer_eq`,
  `IsOmnidirectional.facetLeftInverse_reluLayer_eq_on_facetBallPiece`,
  `IsOmnidirectional.exists_isFacet_facetIndices_subset_activeIndices_of_le_pbeBallBias`,
  `IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeBallBias`,
  `IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeBallBias`,
  `IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_smul_pbeBallBias`,
  `IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_smul_pbeBallBias`,
  `IsNonnegOmnidirectional.exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq`,
  `IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeNonnegBallBias`,
  `IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeNonnegBallBias`,
  `IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_smul`.
* Counterexample to unguarded facet reconstruction: `rec_counterexample`.

## Source correspondence

Corresponds to `camera_ready.tex` (`arXiv:2307.09672v1`,
Sections 4.4–4.5): Theorem `\ref{rec}`, `\eqref{eq:leftinv}`, `\eqref{eq:can-non}`, and
Algorithm `\ref{alg:rec}`.

## Formalization Notes

* Local reconstruction via facets (`camera_ready.tex:813–831`, Theorem `\ref{rec}`): the claim
  that every omnidirectional unit-norm frame `X` that is `α`-rectifying on `𝔹` reconstructs every
  `x ∈ 𝔹` via `\tilde{D}_{I_{F_j}} C_α x = x` for some facet `F_j` of `P_X` does not hold for
  arbitrary `α`-rectifying biases, even when `α ≤ 0` (`rec_counterexample` on
  `EuclideanSpace ℝ (Fin 2)` with `m = 5`). Replacing arbitrary `α`-rectifying bias by `α ≤ α^𝔹`
  (in particular `α = α^𝔹`, or the active-facet covering condition `∀ x ∈ K, ∃ F_j, I_{F_j} ⊆ I_x^α`
  used in Algorithm `\ref{alg:rec}`) restores exact facet reconstruction across `𝔹` and `𝔹^+`
  (`IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeBallBias`,
  `IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeNonnegBallBias`).
-/

@[expose] public section

namespace Papers.arxiv_2307_09672

noncomputable section

open Module (finrank)
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Subframe Canonical Dual Left-Inverses and Exact Local Reconstruction -/

section FacetLeftInverse

/-- The affine canonical dual left-inverse `c ↦ ∑ i ∈ L, (c i + α i) • S_L⁻¹ (X i)` associated
with a sub-collection `subframe X L` and bias vector `α`. -/
def facetLeftInverse {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (L : Finset ι) (c : EuclideanSpace ℝ ι) : E :=
  ∑ i ∈ L, (c i + α i) • Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L)) (X i)

/-- Definitional equation for `facetLeftInverse`. -/
theorem facetLeftInverse_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (L : Finset ι) :
    facetLeftInverse X α L = fun c : EuclideanSpace ℝ ι ↦
      ∑ i ∈ L, (c i + α i) • Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L)) (X i) := rfl

/-- Evaluation rule for `facetLeftInverse`. -/
@[simp, grind =]
theorem facetLeftInverse_apply {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (L : Finset ι) (c : EuclideanSpace ℝ ι) :
    facetLeftInverse X α L c =
      ∑ i ∈ L, (c i + α i) • Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L)) (X i) := rfl

/-- When `subframe X L` is a frame in a complete inner product space, `facetLeftInverse X α L c`
coincides with synthesis against `FiniteFrame.canonicalDual ℝ (subframe X L)` applied to the
restricted bias-shifted vector `(c i + α i)_{i ∈ L}`. -/
theorem facetLeftInverse_eq_synthesisMap_canonicalDual {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : ι → E} (α : ι → ℝ) {L : Finset ι}
    (hL : FiniteFrame.IsFrame ℝ (subframe X L)) (c : EuclideanSpace ℝ ι) :
    facetLeftInverse X α L c =
      TauCeti.synthesisMap ℝ (FiniteFrame.canonicalDual ℝ (subframe X L))
        (WithLp.toLp 2 fun i : L ↦ c i.1 + α i.1) := by
  rw [facetLeftInverse_apply, TauCeti.synthesisMap_apply, ← Finset.sum_coe_sort L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, canonicalDual_eq_ringInverse_apply hL i, subframe_apply]

/-- Exact decomposition of the reconstruction residual for any frame `subframe X L`:
`facetLeftInverse X α L (reluLayer X α x)` equals `x` plus the nonnegative truncation residual
`∑ i ∈ L, relu (α i - ⟪x, X i⟫_ℝ) • S_L⁻¹ (X i)`. -/
theorem facetLeftInverse_reluLayer_eq_add_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : ι → E} (α : ι → ℝ) {L : Finset ι}
    (hL : FiniteFrame.IsFrame ℝ (subframe X L)) (x : E) :
    facetLeftInverse X α L (reluLayer X α x) =
      x + ∑ i ∈ L, relu (α i - ⟪x, X i⟫_ℝ) •
        Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L)) (X i) := by
  let S_inv := Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L))
  have hshift : ∀ i : ι, relu (⟪x, X i⟫_ℝ - α i) + α i = ⟪x, X i⟫_ℝ + relu (α i - ⟪x, X i⟫_ℝ) := by
    intro i
    have hdiff := relu_sub_relu_neg (⟪x, X i⟫_ℝ - α i)
    rw [neg_sub] at hdiff
    linarith
  calc facetLeftInverse X α L (reluLayer X α x)
      = ∑ i ∈ L, (⟪x, X i⟫_ℝ + relu (α i - ⟪x, X i⟫_ℝ)) • S_inv (X i) := by
          rw [facetLeftInverse_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [reluLayer_apply, hshift i]
    _ = (∑ i ∈ L, ⟪x, X i⟫_ℝ • S_inv (X i)) +
          ∑ i ∈ L, relu (α i - ⟪x, X i⟫_ℝ) • S_inv (X i) := by
          simp_rw [add_smul, Finset.sum_add_distrib]
    _ = x + ∑ i ∈ L, relu (α i - ⟪x, X i⟫_ℝ) • S_inv (X i) := by
          congr 1
          rw [← Finset.sum_coe_sort L]
          exact canonical_frame_decomposition hL x

/-- **Exact local reconstruction on an active subframe**: if `subframe X L` is a frame and every
index in `L` is active at `x` (`L ⊆ activeIndices X α x`), then
`facetLeftInverse X α L (reluLayer X α x) = x`. -/
theorem facetLeftInverse_reluLayer_eq_self {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {L : Finset ι} {x : E} (hL : FiniteFrame.IsFrame ℝ (subframe X L))
    (hsub : L ⊆ activeIndices X α x) :
    facetLeftInverse X α L (reluLayer X α x) = x := by
  rw [facetLeftInverse_reluLayer_eq_add_sum α hL x]
  suffices ∑ i ∈ L, relu (α i - ⟪x, X i⟫_ℝ) •
      Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L)) (X i) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hact : α i ≤ ⟪x, X i⟫_ℝ := mem_activeIndices.mp (hsub hi)
  rw [relu_of_nonpos (sub_nonpos.mpr hact), zero_smul]

/-- **Simplicial / basis converse for local reconstruction**: when `subframe X L` is a frame of
cardinality `L.card = finrank ℝ E`, `facetLeftInverse X α L` reconstructs `x` from `reluLayer X α x`
if and only if `L ⊆ activeIndices X α x`. -/
theorem facetLeftInverse_reluLayer_eq_self_iff_of_card_eq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {L : Finset ι} {x : E} (hL : FiniteFrame.IsFrame ℝ (subframe X L))
    (hcard : L.card = finrank ℝ E) :
    facetLeftInverse X α L (reluLayer X α x) = x ↔ L ⊆ activeIndices X α x := by
  refine ⟨fun heq ↦ ?_, facetLeftInverse_reluLayer_eq_self hL⟩
  have hdual : FiniteFrame.IsFrame ℝ (FiniteFrame.canonicalDual ℝ (subframe X L)) :=
    hL.isFrame_canonicalDual
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (FiniteFrame.canonicalDual ℝ (subframe X L))) :=
    (FiniteFrame.isFrame_iff_span_range_eq_top.mp hdual).ge
  have hind : LinearIndependent ℝ (FiniteFrame.canonicalDual ℝ (subframe X L)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan
      ((Fintype.card_coe L).trans hcard)
  have hres0 : ∑ i : L, relu (α i.1 - ⟪x, X i.1⟫_ℝ) •
      FiniteFrame.canonicalDual ℝ (subframe X L) i = 0 := by
    have hadd := (facetLeftInverse_reluLayer_eq_add_sum α hL x).symm.trans heq
    have hsum0 : ∑ i ∈ L, relu (α i - ⟪x, X i⟫_ℝ) •
        Ring.inverse (FiniteFrame.frameOp ℝ (subframe X L)) (X i) = 0 := by
      simpa using congrArg (fun z ↦ -x + z) hadd
    rw [← Finset.sum_coe_sort L] at hsum0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum0
    rw [canonicalDual_eq_ringInverse_apply hL i, subframe_apply]
  have hcoeff := Fintype.linearIndependent_iff.mp hind
    (fun i : L ↦ relu (α i.1 - ⟪x, X i.1⟫_ℝ)) hres0
  intro i hi
  have hzero : max 0 (α i - ⟪x, X i⟫_ℝ) = 0 := by
    simpa [relu_apply] using hcoeff ⟨i, hi⟩
  have hle : α i - ⟪x, X i⟫_ℝ ≤ 0 := by
    have hm : α i - ⟪x, X i⟫_ℝ ≤ max 0 (α i - ⟪x, X i⟫_ℝ) := le_max_right _ _
    linarith
  exact mem_activeIndices.mpr (sub_nonpos.mp hle)

/-- Under `IsAlphaRectifying X α K`, every `x ∈ K` is reconstructed by the canonical dual
left-inverse associated with its full active index set `activeIndices X α x`. -/
theorem leftInverse_canonicalDual_of_isAlphaRectifying {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E}
    (hrect : IsAlphaRectifying X α K) {x : E} (hx : x ∈ K) :
    facetLeftInverse X α (activeIndices X α x) (reluLayer X α x) = x :=
  facetLeftInverse_reluLayer_eq_self (hrect x hx) Finset.Subset.rfl

end FacetLeftInverse

/-! ### Repaired Facet-Based Local Reconstruction on Balls and Non-Negative Orthant Balls -/

section FacetLocalReconstruction

/-- **Active-facet local reconstruction criterion**: if `X` is omnidirectional and every `x ∈ K`
admits a facet `F` of `framePolytope X` whose vertices are all active at `x`
(`facetIndices X F ⊆ activeIndices X α x`), then every `x ∈ K` is reconstructed by
`facetLeftInverse X α (facetIndices X F)` for some facet `F` of `framePolytope X`. -/
theorem exists_isFacet_facetLeftInverse_reluLayer_eq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {K : Set E} (h_omni : IsOmnidirectional X)
    (hcov : ∀ x ∈ K, ∃ F, Convex.IsFacet (framePolytope X) F ∧
      facetIndices X F ⊆ activeIndices X α x)
    {x : E} (hx : x ∈ K) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x := by
  obtain ⟨F, hF, hsub⟩ := hcov x hx
  exact ⟨F, hF, facetLeftInverse_reluLayer_eq_self (h_omni.isFrame_subframe_facetIndices hF) hsub⟩

/-- **Piecewise left-inversion on `facetBallPiece F`**: for any omnidirectional family `X` and
facet `F` of `framePolytope X`, if `α i ≤ pbeBallBias X i` for all `i ∈ facetIndices X F`, then
every `x ∈ facetBallPiece F` satisfies `facetIndices X F ⊆ activeIndices X α x` and
`facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x`. -/
theorem IsOmnidirectional.facetLeftInverse_reluLayer_eq_on_facetBallPiece {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {X : ι → E} {α : ι → ℝ} (h_omni : IsOmnidirectional X) {F : Set E}
    (hF : Convex.IsFacet (framePolytope X) F)
    (hα : ∀ i ∈ facetIndices X F, α i ≤ pbeBallBias X i) {x : E} (hx : x ∈ facetBallPiece F) :
    facetIndices X F ⊆ activeIndices X α x ∧
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x := by
  have hsub : facetIndices X F ⊆ activeIndices X α x := fun i hi ↦
    mem_activeIndices.mpr
      ((hα i hi).trans (pbeBallBias_le_inner_of_mem hF (mem_facetIndices.mp hi) hx))
  exact ⟨hsub, facetLeftInverse_reluLayer_eq_self (h_omni.isFrame_subframe_facetIndices hF) hsub⟩

/-- Under omnidirectionality for unit vectors and `∀ i, α i ≤ pbeBallBias X i`, every
`x ∈ Metric.closedBall 0 1` admits a facet `F` of `framePolytope X` with
`facetIndices X F ⊆ activeIndices X α x`. -/
theorem IsOmnidirectional.exists_isFacet_facetIndices_subset_activeIndices_of_le_pbeBallBias
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {X : ι → E} {α : ι → ℝ} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) (hα : ∀ i, α i ≤ pbeBallBias X i) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) 1) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧
      facetIndices X F ⊆ activeIndices X α x := by
  obtain ⟨F, hF, hxF⟩ := exists_isFacet_mem_facetBallPiece h_omni hunit hx
  exact ⟨F, hF,
    (h_omni.facetLeftInverse_reluLayer_eq_on_facetBallPiece hF (fun i _ ↦ hα i) hxF).1⟩

/-- **Repaired local reconstruction via facets on the unit ball**: if `X` is omnidirectional,
consists of unit vectors, and `∀ i, α i ≤ pbeBallBias X i`, then for every
`x ∈ Metric.closedBall 0 1` there exists a facet `F` of `framePolytope X` such that
`facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x`. -/
theorem IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeBallBias
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {X : ι → E} {α : ι → ℝ} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) (hα : ∀ i, α i ≤ pbeBallBias X i) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) 1) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x :=
  exists_isFacet_facetLeftInverse_reluLayer_eq h_omni
    (fun _ hy ↦ h_omni.exists_isFacet_facetIndices_subset_activeIndices_of_le_pbeBallBias
      hunit hα hy)
    hx

/-- **Local reconstruction via facets at `pbeBallBias X`**: for any omnidirectional family `X` of
unit vectors and every `x ∈ Metric.closedBall 0 1`, some facet `F` of `framePolytope X` satisfies
`facetLeftInverse X (pbeBallBias X) (facetIndices X F) (reluLayer X (pbeBallBias X) x) = x`. -/
theorem IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeBallBias {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {X : ι → E} (h_omni : IsOmnidirectional X) (hunit : ∀ i, ‖X i‖ = 1) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) 1) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧
      facetLeftInverse X (pbeBallBias X) (facetIndices X F)
        (reluLayer X (pbeBallBias X) x) = x :=
  h_omni.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeBallBias hunit (fun _ ↦ le_rfl) hx

/-- **Repaired local reconstruction on `Metric.closedBall 0 r` (`0 < r`)**: if `X` is
omnidirectional, consists of unit vectors, and `∀ i, α i ≤ r * pbeBallBias X i`, then every
`x ∈ Metric.closedBall 0 r` is reconstructed by `facetLeftInverse X α (facetIndices X F)` for some
facet `F` of `framePolytope X`. -/
theorem IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_smul_pbeBallBias
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {X : ι → E} {α : ι → ℝ} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) {r : ℝ} (hr : 0 < r) (hα : ∀ i, α i ≤ r * pbeBallBias X i)
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) r) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x := by
  have hx1 : r⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    calc r⁻¹ * ‖x‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hr).le
      _ = 1 := inv_mul_cancel₀ hr.ne'
  obtain ⟨F, hF, hxF⟩ := exists_isFacet_mem_facetBallPiece h_omni hunit hx1
  refine ⟨F, hF, facetLeftInverse_reluLayer_eq_self (h_omni.isFrame_subframe_facetIndices hF)
    fun i hi ↦ mem_activeIndices.mpr ?_⟩
  have hle : pbeBallBias X i ≤ ⟪r⁻¹ • x, X i⟫_ℝ :=
    pbeBallBias_le_inner_of_mem hF (mem_facetIndices.mp hi) hxF
  rw [real_inner_smul_left] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hr.le
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul
  exact (hα i).trans hmul

/-- **Local reconstruction on `Metric.closedBall 0 r` (`0 < r`) at `r • pbeBallBias X`**. -/
theorem IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_smul_pbeBallBias
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {X : ι → E} (h_omni : IsOmnidirectional X) (hunit : ∀ i, ‖X i‖ = 1)
    {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ Metric.closedBall (0 : E) r) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧
      facetLeftInverse X (r • pbeBallBias X) (facetIndices X F)
        (reluLayer X (r • pbeBallBias X) x) = x :=
  h_omni.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_smul_pbeBallBias hunit hr
    (fun _ ↦ le_rfl) hx

/-- **Non-negative orthant local reconstruction via `posFacetSet X`**: if `X` is non-negatively
omnidirectional and `α i ≤ pbeBallBias X i` for all `i ∈ posVertexIndices X`, then every
`x ∈ nonnegClosedBall (Fin n) 1` is reconstructed by `facetLeftInverse X α (facetIndices X F)` for
some positive facet `F ∈ posFacetSet X`. -/
theorem IsNonnegOmnidirectional.exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq
    {n : ℕ} {ι : Type*} [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin n)} {α : ι → ℝ}
    (h : IsNonnegOmnidirectional X) (hα : ∀ i ∈ posVertexIndices X, α i ≤ pbeBallBias X i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegClosedBall (Fin n) 1) :
    ∃ F ∈ posFacetSet X,
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x := by
  obtain ⟨hx_norm, hx_nn⟩ := mem_nonnegClosedBall.mp hx
  obtain ⟨F, ⟨hF_pos, h0_not_aff⟩, hxC⟩ :=
    Set.mem_iUnion₂.mp (h.nonnegOrthant_subset_iUnion_good_facetCone (mem_nonnegOrthant.mpr hx_nn))
  have hxB : x ∈ facetBallPiece F := mem_facetBallPiece.mpr ⟨hxC, hx_norm⟩
  have hframe : FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) :=
    isFrame_subframe_facetIndices_of_not_mem_affineSpan h.isFullDimensional hF_pos.1 h0_not_aff
  refine ⟨F, hF_pos, facetLeftInverse_reluLayer_eq_self hframe fun i hi ↦ ?_⟩
  have hi_pos : i ∈ posVertexIndices X := mem_posVertexIndices.mpr ⟨F, hF_pos, hi⟩
  exact mem_activeIndices.mpr
    ((hα i hi_pos).trans (pbeBallBias_le_inner_of_mem hF_pos.1 (mem_facetIndices.mp hi) hxB))

/-- **Non-negative local reconstruction via facets on `nonnegClosedBall (Fin n) 1`**: if `X` is
non-negatively omnidirectional and `α i ≤ pbeBallBias X i` for all `i ∈ posVertexIndices X`, then
every `x ∈ nonnegClosedBall (Fin n) 1` is reconstructed by `facetLeftInverse X α (facetIndices X F)`
for some facet `F` of `framePolytope X`. -/
theorem
    IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeNonnegBallBias
    {n : ℕ} {ι : Type*} [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin n)} {α : ι → ℝ}
    (h : IsNonnegOmnidirectional X) (hα : ∀ i ∈ posVertexIndices X, α i ≤ pbeBallBias X i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegClosedBall (Fin n) 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), Convex.IsFacet (framePolytope X) F ∧
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x := by
  obtain ⟨F, hF_pos, hrec⟩ :=
    h.exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq hα hx
  exact ⟨F, hF_pos.1, hrec⟩

/-- **Local reconstruction on `nonnegClosedBall (Fin n) 1` at `pbeNonnegBallBias X s`**. -/
theorem IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_pbeNonnegBallBias
    {n : ℕ} {ι : Type*} [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin n)}
    (h : IsNonnegOmnidirectional X) (s : ι → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegClosedBall (Fin n) 1) :
    ∃ F ∈ posFacetSet X,
      facetLeftInverse X (pbeNonnegBallBias X s) (facetIndices X F)
        (reluLayer X (pbeNonnegBallBias X s) x) = x :=
  h.exists_mem_posFacetSet_facetLeftInverse_reluLayer_eq
    (fun _ hi ↦ (pbeNonnegBallBias_of_mem hi).le) hx

/-- **Non-negative local reconstruction on `nonnegClosedBall (Fin n) r` (`0 < r`)**: if `X` is
non-negatively omnidirectional and `α i ≤ r * pbeBallBias X i` for all `i ∈ posVertexIndices X`,
then every `x ∈ nonnegClosedBall (Fin n) r` is reconstructed by
`facetLeftInverse X α (facetIndices X F)` for some `F ∈ posFacetSet X`. -/
theorem IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_smul
    {n : ℕ} {ι : Type*} [Fintype ι] {X : ι → EuclideanSpace ℝ (Fin n)} {α : ι → ℝ}
    (h : IsNonnegOmnidirectional X) {r : ℝ} (hr : 0 < r)
    (hα : ∀ i ∈ posVertexIndices X, α i ≤ r * pbeBallBias X i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegClosedBall (Fin n) r) :
    ∃ F ∈ posFacetSet X,
      facetLeftInverse X α (facetIndices X F) (reluLayer X α x) = x := by
  obtain ⟨hx_norm, hx_nn⟩ := mem_nonnegClosedBall.mp hx
  have hx1_nn : r⁻¹ • x ∈ nonnegOrthant (Fin n) :=
    mem_nonnegOrthant.mpr fun k ↦ mul_nonneg (inv_pos.mpr hr).le (hx_nn k)
  have hx1_norm : ‖r⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    calc r⁻¹ * ‖x‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx_norm (inv_pos.mpr hr).le
      _ = 1 := inv_mul_cancel₀ hr.ne'
  obtain ⟨F, ⟨hF_pos, h0_not_aff⟩, hxC⟩ :=
    Set.mem_iUnion₂.mp (h.nonnegOrthant_subset_iUnion_good_facetCone hx1_nn)
  have hxB : r⁻¹ • x ∈ facetBallPiece F := mem_facetBallPiece.mpr ⟨hxC, hx1_norm⟩
  have hframe : FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) :=
    isFrame_subframe_facetIndices_of_not_mem_affineSpan h.isFullDimensional hF_pos.1 h0_not_aff
  refine ⟨F, hF_pos, facetLeftInverse_reluLayer_eq_self hframe fun i hi ↦ mem_activeIndices.mpr ?_⟩
  have hi_pos : i ∈ posVertexIndices X := mem_posVertexIndices.mpr ⟨F, hF_pos, hi⟩
  have hle : pbeBallBias X i ≤ ⟪r⁻¹ • x, X i⟫_ℝ :=
    pbeBallBias_le_inner_of_mem hF_pos.1 (mem_facetIndices.mp hi) hxB
  rw [real_inner_smul_left] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hr.le
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul
  exact (hα i hi_pos).trans hmul

end FacetLocalReconstruction

/-! ### Counterexample to Unguarded Facet Local Reconstruction -/

section ReconstructionCounterexample

private def recCounterX : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-3 / 5, 4 / 5],
    WithLp.toLp 2 ![-4 / 5, 3 / 5],
    WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![-3 / 5, -4 / 5]]

private def recCounterBias : Fin 5 → ℝ := ![-1, 0, -1, 0, 0]

private def recCounterPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma norm_recCounterX (i : Fin 5) : ‖recCounterX i‖ = 1 := by
  fin_cases i <;> rw [EuclideanSpace.norm_eq] <;>
    simp [recCounterX, Fin.sum_univ_two] <;> norm_num

private lemma isOmnidirectional_recCounterX : IsOmnidirectional recCounterX := by
  rw [isOmnidirectional_iff, mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 5)) ?_
  intro v hv
  rw [mem_ball_zero_iff] at hv
  have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 < (1 / 5) ^ 2 := by
    have h1 : ‖v‖ ^ 2 < (1 / 5) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) (by decide)
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h1
  let c : Fin 5 → ℝ :=
    ![3 / 8 + (5 / 8) * v 0,
      5 / 16 - (5 / 16) * v 0 + (5 / 8) * v 1,
      0,
      0,
      5 / 16 - (5 / 16) * v 0 - (5 / 8) * v 1]
  rw [mem_framePolytope_iff_convexCombo]
  refine ⟨c, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> dsimp [c] <;>
      nlinarith [sq_nonneg (v 0 + 1 / 5), sq_nonneg (v 0 - 1 / 5),
        sq_nonneg (v 1 + 1 / 5), sq_nonneg (v 1 - 1 / 5)]
  · simp only [c, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · ext j
    fin_cases j <;> simp [c, recCounterX, Fin.sum_univ_five] <;> ring

private lemma isFrame_subframe_zero_two_recCounterX :
    FiniteFrame.IsFrame ℝ (subframe recCounterX ({0, 2} : Finset (Fin 5))) := by
  rw [isFrame_subframe_iff_span, eq_top_iff]
  intro v _
  have hv : v = (v 0 + (4 / 3) * v 1) • recCounterX 0 + ((5 / 3) * v 1) • recCounterX 2 := by
    ext j
    fin_cases j <;> simp [recCounterX] <;> ring
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp, rfl⟩))

private lemma isAlphaRectifying_recCounterX :
    IsAlphaRectifying recCounterX recCounterBias (Metric.closedBall 0 1) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  refine isFrame_subframe_mono (L₁ := {0, 2}) (fun i hi ↦ ?_) isFrame_subframe_zero_two_recCounterX
  have hcs : |⟪x, recCounterX i⟫_ℝ| ≤ 1 := by
    calc |⟪x, recCounterX i⟫_ℝ| = ‖⟪x, recCounterX i⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ * ‖recCounterX i‖ := norm_inner_le_norm x (recCounterX i)
      _ = ‖x‖ := by rw [norm_recCounterX i, mul_one]
      _ ≤ 1 := hx
  have hlow : -1 ≤ ⟪x, recCounterX i⟫_ℝ := (abs_le.mp hcs).1
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · exact mem_activeIndices.mpr (by simpa [recCounterBias] using hlow)
  · rcases Finset.mem_singleton.mp hi2 with rfl
    exact mem_activeIndices.mpr (by simpa [recCounterBias] using hlow)

private lemma activeIndices_recCounterPoint :
    activeIndices recCounterX recCounterBias recCounterPoint = ({0, 2} : Finset (Fin 5)) := by
  ext i
  rw [mem_activeIndices, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two]
  fin_cases i <;> simp [recCounterX, recCounterBias, recCounterPoint] <;> norm_num

private lemma eq_pair_of_subset_fin5 {L : Finset (Fin 5)} {a b : Fin 5} (hab : a ≠ b)
    (hsub : L ⊆ {a, b}) (hcard : 2 ≤ L.card) : L = {a, b} :=
  Finset.eq_of_subset_of_card_le hsub (by simpa [Finset.card_pair hab] using hcard)

private lemma facetIndices_recCounterX_mem_cyclicPairs {F : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : Convex.IsFacet (framePolytope recCounterX) F) :
    facetIndices recCounterX F ∈
      ({{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}} : Finset (Finset (Fin 5))) := by
  let L := facetIndices recCounterX F
  have hframe : FiniteFrame.IsFrame ℝ (subframe recCounterX L) :=
    isOmnidirectional_recCounterX.isFrame_subframe_facetIndices hF
  have hspan : Submodule.span ℝ (Set.range (subframe recCounterX L)) = ⊤ :=
    FiniteFrame.isFrame_iff_span_range_eq_top.mp hframe
  have hcard : 2 ≤ L.card := by
    calc 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
      _ = finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := (finrank_top _ _).symm
      _ = (Set.range (subframe recCounterX L)).finrank ℝ := by
            rw [Set.finrank, hspan]
      _ ≤ Fintype.card L := finrank_range_le_card (subframe recCounterX L)
      _ = L.card := Fintype.card_coe L
  obtain ⟨a, b, _, hb_pos, h_on, h_off⟩ :=
    isOmnidirectional_recCounterX.exists_strict_separating_hyperplane hF
  have hle : ∀ i : Fin 5, ⟪a, recCounterX i⟫_ℝ ≤ b := fun i ↦ by
    by_cases hi : i ∈ L
    · exact (h_on i hi).le
    · exact (h_off i hi).le
  have hin0 : ⟪a, recCounterX 0⟫_ℝ = a 0 := by
    simp [recCounterX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hin1 : ⟪a, recCounterX 1⟫_ℝ = -(3 / 5) * a 0 + (4 / 5) * a 1 := by
    simp [recCounterX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hin2 : ⟪a, recCounterX 2⟫_ℝ = -(4 / 5) * a 0 + (3 / 5) * a 1 := by
    simp [recCounterX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hin3 : ⟪a, recCounterX 3⟫_ℝ = -a 0 := by
    simp [recCounterX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hin4 : ⟪a, recCounterX 4⟫_ℝ = -(3 / 5) * a 0 - (4 / 5) * a 1 := by
    simp [recCounterX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hb0 : a 0 ≤ b := hin0 ▸ hle 0
  have hb1 : -(3 / 5) * a 0 + (4 / 5) * a 1 ≤ b := hin1 ▸ hle 1
  have hb2 : -(4 / 5) * a 0 + (3 / 5) * a 1 ≤ b := hin2 ▸ hle 2
  have hb3 : -a 0 ≤ b := hin3 ▸ hle 3
  have hb4 : -(3 / 5) * a 0 - (4 / 5) * a 1 ≤ b := hin4 ▸ hle 4
  have h02 : (0 : Fin 5) ∈ L → (2 : Fin 5) ∈ L → False := fun h0 h2 ↦ by
    linarith [hin0 ▸ h_on 0 h0, hin2 ▸ h_on 2 h2]
  have h03 : (0 : Fin 5) ∈ L → (3 : Fin 5) ∈ L → False := fun h0 h3 ↦ by
    linarith [hin0 ▸ h_on 0 h0, hin3 ▸ h_on 3 h3]
  have h13 : (1 : Fin 5) ∈ L → (3 : Fin 5) ∈ L → False := fun h1 h3 ↦ by
    linarith [hin1 ▸ h_on 1 h1, hin3 ▸ h_on 3 h3]
  have h14 : (1 : Fin 5) ∈ L → (4 : Fin 5) ∈ L → False := fun h1 h4 ↦ by
    linarith [hin1 ▸ h_on 1 h1, hin4 ▸ h_on 4 h4]
  have h24 : (2 : Fin 5) ∈ L → (4 : Fin 5) ∈ L → False := fun h2 h4 ↦ by
    linarith [hin2 ▸ h_on 2 h2, hin4 ▸ h_on 4 h4]
  suffices L = {0, 1} ∨ L = {1, 2} ∨ L = {2, 3} ∨ L = {3, 4} ∨ L = {4, 0} by
    rcases this with h | h | h | h | h <;> simp [L, h]
  by_cases h0 : (0 : Fin 5) ∈ L
  · have hn2 : (2 : Fin 5) ∉ L := h02 h0
    have hn3 : (3 : Fin 5) ∉ L := h03 h0
    by_cases h1 : (1 : Fin 5) ∈ L
    · have hn4 : (4 : Fin 5) ∉ L := h14 h1
      exact Or.inl (eq_pair_of_subset_fin5 (by decide)
        (fun x hx ↦ by fin_cases x <;> simp_all) hcard)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_pair_of_subset_fin5 (by decide)
        (fun x hx ↦ by fin_cases x <;> simp_all) hcard))))
  · by_cases h1 : (1 : Fin 5) ∈ L
    · have hn3 : (3 : Fin 5) ∉ L := h13 h1
      have hn4 : (4 : Fin 5) ∉ L := h14 h1
      exact Or.inr (Or.inl (eq_pair_of_subset_fin5 (by decide)
        (fun x hx ↦ by fin_cases x <;> simp_all) hcard))
    · by_cases h2 : (2 : Fin 5) ∈ L
      · have hn4 : (4 : Fin 5) ∉ L := h24 h2
        exact Or.inr (Or.inr (Or.inl (eq_pair_of_subset_fin5 (by decide)
          (fun x hx ↦ by fin_cases x <;> simp_all) hcard)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_pair_of_subset_fin5 (by decide)
          (fun x hx ↦ by fin_cases x <;> simp_all) hcard))))

/-- **Counterexample to unguarded facet local reconstruction**: on `EuclideanSpace ℝ (Fin 2)`,
there exist a unit-norm omnidirectional frame `X : Fin 5 → EuclideanSpace ℝ (Fin 2)`, a nonpositive
bias vector `α : Fin 5 → ℝ` such that `X` is `α`-rectifying on `Metric.closedBall 0 1`, and a unit
vector `x₀ ∈ Metric.closedBall 0 1` such that `facetIndices X F` is one of the five cyclic pairs
`{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}` for every facet `F` of `framePolytope X`, and for every
facet `F` of `framePolytope X`,
`facetLeftInverse X α (facetIndices X F) (reluLayer X α x₀) ≠ x₀`. -/
theorem rec_counterexample :
    ∃ (X : Fin 5 → EuclideanSpace ℝ (Fin 2)) (α : Fin 5 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖X i‖ = 1) ∧
      FiniteFrame.IsFrame ℝ X ∧
      IsOmnidirectional X ∧
      (∀ i, α i ≤ 0) ∧
      IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
      x₀ ∈ Metric.closedBall 0 1 ∧
      ∀ F : Set (EuclideanSpace ℝ (Fin 2)), Convex.IsFacet (framePolytope X) F →
        facetIndices X F ∈
          ({{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}} : Finset (Finset (Fin 5))) ∧
        facetLeftInverse X α (facetIndices X F) (reluLayer X α x₀) ≠ x₀ := by
  have hX_frame : FiniteFrame.IsFrame ℝ recCounterX :=
    (isFrame_subframe_univ_iff recCounterX).mp
      (isFrame_subframe_mono (Finset.subset_univ _) isFrame_subframe_zero_two_recCounterX)
  have hα_nonpos : ∀ i, recCounterBias i ≤ 0 := fun i ↦ by
    fin_cases i <;> simp [recCounterBias]
  have hx₀_ball : recCounterPoint ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff]
    exact (norm_recCounterX 0).le
  refine ⟨recCounterX, recCounterBias, recCounterPoint, norm_recCounterX, hX_frame,
    isOmnidirectional_recCounterX, hα_nonpos, isAlphaRectifying_recCounterX, hx₀_ball,
    fun F hF ↦ ?_⟩
  have hmem := facetIndices_recCounterX_mem_cyclicPairs hF
  refine ⟨hmem, fun heq ↦ ?_⟩
  have hframeF : FiniteFrame.IsFrame ℝ (subframe recCounterX (facetIndices recCounterX F)) :=
    isOmnidirectional_recCounterX.isFrame_subframe_facetIndices hF
  have hcardF : (facetIndices recCounterX F).card = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h <;> rw [h] <;> decide
  have hsub : facetIndices recCounterX F ⊆ ({0, 2} : Finset (Fin 5)) := by
    rw [← activeIndices_recCounterPoint]
    exact (facetLeftInverse_reluLayer_eq_self_iff_of_card_eq hframeF hcardF).mp heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h <;> rw [h] at hsub <;> revert hsub <;> decide

end ReconstructionCounterexample

end

end Papers.arxiv_2307_09672
