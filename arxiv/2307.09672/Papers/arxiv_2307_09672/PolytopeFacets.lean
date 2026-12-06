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
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Frame Polytopes, Facets, and Omnidirectionality

Formalization of the convex polytope `P_X` associated with a finite family of frame vectors `X`,
vertex-facet index sets `I_F`, hyperplane characterizations of faces and facets, the repaired
spanning criterion for facet subframes (`0 ∉ aff(F)`, together with a compiling counterexample to
the unguarded `0 ∉ F` statement), omnidirectionality and its three fundamental consequences, strict
facet-separating hyperplanes, and the vertex-facet incidence and homogeneous weight matrices from
Haider, Ehler, and Balazs (`arXiv:2307.09672v1`), proved under standard Lean axioms.

## Main declarations

* Frame polytopes and vertex index sets: `framePolytope`, `mem_framePolytope_iff_convexCombo`,
  `isPolytope_framePolytope`, `framePolytope_subset_closedBall`, `facetIndices`,
  `facetIndices_nonempty`, `face_eq_convexHull_facetIndices`, `mem_face_iff_convexCombo`,
  `affineSpan_face_eq_affineSpan_facetIndices`.
* Hyperplane characterization and repaired facet-frame lemma: `exists_hyperplane_eq_face`,
  `inter_affineSpan_eq_of_isFace`, `not_mem_face_of_mem_framePolytope`,
  `isFrame_subframe_facetIndices_of_not_mem_affineSpan`,
  `isFrame_subframe_facetIndices_of_zero_mem`, `lem_zero_counterexample`.
* Omnidirectionality and facet cones: `IsOmnidirectional`, `IsOmnidirectional.isFullDimensional`,
  `IsOmnidirectional.zero_not_mem_face`, `IsOmnidirectional.zero_not_mem_affineSpan_facet`,
  `facetCone`, `convex_facetCone`, `isClosed_facetCone`, `exists_isFacet_mem_facetIndices`,
  `iUnion_facetIndices_eq_univ`, `exists_isFacet_mem_facetCone`, `iUnion_facetCone_eq_univ`,
  `IsOmnidirectional.isFrame_subframe_facetIndices`,
  `IsOmnidirectional.exists_strict_separating_hyperplane`.
* Implementation matrices: `vertexFacetIncidence`, `homogeneousWeightMatrix`.

## Source correspondence

Corresponds to `camera_ready.tex` (`arXiv:2307.09672v1`,
Sections 4 and 4.5, and Appendix A.2): Eq. (7), Eq. (8),
Eq. (9), Lemma 4.1, omnidirectionality, Lemma 4.2, the
strict facet-separation inequalities, and the incidence and homogeneous weight matrices `V_X` and
`C_{hom}`.

## Formalization Notes

* Facet frame lemma (`camera_ready.tex:442–444, 1120–1134`, Lemma 4.1): the literal
  assumption `0 ∉ F` does not imply that `X_{I_F}` is a frame when `0 ∉ P_X` and `0 ∈ aff(F)`
  (`lem_zero_counterexample` on `EuclideanSpace ℝ (Fin 3)`). Adding `(0 : E) ∉ affineSpan ℝ F`
  (or `(0 : E) ∈ framePolytope X`) repairs the statement
  (`isFrame_subframe_facetIndices_of_not_mem_affineSpan`,
  `isFrame_subframe_facetIndices_of_zero_mem`).
-/

public section

namespace Papers.arxiv_2307_09672

noncomputable section

open Module (finrank)
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Frame Polytopes and Vertex-Facet Index Sets -/

section FramePolytopeAndIndices

/-- The convex polytope `convexHull ℝ (Set.range X)` spanned by a family of vectors `X`. -/
@[expose, nolint defsWithUnderscore]
def framePolytope {E ι : Type*} [AddCommGroup E] [Module ℝ E] (X : ι → E) : Set E :=
  convexHull ℝ (Set.range X)

/-- Definitional equation for `framePolytope`. -/
theorem framePolytope_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] (X : ι → E) :
    framePolytope X = convexHull ℝ (Set.range X) := rfl

/-- The range of `X` is contained in `framePolytope X`. -/
theorem subset_framePolytope {E ι : Type*} [AddCommGroup E] [Module ℝ E] (X : ι → E) :
    Set.range X ⊆ framePolytope X :=
  subset_convexHull ℝ (Set.range X)

/-- Every vector `X i` belongs to `framePolytope X`. -/
theorem mem_framePolytope {E ι : Type*} [AddCommGroup E] [Module ℝ E] (X : ι → E) (i : ι) :
    X i ∈ framePolytope X :=
  subset_framePolytope X ⟨i, rfl⟩

/-- `framePolytope X` is convex. -/
theorem convex_framePolytope {E ι : Type*} [AddCommGroup E] [Module ℝ E] (X : ι → E) :
    Convex ℝ (framePolytope X) :=
  convex_convexHull ℝ (Set.range X)

/-- For a finite index type `ι`, `framePolytope X` is a convex polytope. -/
theorem isPolytope_framePolytope {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    (X : ι → E) : Convex.IsPolytope (framePolytope X) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine Convex.isPolytope_iff.mpr ⟨Finset.univ.image X, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, framePolytope_def]

/-- For a finite index type `ι` in a real normed space, `framePolytope X` is compact. -/
theorem isCompact_framePolytope {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (X : ι → E) : IsCompact (framePolytope X) :=
  (isPolytope_framePolytope X).isCompact

/-- For a finite index type `ι` in a real normed space, `framePolytope X` is closed. -/
theorem isClosed_framePolytope {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (X : ι → E) : IsClosed (framePolytope X) :=
  (isCompact_framePolytope X).isClosed

/-- Membership in `framePolytope X` as a finite convex combination of `X`. -/
theorem mem_framePolytope_iff_convexCombo {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {X : ι → E} {x : E} :
    x ∈ framePolytope X ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • X i = x := by
  classical
  constructor
  · intro hx
    rw [framePolytope_def, convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
    refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hw0 i hi
      · exact le_rfl
    · simpa [Finset.sum_ite_mem] using hw1
    · rw [Finset.affineCombination_eq_linear_combination s X w hw1]
      simp [Finset.sum_ite_mem]
  · rintro ⟨c, hc0, hc1, rfl⟩
    exact mem_convexHull_of_exists_fintype c X hc0 hc1 (fun i ↦ ⟨i, rfl⟩) rfl

/-- If every vector `X i` has norm at most `r`, then `framePolytope X ⊆ Metric.closedBall 0 r`. -/
theorem framePolytope_subset_closedBall {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} {r : ℝ} (hX : ∀ i, ‖X i‖ ≤ r) :
    framePolytope X ⊆ Metric.closedBall 0 r := by
  refine convexHull_min ?_ (convex_closedBall 0 r)
  rintro _ ⟨i, rfl⟩
  exact mem_closedBall_zero_iff.mpr (hX i)

/-- If every vector `X i` has unit norm, then `framePolytope X ⊆ Metric.closedBall 0 1`. -/
theorem framePolytope_subset_unitClosedBall {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} (hunit : ∀ i, ‖X i‖ = 1) :
    framePolytope X ⊆ Metric.closedBall 0 1 :=
  framePolytope_subset_closedBall fun i ↦ (hunit i).le

/-- The vertex index set `{i : ι | X i ∈ F}` associated with a subset `F`. -/
@[expose, nolint defsWithUnderscore]
def facetIndices {E ι : Type*} [Fintype ι] (X : ι → E) (F : Set E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ X i ∈ F

/-- Definitional equation for `facetIndices`. -/
theorem facetIndices_def {E ι : Type*} [Fintype ι] (X : ι → E) (F : Set E) :
    facetIndices X F = by classical exact Finset.univ.filter fun i ↦ X i ∈ F := rfl

/-- Membership characterization for `facetIndices`. -/
@[simp, grind =]
theorem mem_facetIndices {E ι : Type*} [Fintype ι] {X : ι → E} {F : Set E} {i : ι} :
    i ∈ facetIndices X F ↔ X i ∈ F := by
  classical
  simp [facetIndices_def]

private lemma range_inter_eq_image_facetIndices {E ι : Type*} [Fintype ι]
    (X : ι → E) (F : Set E) :
    Set.range X ∩ F = X '' (facetIndices X F : Set ι) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, mem_facetIndices]
  exact ⟨fun ⟨⟨i, hi⟩, hyF⟩ ↦ ⟨i, hi.symm ▸ hyF, hi⟩, fun ⟨i, hXi, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hXi⟩⟩

/-- Every face `F` of `framePolytope X` is the convex hull of `X '' facetIndices X F`. -/
theorem face_eq_convexHull_facetIndices {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Fintype ι] {X : ι → E} {F : Set E}
    (hF : Convex.IsFace (framePolytope X) F) :
    F = convexHull ℝ (X '' (facetIndices X F : Set ι)) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min ?_ (hF.convex (convex_framePolytope X)))
  · rw [← range_inter_eq_image_facetIndices]
    exact hF.isExtreme.convexHull_inter_subset Set.Subset.rfl ⟨hF.subset hx, hx⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact mem_facetIndices.mp (Finset.mem_coe.mp hi)

/-- Every face `F` of `framePolytope X` equals `framePolytope (subframe X (facetIndices X F))`. -/
theorem face_eq_framePolytope_subframe {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Fintype ι] {X : ι → E} {F : Set E}
    (hF : Convex.IsFace (framePolytope X) F) :
    F = framePolytope (subframe X (facetIndices X F)) := by
  conv_lhs => rw [face_eq_convexHull_facetIndices hF]
  rw [framePolytope_def, range_subframe]

/-- Every nonempty face `F` of `framePolytope X` has a nonempty vertex index set. -/
theorem facetIndices_nonempty {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype ι] {X : ι → E} {F : Set E} (hF : Convex.IsFace (framePolytope X) F)
    (hFne : F.Nonempty) : (facetIndices X F).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hFeq := face_eq_convexHull_facetIndices hF
  rw [hemp, Finset.coe_empty, Set.image_empty, convexHull_empty] at hFeq
  obtain ⟨x, hx⟩ := hFne
  rw [hFeq] at hx
  exact hx

private lemma sum_eq_sum_coe {ι M : Type*} [Fintype ι] [AddCommMonoid M] (L : Finset ι)
    (g : ι → M) (f : L → M) (h_in : ∀ i : L, g i.1 = f i) (h_out : ∀ i ∉ L, g i = 0) :
    ∑ i : ι, g i = ∑ i : L, f i := by
  have hsub : ∑ i : ι, g i = ∑ i ∈ L, g i :=
    (Finset.sum_subset (Finset.subset_univ L) fun i _ hi ↦ h_out i hi).symm
  rw [hsub, ← Finset.sum_coe_sort L g]
  exact Finset.sum_congr rfl fun i _ ↦ h_in i

/-- Convex-combination characterization of membership in a face `F` of `framePolytope X`. -/
theorem mem_face_iff_convexCombo {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype ι] {X : ι → E} {F : Set E} (hF : Convex.IsFace (framePolytope X) F) {x : E} :
    x ∈ F ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i ∉ facetIndices X F, c i = 0) ∧
        ∑ i, c i = 1 ∧ ∑ i, c i • X i = x := by
  classical
  have hF' := face_eq_framePolytope_subframe hF
  constructor
  · intro hx
    rw [hF', mem_framePolytope_iff_convexCombo] at hx
    obtain ⟨c', hc0, hc1, hcx⟩ := hx
    let c : ι → ℝ := fun i ↦ if hi : i ∈ facetIndices X F then c' ⟨i, hi⟩ else 0
    refine ⟨c, fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · dsimp [c]
      split_ifs with hi
      · exact hc0 ⟨i, hi⟩
      · exact le_rfl
    · dsimp [c]; simp [hi]
    · rw [sum_eq_sum_coe (facetIndices X F) c c'
        (fun i ↦ by dsimp [c]; simp [i.2])
        (fun i hi ↦ by dsimp [c]; simp [hi]), hc1]
    · rw [sum_eq_sum_coe (facetIndices X F) (fun i ↦ c i • X i)
        (fun i ↦ c' i • subframe X (facetIndices X F) i)
        (fun i ↦ by dsimp [c]; simp [i.2])
        (fun i hi ↦ by dsimp [c]; simp [hi]), hcx]
  · rintro ⟨c, hc0, hc_out, hc1, hcx⟩
    rw [hF', mem_framePolytope_iff_convexCombo]
    refine ⟨fun i ↦ c i.1, fun i ↦ hc0 i.1, ?_, ?_⟩
    · rw [← sum_eq_sum_coe (facetIndices X F) c (fun i ↦ c i.1) (fun _ ↦ rfl) hc_out, hc1]
    · rw [← sum_eq_sum_coe (facetIndices X F) (fun i ↦ c i • X i)
        (fun i ↦ c i.1 • subframe X (facetIndices X F) i)
        (fun _ ↦ rfl) (fun i hi ↦ by rw [hc_out i hi, zero_smul]), hcx]

/-- The affine span of a face `F` of `framePolytope X` equals the affine span of its vertices
`X '' facetIndices X F`. -/
theorem affineSpan_face_eq_affineSpan_facetIndices {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Fintype ι] {X : ι → E} {F : Set E}
    (hF : Convex.IsFace (framePolytope X) F) :
    affineSpan ℝ F = affineSpan ℝ (X '' (facetIndices X F : Set ι)) := by
  conv_lhs => rw [face_eq_convexHull_facetIndices hF]
  rw [affineSpan_convexHull]

end FramePolytopeAndIndices

/-! ### Hyperplane Characterization and Repaired Facet-Frame Lemma -/

section HyperplaneAndLemZero

/-- Hyperplane representation of any nonempty proper face of `framePolytope X`. -/
theorem exists_hyperplane_eq_face {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : ι → E} {F : Set E} (hF : Convex.IsFace (framePolytope X) F)
    (hFne : F.Nonempty) (hFP : F ≠ framePolytope X) :
    ∃ (a : E) (b : ℝ), a ≠ 0 ∧ (∀ y ∈ framePolytope X, ⟪a, y⟫_ℝ ≤ b) ∧
      F = {x ∈ framePolytope X | ⟪a, x⟫_ℝ = b} := by
  obtain ⟨a, ha⟩ := (Convex.isFace_iff_exists_supportFaceSet hFne).mp hF
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, Convex.supportFaceSet_zero] at ha
    exact hFP ha
  obtain ⟨x₀, hx₀F⟩ := hFne
  have hx₀_supp : x₀ ∈ Convex.supportFaceSet (framePolytope X) a := ha ▸ hx₀F
  have hcomm (z : E) : ⟪a, z⟫_ℝ = ⟪z, a⟫_ℝ := real_inner_comm z a
  refine ⟨a, ⟪a, x₀⟫_ℝ, ha_ne, fun y hyP ↦ ?_, ?_⟩
  · rw [hcomm y, hcomm x₀]
    exact (Convex.mem_supportFaceSet_iff.mp hx₀_supp).2 y hyP
  · ext x
    rw [ha, Convex.mem_supportFaceSet_iff]
    refine ⟨fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm ?_ ?_⟩, fun ⟨hxP, hax⟩ ↦ ⟨hxP, fun y hyP ↦ ?_⟩⟩
    · rw [hcomm x, hcomm x₀]
      exact (Convex.mem_supportFaceSet_iff.mp hx₀_supp).2 x hxP
    · rw [hcomm x, hcomm x₀]
      exact hmax x₀ (Convex.supportFaceSet_subset _ _ hx₀_supp)
    · rw [← hcomm x, hax, hcomm x₀]
      exact (Convex.mem_supportFaceSet_iff.mp hx₀_supp).2 y hyP

/-- Hyperplane representation of any facet of `framePolytope X`. -/
theorem exists_hyperplane_eq_of_isFacet {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : ι → E} {F : Set E}
    (hF : Convex.IsFacet (framePolytope X) F) :
    ∃ (a : E) (b : ℝ), a ≠ 0 ∧ (∀ y ∈ framePolytope X, ⟪a, y⟫_ℝ ≤ b) ∧
      F = {x ∈ framePolytope X | ⟪a, x⟫_ℝ = b} :=
  exists_hyperplane_eq_face hF.isFace hF.nonempty hF.ne

/-- For any nonempty face `F` of `P`, `P ∩ affineSpan ℝ F = F`. -/
theorem inter_affineSpan_eq_of_isFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty) :
    P ∩ affineSpan ℝ F = F := by
  refine Set.Subset.antisymm ?_ fun x hxF ↦ ⟨hF.subset hxF, subset_affineSpan ℝ F hxF⟩
  obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hF) hFne
  obtain ⟨x₀, hx₀F⟩ := hFne
  have hx₀_max := (hl ▸ hx₀F : x₀ ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x})
  have hl_const : Set.EqOn (l.toLinearMap.toAffineMap) (AffineMap.const ℝ E (l x₀)) F :=
    fun x hxF ↦ by
      have hx_max := (hl ▸ hxF : x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x})
      exact le_antisymm (hx₀_max.2 x hx_max.1) (hx_max.2 x₀ hx₀_max.1)
  rintro z ⟨hzP, hzA⟩
  have hlz : l z = l x₀ := by
    have heq := AffineMap.eqOn_affineSpan hl_const hzA
    simpa using heq
  rw [hl]
  exact ⟨hzP, fun y hyP ↦ hlz ▸ hx₀_max.2 y hyP⟩

/-- If `0 ∈ P` and `0 ∉ F` for a nonempty face `F` of `P`, then `0 ∉ affineSpan ℝ F`. -/
theorem not_mem_face_of_mem_framePolytope {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty)
    (h0P : (0 : E) ∈ P) (h0F : (0 : E) ∉ F) :
    (0 : E) ∉ affineSpan ℝ F := fun h0A ↦
  h0F ((inter_affineSpan_eq_of_isFace hF hFne) ▸ ⟨h0P, h0A⟩)

/-- **Repaired facet-frame lemma**: if `framePolytope X` is full-dimensional, `F` is a facet of
`framePolytope X`, and `0 ∉ affineSpan ℝ F`, then `subframe X (facetIndices X F)` is a frame. -/
theorem isFrame_subframe_facetIndices_of_not_mem_affineSpan {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {F : Set E}
    (hfull : Convex.IsFullDimensional (framePolytope X))
    (hF : Convex.IsFacet (framePolytope X) F) (h0A : (0 : E) ∉ affineSpan ℝ F) :
    FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) := by
  rw [isFrame_subframe_iff_span]
  set S : Set E := X '' (facetIndices X F : Set ι)
  obtain ⟨i₀, hi₀⟩ := facetIndices_nonempty hF.isFace hF.nonempty
  let s₀ : E := X i₀
  have hs₀ : s₀ ∈ S := Set.mem_image_of_mem X hi₀
  have haffS : affineSpan ℝ S = affineSpan ℝ F :=
    (affineSpan_face_eq_affineSpan_facetIndices hF.isFace).symm
  have h0S : (0 : E) ∉ affineSpan ℝ S := haffS ▸ h0A
  have hvec_le : vectorSpan ℝ S ≤ Submodule.span ℝ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hs₀_not : s₀ ∉ vectorSpan ℝ S := by
    intro hs₀_mem
    have hneg : (-s₀) ∈ (affineSpan ℝ S).direction := by
      rw [direction_affineSpan]
      exact (vectorSpan ℝ S).neg_mem hs₀_mem
    have h0_mem : (-s₀) +ᵥ s₀ ∈ affineSpan ℝ S :=
      AffineSubspace.vadd_mem_of_mem_direction hneg (subset_affineSpan ℝ S hs₀)
    rw [vadd_eq_add, neg_add_cancel] at h0_mem
    exact h0S h0_mem
  have hvec_lt : vectorSpan ℝ S < Submodule.span ℝ S :=
    lt_of_le_of_ne hvec_le fun heq ↦ hs₀_not (heq ▸ Submodule.subset_span hs₀)
  have hfin_lt : finrank ℝ (vectorSpan ℝ S) < finrank ℝ (Submodule.span ℝ S) :=
    Submodule.finrank_lt_finrank_of_lt hvec_lt
  have hdirS : vectorSpan ℝ S = vectorSpan ℝ F := by
    rw [← direction_affineSpan, haffS, direction_affineSpan]
  have hdirP : vectorSpan ℝ (framePolytope X) = ⊤ := by
    rw [← direction_affineSpan, Convex.isFullDimensional_iff.mp hfull,
      AffineSubspace.direction_top]
  have hfinF : finrank ℝ (vectorSpan ℝ S) + 1 = finrank ℝ E := by
    rw [hdirS]
    have hfac := hF.finrank_vectorSpan
    rwa [hdirP, finrank_top] at hfac
  have hleE : finrank ℝ (Submodule.span ℝ S) ≤ finrank ℝ E := Submodule.finrank_le _
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **Repaired facet-frame corollary**: if `framePolytope X` is full-dimensional and contains `0`,
and `F` is a facet of `framePolytope X` with `0 ∉ F`, then `subframe X (facetIndices X F)` is a
frame. -/
theorem isFrame_subframe_facetIndices_of_zero_mem {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {F : Set E}
    (hfull : Convex.IsFullDimensional (framePolytope X)) (h0P : (0 : E) ∈ framePolytope X)
    (hF : Convex.IsFacet (framePolytope X) F) (h0F : (0 : E) ∉ F) :
    FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) :=
  isFrame_subframe_facetIndices_of_not_mem_affineSpan hfull hF
    (not_mem_face_of_mem_framePolytope hF.isFace hF.nonempty h0P h0F)

private def lemZeroCounterX : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![3 / 5, 4 / 5, 0],
    WithLp.toLp 2 ![3 / 5, -(4 / 5), 0],
    WithLp.toLp 2 ![0, 0, 1]]

/-- Counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the unguarded facet-frame claim:
a unit-norm full-dimensional frame `X` admits a facet `F` with `0 ∉ F` (and `0 ∈ aff(F)`) whose
facet subframe `subframe X (facetIndices X F)` is not a frame. -/
theorem lem_zero_counterexample :
    ∃ (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) (F : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, ‖X i‖ = 1) ∧ FiniteFrame.IsFrame ℝ X ∧
        Convex.IsFullDimensional (framePolytope X) ∧
        Convex.IsFacet (framePolytope X) F ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∉ F ∧
        ¬ FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) := by
  let X := lemZeroCounterX
  let P := framePolytope X
  let F : Set (EuclideanSpace ℝ (Fin 3)) := {p ∈ P | p 2 = 0}
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hunit : ∀ i, ‖X i‖ = 1 := fun i ↦ by
    fin_cases i <;> rw [EuclideanSpace.norm_eq] <;>
      simp [X, lemZeroCounterX, Fin.sum_univ_three] <;> norm_num
  have hx0_mem : X 0 ∈ P := mem_framePolytope X 0
  have hx1_mem : X 1 ∈ P := mem_framePolytope X 1
  have hx2_mem : X 2 ∈ P := mem_framePolytope X 2
  have hx3_mem : X 3 ∈ P := mem_framePolytope X 3
  have he0_eq : e₀ = X 0 := by ext j; fin_cases j <;> simp [e₀, X, lemZeroCounterX]
  have he2_eq : e₂ = X 3 := by ext j; fin_cases j <;> simp [e₂, X, lemZeroCounterX]
  have he1_eq : e₁ = (5 / 8 : ℝ) • (X 1 - X 2) := by
    ext j; fin_cases j <;> simp [e₁, X, lemZeroCounterX]; norm_num
  have he0_vsub : e₀ = (-5 / 4 : ℝ) • ((X 1 - X 0) + (X 2 - X 0)) := by
    ext j; fin_cases j <;> simp [e₀, X, lemZeroCounterX]; norm_num
  have he1_vsub : e₁ = (5 / 8 : ℝ) • ((X 1 - X 0) - (X 2 - X 0)) := by
    ext j; fin_cases j <;> simp [e₁, X, lemZeroCounterX]; norm_num
  have he2_vsub : e₂ = (X 3 - X 0) + e₀ := by
    ext j; fin_cases j <;> simp [e₂, e₀, X, lemZeroCounterX]
  have hspan_top : Submodule.span ℝ (Set.range X) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
      ext j; fin_cases j <;> simp [e₀, e₁, e₂]
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (he0_eq ▸ Submodule.subset_span ⟨0, rfl⟩)
    · rw [he1_eq]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩)))
    · exact Submodule.smul_mem _ _ (he2_eq ▸ Submodule.subset_span ⟨3, rfl⟩)
  have hframe : FiniteFrame.IsFrame ℝ X :=
    FiniteFrame.isFrame_iff_span_range_eq_top.mpr hspan_top
  have hvecP_top : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
      ext j; fin_cases j <;> simp [e₀, e₁, e₂]
    have h01 : X 1 - X 0 ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx1_mem hx0_mem
    have h02 : X 2 - X 0 ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx2_mem hx0_mem
    have h03 : X 3 - X 0 ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx3_mem hx0_mem
    have he0m : e₀ ∈ vectorSpan ℝ P :=
      he0_vsub ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ h01 h02)
    have he1m : e₁ ∈ vectorSpan ℝ P :=
      he1_vsub ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ h01 h02)
    have he2m : e₂ ∈ vectorSpan ℝ P := he2_vsub ▸ Submodule.add_mem _ h03 he0m
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0m)
      (Submodule.smul_mem _ _ he1m)) (Submodule.smul_mem _ _ he2m)
  have hfull : Convex.IsFullDimensional P := by
    rw [Convex.isFullDimensional_iff]
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨X 0, subset_affineSpan ℝ P hx0_mem⟩).mp (by rwa [direction_affineSpan])
  have hP_nonneg : ∀ p ∈ P, 0 ≤ p 2 := fun p hp ↦ by
    have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 3) | 0 ≤ q 2} :=
      (convex_Ici 0).linear_preimage (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
    refine convexHull_min ?_ hconv hp
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [X, lemZeroCounterX]
  have hP_pos : ∀ p ∈ P, (3 / 5 : ℝ) ≤ p 0 + p 2 := fun p hp ↦ by
    let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 3)).toLinearMap +
        (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
    have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 3) | (3 / 5 : ℝ) ≤ q 0 + q 2} :=
      (convex_Ici (3 / 5 : ℝ)).linear_preimage φ
    refine convexHull_min ?_ hconv hp
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [X, lemZeroCounterX] <;> norm_num
  have hF_supp : F = Convex.supportFaceSet P (-e₂) := by
    ext p
    have hinner (q : EuclideanSpace ℝ (Fin 3)) : ⟪q, -e₂⟫_ℝ = -q 2 := by
      simp [e₂, inner_neg_right, EuclideanSpace.inner_single_right]
    simp only [F, Set.mem_sep_iff, Convex.mem_supportFaceSet_iff, hinner]
    refine and_congr_right fun hpP ↦ ⟨fun hp2 y hyP ↦ ?_, fun hmax ↦ ?_⟩
    · linarith [hP_nonneg y hyP]
    · have h0 := hmax (X 0) hx0_mem
      have hx02 : (X 0) 2 = 0 := by simp [X, lemZeroCounterX]
      linarith [hP_nonneg p hpP]
  have hF_face : Convex.IsFace P F := hF_supp ▸ Convex.isFace_supportFaceSet P (-e₂)
  have hx0F : X 0 ∈ F := ⟨hx0_mem, by simp [X, lemZeroCounterX]⟩
  have hx1F : X 1 ∈ F := ⟨hx1_mem, by simp [X, lemZeroCounterX]⟩
  have hx2F : X 2 ∈ F := ⟨hx2_mem, by simp [X, lemZeroCounterX]⟩
  have hvecF : vectorSpan ℝ F = Submodule.span ℝ {e₀, e₁} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, haF, b, hbF, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_pair]
      refine ⟨a 0 - b 0, a 1 - b 1, ?_⟩
      ext j
      fin_cases j <;> simp [e₀, e₁, haF.2, hbF.2]
    · have h01 : X 1 - X 0 ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx1F hx0F
      have h02 : X 2 - X 0 ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx2F hx0F
      rintro v (rfl | rfl)
      · exact he0_vsub ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ h01 h02)
      · exact he1_vsub ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ h01 h02)
  have hdimF : finrank ℝ (vectorSpan ℝ F) = 2 := by
    rw [hvecF]
    have hind : LinearIndependent ℝ ![e₀, e₁] := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      rw [Fin.sum_univ_two] at hc
      have hj := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q ⟨i.1, by omega⟩) hc
      fin_cases i <;> simpa [e₀, e₁] using hj
    have hrange : Set.range ![e₀, e₁] = {e₀, e₁} := by ext v; simp; tauto
    rw [← hrange, finrank_span_eq_card hind, Fintype.card_fin]
  have hfacet : Convex.IsFacet P F := by
    rw [Convex.isFacet_iff_finrank_vectorSpan, hdimF, hvecP_top, finrank_top,
      finrank_euclideanSpace_fin]
    exact ⟨hF_face, ⟨X 0, hx0F⟩, rfl⟩
  have h0_not_F : (0 : EuclideanSpace ℝ (Fin 3)) ∉ F := fun h0F ↦ by
    have h35 := hP_pos 0 h0F.1
    norm_num at h35
  have hnot_frame : ¬ FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) := by
    intro hsub
    obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hsub
    have hlow := hAB.lower_bound e₂
    rw [sum_norm_inner_sq_subframe] at hlow
    have hsum0 : ∑ i ∈ facetIndices X F, ‖⟪X i, e₂⟫_ℝ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiF : (X i) 2 = 0 := (mem_facetIndices.mp hi).2
      have hin : ⟪X i, e₂⟫_ℝ = 0 := by simp [e₂, EuclideanSpace.inner_single_right, hiF]
      rw [hin, norm_zero, sq, mul_zero]
    have he2_norm : ‖e₂‖ = 1 := by simp [e₂]
    rw [hsum0, he2_norm, one_pow, mul_one] at hlow
    linarith [hAB.pos_lower]
  exact ⟨X, F, hunit, hframe, hfull, hfacet, h0_not_F, hnot_frame⟩

end HyperplaneAndLemZero

/-! ### Omnidirectionality, Facet Cones, and Covering Properties -/

section Omnidirectional

/-- A family of vectors `X : ι → E` is **omnidirectional** if `0 ∈ interior (framePolytope X)`. -/
@[expose, nolint defsWithUnderscore]
def IsOmnidirectional {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (X : ι → E) : Prop :=
  (0 : E) ∈ interior (framePolytope X)

/-- Definitional equation for `IsOmnidirectional`. -/
theorem isOmnidirectional_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (X : ι → E) : IsOmnidirectional X = ((0 : E) ∈ interior (framePolytope X)) := rfl

/-- Membership characterization for `IsOmnidirectional`. -/
@[simp, grind =]
theorem isOmnidirectional_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {X : ι → E} : IsOmnidirectional X ↔ (0 : E) ∈ interior (framePolytope X) := Iff.rfl

/-- If `X` is omnidirectional, then `0 ∈ framePolytope X`. -/
theorem IsOmnidirectional.zero_mem_framePolytope {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {X : ι → E} (h : IsOmnidirectional X) :
    (0 : E) ∈ framePolytope X :=
  interior_subset h

/-- If `X` is omnidirectional, then `interior (framePolytope X)` is nonempty. -/
theorem IsOmnidirectional.nonempty_interior {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {X : ι → E} (h : IsOmnidirectional X) :
    (interior (framePolytope X)).Nonempty :=
  ⟨0, h⟩

/-- If `X` is omnidirectional, then the index type `ι` is nonempty. -/
theorem IsOmnidirectional.nonempty_index {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {X : ι → E} (h : IsOmnidirectional X) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h0 := h.zero_mem_framePolytope
  rw [framePolytope_def, Set.range_eq_empty, convexHull_empty] at h0
  exact h0

/-- If `X` is omnidirectional and consists of unit vectors, then `E` is nontrivial. -/
theorem IsOmnidirectional.nontrivial_of_norm_eq_one {E ι : Type*} [NormedAddCommGroup E]
    [Module ℝ E] {X : ι → E} (h : IsOmnidirectional X) (hunit : ∀ i, ‖X i‖ = 1) :
    Nontrivial E := by
  obtain ⟨i⟩ := h.nonempty_index
  refine ⟨⟨X i, 0, fun heq ↦ ?_⟩⟩
  have hn := hunit i
  rw [heq, norm_zero] at hn
  norm_num at hn

/-- If `X` is omnidirectional and consists of unit vectors in finite dimension, then
`0 < finrank ℝ E`. -/
theorem IsOmnidirectional.finrank_pos_of_norm_eq_one {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : ι → E} (h : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) : 0 < finrank ℝ E := by
  have hnt := h.nontrivial_of_norm_eq_one hunit
  exact Module.finrank_pos

/-- If `X` is omnidirectional in a real normed space, then `framePolytope X` is full-dimensional.
-/
theorem IsOmnidirectional.isFullDimensional {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} (h : IsOmnidirectional X) :
    Convex.IsFullDimensional (framePolytope X) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h
  have hvec : vectorSpan ℝ (framePolytope X) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have htp : 0 < t := div_pos hr (by positivity)
    have hmem : t • v ∈ framePolytope X := interior_subset <| hball <| by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg htp.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
      nlinarith [norm_nonneg v]
    have hsub : t • v ∈ vectorSpan ℝ (framePolytope X) := by
      simpa using vsub_mem_vectorSpan ℝ hmem h.zero_mem_framePolytope
    simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ (framePolytope X)).smul_mem t⁻¹ hsub
  rw [Convex.isFullDimensional_iff]
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨0, subset_affineSpan ℝ _ h.zero_mem_framePolytope⟩).mp (by rwa [direction_affineSpan])

/-- If `X` is omnidirectional, then `0` does not lie on any proper face of `framePolytope X`. -/
theorem IsOmnidirectional.zero_not_mem_face {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} (h : IsOmnidirectional X) {F : Set E}
    (hF : Convex.IsFace (framePolytope X) F) (hFP : F ≠ framePolytope X) :
    (0 : E) ∉ F := fun h0F ↦
  hFP (IsExposed.eq_of_mem_intrinsicInterior hF h0F (interior_subset_intrinsicInterior h))

/-- If `X` is omnidirectional, then `0` does not lie on any facet of `framePolytope X`. -/
theorem IsOmnidirectional.zero_not_mem_facet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} (h : IsOmnidirectional X) {F : Set E}
    (hF : Convex.IsFacet (framePolytope X) F) : (0 : E) ∉ F :=
  h.zero_not_mem_face hF.isFace hF.ne

/-- If `X` is omnidirectional, then `0` does not lie in the affine span of any facet of
`framePolytope X`. -/
theorem IsOmnidirectional.zero_not_mem_affineSpan_facet {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : ι → E} (h : IsOmnidirectional X) {F : Set E}
    (hF : Convex.IsFacet (framePolytope X) F) : (0 : E) ∉ affineSpan ℝ F :=
  not_mem_face_of_mem_framePolytope hF.isFace hF.nonempty h.zero_mem_framePolytope
    (h.zero_not_mem_facet hF)

/-- The nonnegative cone `{t • p | t ≥ 0, p ∈ F}` generated by a subset `F`. -/
@[expose, nolint defsWithUnderscore]
def facetCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (F : Set E) : Set E :=
  {y : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ F, y = t • p}

/-- Definitional equation for `facetCone`. -/
theorem facetCone_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (F : Set E) :
    facetCone F = {y : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ F, y = t • p} := rfl

/-- Membership characterization for `facetCone`. -/
@[simp, grind =]
theorem mem_facetCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {F : Set E} {y : E} :
    y ∈ facetCone F ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ F, y = t • p := Iff.rfl

/-- `0 ∈ facetCone F` whenever `F` is nonempty. -/
theorem zero_mem_facetCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {F : Set E}
    (hF : F.Nonempty) : (0 : E) ∈ facetCone F := by
  obtain ⟨p, hp⟩ := hF
  exact ⟨0, le_rfl, p, hp, (zero_smul ℝ p).symm⟩

/-- `F ⊆ facetCone F`. -/
theorem subset_facetCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (F : Set E) :
    F ⊆ facetCone F :=
  fun p hp ↦ ⟨1, zero_le_one, p, hp, (one_smul ℝ p).symm⟩

/-- Nonnegative scalar multiplication preserves `facetCone F`. -/
theorem smul_mem_facetCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {F : Set E} {r : ℝ}
    (hr : 0 ≤ r) {y : E} (hy : y ∈ facetCone F) : r • y ∈ facetCone F := by
  obtain ⟨t, ht, p, hp, rfl⟩ := mem_facetCone.mp hy
  exact ⟨r * t, mul_nonneg hr ht, p, hp, (mul_smul r t p).symm⟩

/-- `facetCone F` is convex whenever `F` is convex. -/
theorem convex_facetCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {F : Set E}
    (hF : Convex ℝ F) : Convex ℝ (facetCone F) := by
  rintro _ ⟨t₁, ht₁, p₁, hp₁, rfl⟩ _ ⟨t₂, ht₂, p₂, hp₂, rfl⟩ a b ha hb _
  let s : ℝ := a * t₁ + b * t₂
  have hs : 0 ≤ s := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · have hat₁ : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    have hbt₂ : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    refine ⟨0, le_rfl, p₁, hp₁, ?_⟩
    simp only [smul_smul, hat₁, hbt₂, zero_smul, add_zero]
  · refine ⟨s, hs, (a * t₁ / s) • p₁ + (b * t₂ / s) • p₂, hF hp₁ hp₂ ?_ ?_ ?_, ?_⟩
    · exact div_nonneg (mul_nonneg ha ht₁) hs
    · exact div_nonneg (mul_nonneg hb ht₂) hs
    · rw [← add_div, div_self hs_pos.ne']
    · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
        mul_div_cancel₀ _ hs_pos.ne']

/-- If `F` is compact and does not contain `0`, then `facetCone F` is closed. -/
theorem isClosed_facetCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Set E}
    (hF : IsCompact F) (h0F : (0 : E) ∉ F) : IsClosed (facetCone F) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y_seq y hy_mem hy_lim
  choose t ht p hp hy_eq using fun n ↦ mem_facetCone.mp (hy_mem n)
  obtain ⟨p₀, hp₀F, φ, hφ_mono, hp_lim⟩ := hF.tendsto_subseq hp
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ h0F (h0 ▸ hp₀F)
  have hnorm_p₀ : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀_ne
  have hy_sub : Filter.Tendsto (y_seq ∘ φ) Filter.atTop (nhds y) :=
    hy_lim.comp hφ_mono.tendsto_atTop
  have hp_norm : Filter.Tendsto (fun k ↦ ‖p (φ k)‖) Filter.atTop (nhds ‖p₀‖) := hp_lim.norm
  have hy_norm : Filter.Tendsto (fun k ↦ ‖y_seq (φ k)‖) Filter.atTop (nhds ‖y‖) := hy_sub.norm
  have hev_pos : ∀ᶠ k in Filter.atTop, 0 < ‖p (φ k)‖ :=
    hp_norm.eventually (Ioi_mem_nhds hnorm_p₀)
  have ht_lim : Filter.Tendsto (t ∘ φ) Filter.atTop (nhds (‖y‖ / ‖p₀‖)) := by
    refine (hy_norm.div hp_norm hnorm_p₀.ne').congr' ?_
    filter_upwards [hev_pos] with k hk
    have hyn : ‖y_seq (φ k)‖ = t (φ k) * ‖p (φ k)‖ := by
      rw [hy_eq (φ k), norm_smul, Real.norm_of_nonneg (ht (φ k))]
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [hyn, mul_div_cancel_right₀ _ hk.ne']
  have htp_lim : Filter.Tendsto (fun k ↦ y_seq (φ k)) Filter.atTop
      (nhds ((‖y‖ / ‖p₀‖) • p₀)) := by
    simpa [Function.comp_apply, hy_eq] using ht_lim.smul hp_lim
  have hy_val : y = (‖y‖ / ‖p₀‖) • p₀ := tendsto_nhds_unique hy_sub htp_lim
  exact ⟨‖y‖ / ‖p₀‖, div_nonneg (norm_nonneg y) hnorm_p₀.le, p₀, hp₀F, hy_val⟩

/-- If `0 ∈ framePolytope X` and every `X i` has unit norm, then every `X i` belongs to some
facet of `framePolytope X`. -/
theorem exists_isFacet_mem_facetIndices_of_zero_mem {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E}
    (h0 : (0 : E) ∈ framePolytope X) (hunit : ∀ i, ‖X i‖ = 1) (i : ι) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧ i ∈ facetIndices X F := by
  have hsupp : Convex.supportFaceSet (framePolytope X) (X i) = {X i} := by
    ext y
    rw [Convex.mem_supportFaceSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyP, hmax⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hy_norm : ‖y‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (framePolytope_subset_unitClosedBall hunit hyP)
      have h1 : 1 ≤ ⟪y, X i⟫_ℝ := by
        have hself := hmax (X i) (mem_framePolytope X i)
        rwa [real_inner_self_eq_norm_sq, hunit i, one_pow] at hself
      have hsq : ‖y - X i‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, hunit i, one_pow]
        have hysq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm hsq (sq_nonneg _))))
    · subst hy
      refine ⟨mem_framePolytope X i, fun z hzP ↦ ?_⟩
      have hz_norm : ‖z‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (framePolytope_subset_unitClosedBall hunit hzP)
      have hcs : ⟪z, X i⟫_ℝ ≤ ‖z‖ * ‖X i‖ := real_inner_le_norm z (X i)
      rw [hunit i, mul_one] at hcs
      have hle : ⟪z, X i⟫_ℝ ≤ 1 := hcs.trans hz_norm
      rwa [real_inner_self_eq_norm_sq, hunit i, one_pow]
  have hface : Convex.IsFace (framePolytope X) ({X i} : Set E) :=
    hsupp ▸ Convex.isFace_supportFaceSet (framePolytope X) (X i)
  have hne : ({X i} : Set E) ≠ framePolytope X := fun heq ↦ by
    have h0' : (0 : E) ∈ ({X i} : Set E) := heq ▸ h0
    rw [Set.mem_singleton_iff] at h0'
    have hn := hunit i
    rw [← h0', norm_zero] at hn
    norm_num at hn
  obtain ⟨F, hF, hsub⟩ := Convex.exists_isFacet_superset (isPolytope_framePolytope X) hface
    (Set.singleton_nonempty (X i)) hne
  exact ⟨F, hF, mem_facetIndices.mpr (hsub (Set.mem_singleton (X i)))⟩

/-- **Facet vertex-covering property**: if `X` is omnidirectional and consists of unit vectors,
every index `i : ι` belongs to `facetIndices X F` for some facet `F` of `framePolytope X`. -/
theorem exists_isFacet_mem_facetIndices {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) (i : ι) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧ i ∈ facetIndices X F :=
  exists_isFacet_mem_facetIndices_of_zero_mem h_omni.zero_mem_framePolytope hunit i

/-- **Facet vertex-covering union**: if `X` is omnidirectional and consists of unit vectors, the
union of `facetIndices X F` over all facets `F` of `framePolytope X` is `Set.univ`. -/
theorem iUnion_facetIndices_eq_univ {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) :
    ⋃ F ∈ {F : Set E | Convex.IsFacet (framePolytope X) F}, (facetIndices X F : Set ι) =
      Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro i
  obtain ⟨F, hF, hi⟩ := exists_isFacet_mem_facetIndices h_omni hunit i
  exact Set.mem_biUnion hF hi

private lemma exists_isFacet_mem_facetCone_aux {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) {x : E} (hx : x ≠ 0) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧ x ∈ facetCone F := by
  classical
  let P := framePolytope X
  have hP : Convex.IsPolytope P := isPolytope_framePolytope X
  obtain ⟨u, c, hprops, hP_inter⟩ := hP.eq_iInter_facet_halfspace h_omni.nonempty_interior
  have hc_pos : ∀ F : {F : Set E // Convex.IsFacet P F}, 0 < c F := fun F ↦ by
    have h0P : (0 : E) ∈ P := h_omni.zero_mem_framePolytope
    have h0le : 0 ≤ c F := by
      rw [hP_inter, Set.mem_iInter] at h0P
      simpa using h0P F
    refine lt_of_le_of_ne h0le fun hc0 ↦ ?_
    have h0_supp : (0 : E) ∈ Convex.supportFaceSet P (u F) := by
      rw [Convex.mem_supportFaceSet_iff]
      refine ⟨h0P, fun z hzP ↦ ?_⟩
      rw [hP_inter, Set.mem_iInter] at hzP
      simpa [← hc0] using hzP F
    rw [← (hprops F).2.2.1] at h0_supp
    exact h_omni.zero_not_mem_facet F.2 h0_supp
  have hfin : Finite {F : Set E // Convex.IsFacet P F} := hP.finite_facets.to_subtype
  let _ := Fintype.ofFinite {F : Set E // Convex.IsFacet P F}
  let posFacets : Finset {F : Set E // Convex.IsFacet P F} :=
    Finset.univ.filter fun F ↦ 0 < ⟪x, u F⟫_ℝ
  have hpos_ne : posFacets.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
    have hle_zero : ∀ F : {F : Set E // Convex.IsFacet P F}, ⟪x, u F⟫_ℝ ≤ 0 := fun F ↦ by
      by_contra hlt
      exact hemp F (Finset.mem_filter.mpr ⟨Finset.mem_univ F, not_le.mp hlt⟩)
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hP.isBounded
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let t : ℝ := (max R 0 + 1) / ‖x‖
    have ht_pos : 0 < t := div_pos (by positivity) hx_norm
    have htxP : t • x ∈ P := by
      rw [hP_inter, Set.mem_iInter]
      intro F
      rw [Set.mem_ofPred_eq, real_inner_smul_left]
      exact (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hle_zero F)).trans (hc_pos F).le
    have hbd : ‖t • x‖ ≤ R := mem_closedBall_zero_iff.mp (hR htxP)
    have htnorm : ‖t • x‖ = max R 0 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      exact div_mul_cancel₀ _ hx_norm.ne'
    linarith [le_max_left R 0]
  obtain ⟨F₀, hF₀_mem, hF₀_min⟩ := Finset.exists_min_image posFacets (fun F ↦ c F / ⟪x, u F⟫_ℝ)
    hpos_ne
  have hxu₀ : 0 < ⟪x, u F₀⟫_ℝ := (Finset.mem_filter.mp hF₀_mem).2
  let t₀ : ℝ := c F₀ / ⟪x, u F₀⟫_ℝ
  have ht₀_pos : 0 < t₀ := div_pos (hc_pos F₀) hxu₀
  let p : E := t₀ • x
  have hpP : p ∈ P := by
    rw [hP_inter, Set.mem_iInter]
    intro G
    rw [Set.mem_ofPred_eq, real_inner_smul_left]
    by_cases hG : 0 < ⟪x, u G⟫_ℝ
    · have hG_mem : G ∈ posFacets := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
      have hmin := hF₀_min G hG_mem
      calc t₀ * ⟪x, u G⟫_ℝ ≤ (c G / ⟪x, u G⟫_ℝ) * ⟪x, u G⟫_ℝ :=
            mul_le_mul_of_nonneg_right hmin hG.le
        _ = c G := div_mul_cancel₀ _ hG.ne'
    · exact (mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le (not_lt.mp hG)).trans (hc_pos G).le
  have hpF₀ : p ∈ F₀.1 := by
    rw [(hprops F₀).2.2.1, Convex.mem_supportFaceSet_iff]
    refine ⟨hpP, fun y hyP ↦ ?_⟩
    rw [hP_inter, Set.mem_iInter] at hyP
    have hpy : ⟪p, u F₀⟫_ℝ = c F₀ := by
      rw [real_inner_smul_left]
      exact div_mul_cancel₀ _ hxu₀.ne'
    simpa [hpy] using hyP F₀
  refine ⟨F₀.1, F₀.2, t₀⁻¹, (inv_pos.mpr ht₀_pos).le, p, hpF₀, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]

/-- **Conical covering property (general nontrivial space)**: if `X` is omnidirectional in a
nontrivial finite-dimensional inner product space, every vector `x : E` lies in `facetCone F` for
some facet `F` of `framePolytope X`. -/
theorem exists_isFacet_mem_facetCone_of_nontrivial {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [Finite ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) (x : E) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧ x ∈ facetCone F := by
  by_cases hx : x = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨F, hF, _⟩ := exists_isFacet_mem_facetCone_aux h_omni hv
    exact ⟨F, hF, hx ▸ zero_mem_facetCone hF.nonempty⟩
  · exact exists_isFacet_mem_facetCone_aux h_omni hx

/-- **Conical covering union (general nontrivial space)**: under omnidirectionality in a nontrivial
finite-dimensional inner product space, the union of `facetCone F` over all facets `F` equals
`Set.univ`. -/
theorem iUnion_facetCone_eq_univ_of_nontrivial {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [Finite ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) :
    ⋃ F ∈ {F : Set E | Convex.IsFacet (framePolytope X) F}, facetCone F = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨F, hF, hx⟩ := exists_isFacet_mem_facetCone_of_nontrivial h_omni x
  exact Set.mem_biUnion hF hx

/-- **Conical covering property**: if `X` is omnidirectional and consists of unit vectors, every
vector `x : E` lies in `facetCone F` for some facet `F` of `framePolytope X`. -/
theorem exists_isFacet_mem_facetCone {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {X : ι → E} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) (x : E) :
    ∃ F : Set E, Convex.IsFacet (framePolytope X) F ∧ x ∈ facetCone F := by
  have _ : Nontrivial E := h_omni.nontrivial_of_norm_eq_one hunit
  exact exists_isFacet_mem_facetCone_of_nontrivial h_omni x

/-- **Conical covering union**: if `X` is omnidirectional and consists of unit vectors, the union of
`facetCone F` over all facets `F` of `framePolytope X` equals `Set.univ`. -/
theorem iUnion_facetCone_eq_univ {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {X : ι → E} (h_omni : IsOmnidirectional X)
    (hunit : ∀ i, ‖X i‖ = 1) :
    ⋃ F ∈ {F : Set E | Convex.IsFacet (framePolytope X) F}, facetCone F = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨F, hF, hx⟩ := exists_isFacet_mem_facetCone h_omni hunit x
  exact Set.mem_biUnion hF hx

/-- **Facet subframe property**: if `X` is omnidirectional, then `subframe X (facetIndices X F)` is
a frame for every facet `F` of `framePolytope X`. -/
theorem IsOmnidirectional.isFrame_subframe_facetIndices {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) {F : Set E} (hF : Convex.IsFacet (framePolytope X) F) :
    FiniteFrame.IsFrame ℝ (subframe X (facetIndices X F)) :=
  isFrame_subframe_facetIndices_of_not_mem_affineSpan h_omni.isFullDimensional hF
    (h_omni.zero_not_mem_affineSpan_facet hF)

/-- **Strict separating hyperplane for facets of omnidirectional polytopes**: for every facet `F`
of `framePolytope X`, there exist `a ≠ 0` and `0 < b` such that `⟪a, X k⟫_ℝ = b` for all
`k ∈ facetIndices X F` and `⟪a, X ℓ⟫_ℝ < b` for all `ℓ ∉ facetIndices X F`. -/
theorem IsOmnidirectional.exists_strict_separating_hyperplane {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) {F : Set E} (hF : Convex.IsFacet (framePolytope X) F) :
    ∃ (a : E) (b : ℝ), a ≠ 0 ∧ 0 < b ∧
      (∀ k ∈ facetIndices X F, ⟪a, X k⟫_ℝ = b) ∧
      (∀ ℓ ∉ facetIndices X F, ⟪a, X ℓ⟫_ℝ < b) := by
  obtain ⟨a, b, ha_ne, hle, hFeq⟩ := exists_hyperplane_eq_of_isFacet hF
  have hb_nonneg : 0 ≤ b := by
    have h0 := hle 0 h_omni.zero_mem_framePolytope
    rwa [inner_zero_right] at h0
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg fun hb0 ↦ by
    apply h_omni.zero_not_mem_facet hF
    rw [hFeq]
    exact ⟨h_omni.zero_mem_framePolytope, by rw [inner_zero_right, ← hb0]⟩
  refine ⟨a, b, ha_ne, hb_pos, fun k hk ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · have hkF : X k ∈ F := mem_facetIndices.mp hk
    rw [hFeq] at hkF
    exact hkF.2
  · have hℓ_notF : X ℓ ∉ F := fun h ↦ hℓ (mem_facetIndices.mpr h)
    have hℓ_le : ⟪a, X ℓ⟫_ℝ ≤ b := hle (X ℓ) (mem_framePolytope X ℓ)
    refine lt_of_le_of_ne hℓ_le fun heq ↦ hℓ_notF ?_
    rw [hFeq]
    exact ⟨mem_framePolytope X ℓ, heq⟩

end Omnidirectional

/-! ### Vertex-Facet Incidence and Homogeneous Weight Matrices -/

section ImplementationMatrices

/-- The vertex-facet incidence matrix `V_X` with `V_X j i = 1` if `i ∈ facetIndices X (facets j)`
and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
def vertexFacetIncidence {E ι κ : Type*} [Fintype ι] (X : ι → E) (facets : κ → Set E) :
    Matrix κ ι ℝ := by
  classical
  exact Matrix.of fun j i ↦ if i ∈ facetIndices X (facets j) then 1 else 0

/-- Definitional equation for `vertexFacetIncidence`. -/
theorem vertexFacetIncidence_def {E ι κ : Type*} [Fintype ι] (X : ι → E) (facets : κ → Set E) :
    vertexFacetIncidence X facets = by
      classical exact Matrix.of fun j i ↦ if i ∈ facetIndices X (facets j) then 1 else 0 := rfl

/-- Entry evaluation for `vertexFacetIncidence`. -/
@[simp, grind =]
theorem vertexFacetIncidence_apply {E ι κ : Type*} [Fintype ι] (X : ι → E) (facets : κ → Set E)
    (j : κ) (i : ι) :
    vertexFacetIncidence X facets j i =
      by classical exact if i ∈ facetIndices X (facets j) then 1 else 0 := rfl

/-- An entry of `vertexFacetIncidence` equals `1` if and only if `i ∈ facetIndices X (facets j)`.
-/
theorem vertexFacetIncidence_apply_eq_one_iff {E ι κ : Type*} [Fintype ι] (X : ι → E)
    (facets : κ → Set E) (j : κ) (i : ι) :
    vertexFacetIncidence X facets j i = 1 ↔ i ∈ facetIndices X (facets j) := by
  classical
  rw [vertexFacetIncidence_apply]
  split_ifs with hi
  · exact iff_of_true rfl hi
  · exact iff_of_false zero_ne_one hi

/-- An entry of `vertexFacetIncidence` equals `0` if and only if `i ∉ facetIndices X (facets j)`.
-/
theorem vertexFacetIncidence_apply_eq_zero_iff {E ι κ : Type*} [Fintype ι] (X : ι → E)
    (facets : κ → Set E) (j : κ) (i : ι) :
    vertexFacetIncidence X facets j i = 0 ↔ i ∉ facetIndices X (facets j) := by
  classical
  rw [vertexFacetIncidence_apply]
  split_ifs with hi
  · exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd hi h⟩
  · exact iff_of_true rfl hi

/-- The homogeneous weight matrix `C_hom` whose `i`-th row is `(1, X i 0, ..., X i (n - 1))`. -/
@[expose, nolint defsWithUnderscore]
def homogeneousWeightMatrix {n : ℕ} {ι : Type*} (X : ι → EuclideanSpace ℝ (Fin n)) :
    Matrix ι (Fin (n + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cases 1 fun k ↦ X i k

/-- Definitional equation for `homogeneousWeightMatrix`. -/
theorem homogeneousWeightMatrix_def {n : ℕ} {ι : Type*} (X : ι → EuclideanSpace ℝ (Fin n)) :
    homogeneousWeightMatrix X = Matrix.of fun i ↦ Fin.cases 1 fun k ↦ X i k := rfl

/-- The leading column `0` of `homogeneousWeightMatrix X` is identically `1`. -/
@[simp, grind =]
theorem homogeneousWeightMatrix_apply_zero {n : ℕ} {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin n)) (i : ι) :
    homogeneousWeightMatrix X i 0 = 1 := rfl

/-- Column `k.succ` of row `i` in `homogeneousWeightMatrix X` equals `X i k`. -/
@[simp, grind =]
theorem homogeneousWeightMatrix_apply_succ {n : ℕ} {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin n)) (i : ι) (k : Fin n) :
    homogeneousWeightMatrix X i k.succ = X i k := rfl

end ImplementationMatrices

end

end Papers.arxiv_2307_09672
